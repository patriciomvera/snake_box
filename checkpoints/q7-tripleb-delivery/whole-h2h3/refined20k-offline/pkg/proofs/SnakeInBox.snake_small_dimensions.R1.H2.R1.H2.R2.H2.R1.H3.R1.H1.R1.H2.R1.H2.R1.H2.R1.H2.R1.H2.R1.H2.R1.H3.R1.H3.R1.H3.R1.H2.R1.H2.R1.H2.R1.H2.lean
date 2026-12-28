import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1c61ac32863) (leaf 0xb5563234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239471865)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e234467891)) (.fork (leaf 0xea1cc29833) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5)) (.fork (leaf 0x1101a7) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d21e434865) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1be27c4d897) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be3746d85b)) (.fork (leaf 0x11e23445883) (leaf 0x107607262))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xde19c27847)) (.fork (leaf 0x16e2d4598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1181c5)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11f88e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1e23a473869)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xe21bc3582f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x14227448821) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a632c61883)) (.fork (leaf 0xea1a432845) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b22644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e635c698c3)) (.fork (leaf 0xfa1d439855) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1da3446688d)) (.fork (leaf 0xe21b43584d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x107147) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15a2744680d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x2023f44087d)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a232462889)) (.fork (leaf 0xf21a433865) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23646b8d5)) (.fork (leaf 0x2022043f861) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c4578a9) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de33c4784f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x16625449883) (leaf 0x11762726c))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x1b235c6a8d3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xb956b236))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ca31452865)) (.fork (leaf 0x1ae27c4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ae35469853)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5a034)) (.fork (leaf 0x1d22a452889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x19a2444688b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762dc598a3) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ce33c638c3)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3b47586b)) (.fork (leaf 0x1ba2744d895) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x104a07) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c4784f)) (.fork (leaf 0xfe1bc3582f) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x2023846f8dd)) (.fork (leaf 0x14224446889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec5989b) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca354628c3)) (.fork (leaf 0xea19422825) (leaf 0x11e88c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1ee1dc39837) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x14620c11803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1da3746688d)) (.fork (leaf 0xe21b43282d) (leaf 0x12689c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1822844f891) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1181dd)) (.fork (leaf 0x15e27c4888f) (leaf 0x134838))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1b633c668cb)) (.fork (leaf 0xf21a433829) (leaf 0xd159b244))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x17e2844f897) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b235c4c859)) (.fork (leaf 0x18624c41803) (leaf 0x103e00260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021c437851) (leaf 0x129822))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d639c71863)) (.fork (leaf 0x1aa2744a893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb155b2b4)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(bitC h 45 1 5 (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xd619c31843) (leaf 0x11b806))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239462865)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61cc29833) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x4e01c)) (.fork (leaf 0x1722a453889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x1d61b435863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x19626c45883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ce1a433847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1b235c63897)) (.fork (leaf 0xfe1ec3985b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2bc4782f) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1101a1) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x12223c46889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1722d454839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1ca1a432845) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b22844c889) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc39867) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba3346284d)) (.fork (leaf 0xfa1b43584d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x10f18d) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3345688d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d234464889)) (.fork (leaf 0xe21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1c23646b859)) (.fork (leaf 0x12622c41803) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x10616f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e6394718a3)) (.fork (leaf 0x1a62cc49883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1da3ac728e3)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1a631461883)) (.fork (leaf 0x1ca19431825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1d239c71867)) (.fork (leaf 0x110197) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x6a054)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a23346284d)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12581a))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15a2744888d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62dc59893) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1422744681d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021fc3b86f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de33c6384f)) (.fork (leaf 0xfe1bc3382f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1a228448889) (leaf 0x115623444))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822f45d89d) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x102139) (leaf 0x1d239c728a9)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1021e43b869) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x15222414809)) (.fork (leaf 0x17e2c45788f) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1da1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1c22844e899) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x110619430))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ee2dc53837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe21a432829) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1be2fc5089f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b235464859)) (.fork (leaf 0x19224444809) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x20230440841)) (.fork (leaf 0x1822c456831) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a233c66851)) (.fork (leaf 0xf61dc3a873) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x138840))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb355f2bc)) (leaf 0x1822fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe619431823) (leaf 0xb6565234))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1ca38c62865)) (.fork (leaf 0x1ae2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc31853) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d21a432829) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x10e1ed)) (.fork (leaf 0x13e26c4781f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x19623445883) (leaf 0x132834))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1762d4598a3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0xde1a433827) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x104151) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc3382f) (leaf 0x12781e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844e821) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1be35c6785f)) (.fork (leaf 0x11018f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45a839) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b22644a889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e635c69853)) (.fork (leaf 0x1ea1d439865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b44682d) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a23344684d)) (.fork (leaf 0xda1ac3284d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de39c678af)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1ba3546685d)) (.fork (leaf 0x19a2b44680d) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d4598a5) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd219c32829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x20220438861) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x15a29416825)) (.fork (leaf 0x1622bc54831) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1ee35c5b877)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d6394718a3)) (.fork (leaf 0x16625c49883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x10815f) (leaf 0x1be36c6b8d3)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1ca1b432863) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1b635469893)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x5d03a)) (.fork (leaf 0x1d22c454889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de3ac738af)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19a2744688b) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xda1ac32863)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ce35c678c7)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1da3ac6586b)) (.fork (leaf 0x13a26c4681d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x19e32c4784f)) (.fork (leaf 0x1de1bc3582f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x2023846e8d1)) (.fork (leaf 0x1a224446889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ca1d432825) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1762744d88b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba35462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12222408809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1ba3344684d)) (.fork (leaf 0xfa1b43282d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227c48821) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x19e3346588b)) (.fork (leaf 0x1d21a433829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x17e2844f88f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c23646a899)) (.fork (leaf 0x13224444809) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xee1cc1b833)) (.fork (leaf 0x1622b454831) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021c434851) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1e639c718a3)) (.fork (leaf 0x16a2744c895) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb255d2b8)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x118a2f)) (.fork (leaf 0xe619c31823) (leaf 0xb8569236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da39462865)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x5602c)) (.fork (leaf 0x1622a452889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d633c6584b)) (.fork (leaf 0x1d61bc35863) (leaf 0x124898))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23bc758af)) (.fork (leaf 0x17e27c4b81f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2444688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239464869)) (.fork (leaf 0x1422744d895) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69897)) (.fork (leaf 0xf61cc3585b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1be3446784f)) (.fork (leaf 0x1de1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16629451883) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16224447889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722d44c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1aa334628c3)) (.fork (leaf 0xea1b432845) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x13e2744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xfe1dc39837) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11620c05803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xda1ac2682d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778d1)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15e2444788b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d21c434867) (leaf 0x122894))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f89b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c64859)) (.fork (leaf 0x18622c41803) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x10a16f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x110a1f)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1aa2644a893) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ee3cc738e3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631c61883)) (.fork (leaf 0xda1a432845) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c71867)) (.fork (leaf 0x1422644b889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1b635c69893)) (.fork (leaf 0xf21d439855) (leaf 0x12c828))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x73066)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x101147) (leaf 0x1de3ac678af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746a89d)) (.fork (leaf 0x19a2b44888d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1b232463889)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xb215422815) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de37c6784f)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce394718c3)) (.fork (leaf 0x340580a012223846010) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x1da3ac668cb)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x10f1c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4d893) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021e43a839) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622bc4782f) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe21bc35867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e891) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be36c6b89f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d636c668cb)) (.fork (leaf 0xf21a432849) (leaf 0x123896))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1b23544c859)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xda19426845)) (.fork (leaf 0x1622b448831) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c234467891)) (.fork (leaf 0xf61d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x2023c460881)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3c43c8730e41c630851062)) (.fork (leaf 0x16a2744a815) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb4561234)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431843) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1da39471865)) (.fork (leaf 0x10e195) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e234467851)) (.fork (leaf 0xf61dc39863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x85)) (.fork (leaf 0x1161a7) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d21a432849) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13623445883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xa213c2684b)) (.fork (leaf 0x16e2d459893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19e324638c3)) (.fork (leaf 0xee1bc34867) (leaf 0xc658523e))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xda1341680d)) (.fork (leaf 0x15e29c4782f) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21bc3384f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844e821) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1be35c6789f)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822e45a899) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c632c61883)) (.fork (leaf 0xea1a432825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ce31c53867)) (.fork (leaf 0x1422644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1e635c69893)) (.fork (leaf 0xea1cc32855) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2b45282d) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3446684d)) (.fork (leaf 0xfa1b435865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x109147) (leaf 0x1fe3bc738af)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19a2744680d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x2023fc4087f)) (.fork (leaf 0x10f1b3) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b232462889)) (.fork (leaf 0xd219c32849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x2022043c861) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xea15422815) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16a2b452825) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d6394718c3)) (.fork (leaf 0x1a625449883) (leaf 0x11762744c))) (.fork (.fork (leaf 0x10615f) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x202304588a1)) (.fork (leaf 0xe61ac31823) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b6354698c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x5b036)) (.fork (leaf 0x1722c454889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ba3346584d)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1be27c4781f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x15a2744688b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x20238440861)) (.fork (leaf 0x1762dc59893) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1ce35c638c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac7186b)) (.fork (leaf 0x13a26c4a81d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1021f43a83d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19e32c6388f)) (.fork (leaf 0xde1ac2782f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x2023846e8d9)) (.fork (leaf 0x16224446889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1aa334648c5)) (.fork (leaf 0x1ca1d432845) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfe1dc33837) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1da3746684d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844f891) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x19e27c4888f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc59897) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d21e434867) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14227c4b81f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23646a8c9)) (.fork (leaf 0x18628c41803) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c2344678cd)) (.fork (leaf 0x1021c436869) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e639c718c3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xb1d5c2b6)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2dc5789f)) (.fork (leaf 0xe619c31843) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1ae354698c3)) (.fork (leaf 0x1e61cc29833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x4f01e)) (.fork (leaf 0x1d22a453889) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d633c6588b)) (.fork (leaf 0x1d61b43582b) (leaf 0x124818))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e25c4781f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10960b264))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1762d459833) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c54869)) (.fork (leaf 0x11719b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3585b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x420740c815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be3446788f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14e29451883) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x14224447889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1f22e45a899) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 12 1 5 (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xf21dc39837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1de33c5786f)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13e2444788b) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2d459895) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d236464889)) (.fork (leaf 0xe21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4d897) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x14622c41803) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x108a0f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10ea1b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13a2644a893) (leaf 0x13783e))) (.fork (.fork (leaf 0x10c15f) (leaf 0x1de3ac738e3)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1c631461883)) (.fork (leaf 0xea1b434865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1d239c53867)) (.fork (leaf 0x13225c4a889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21d439865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x6b056)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da374688cd)) (.fork (leaf 0x1d61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133836))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x10613f) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021fc3785f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x19e31c4784f)) (.fork (leaf 0xde19c2782f) (leaf 0x128820))) (.fork (.fork (leaf 0xda1442684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d639c728e3)) (.fork (leaf 0x1a22c448889) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1a233c668cb)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1d239c72869)) (.fork (leaf 0x1762744d81b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1021e43a869) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1da1b42682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1e638c59873)) (.fork (leaf 0x1422744c821) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x19e2bc4788b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x14227c4e89b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d21c434865) (leaf 0x123816))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1da3ac5686d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646a899)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0x102159) (leaf 0xba15426845)) (.fork (leaf 0x1e22c456891) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1a233c64851)) (.fork (leaf 0xee1d439853) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x11a804)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xe61ac33863) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ca38c52865)) (.fork (leaf 0x1ae27c4c897) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61cc31833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x87)) (.fork (leaf 0x1622a453889) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1161ed)) (.fork (leaf 0x1be27c4d81f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be36c4d85b)) (.fork (leaf 0x13623c45883) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762d459893) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1ce1bc34867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23a473869)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1bc35867) (leaf 0x12789e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x11518f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xd219422825) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1722844c889) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba35469855)) (.fork (leaf 0x1ea1d432855) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1da374668c5)) (.fork (leaf 0xda1ac3282d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1722d459895) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b234464889)) (.fork (leaf 0x1d21a433865) (leaf 0xced96242))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1e23b4758e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23646b8c9)) (.fork (leaf 0x20220430841) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c457891) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x10416f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1171a5) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e6394718c3)) (.fork (leaf 0x16626c49883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x10915f) (leaf 0x1d239c728e3)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 17 1 5 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x19631461883)) (.fork (leaf 0x1ca19431845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x10d197) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf15db256))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x6604c)) (.fork (leaf 0x1d22e454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x19a2b44688b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xea1cc32863)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1ae33c63847)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1d638c6586b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1021fc3d86f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de33c6388f)) (.fork (leaf 0xfe1bc3384f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x202384688a1)) (.fork (leaf 0x16228448889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1822f45d8ad) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b62744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x106a0b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1322240c809)) (.fork (leaf 0x1622bc5388f) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3344684d)) (.fork (leaf 0xda1942682d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822844e899) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15e27c4788b) (leaf 0x110619268))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1be35c4f897)) (.fork (leaf 0x16e29c4b837) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x19e3346584b)) (.fork (leaf 0xe21a432849) (leaf 0xd259d338))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14227c4781f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a8c9)) (.fork (leaf 0x15224444809) (leaf 0x105603262))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822c456891) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a233c66891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16e2bc53827) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb2d5e2ba)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x1c61cc33863) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1da39452865)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ae35469893)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12b826))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x5702e)) (.fork (leaf 0x1722a452889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x15a2444688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62d459893) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ce19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1422744d88d) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x102a03) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1de3446784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c629451883) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x116a2b)) (.fork (leaf 0x1a224447889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1f22e45a839) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d436865) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3646a895)) (.fork (leaf 0xee1cc33837) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x19a3144684d)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4768d1)) (.fork (leaf 0x14227c4c821) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3b83f0700dd1b43304e05c)) (.fork (leaf 0x19e2444788b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1de33c5788f)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x19e334658c3)) (.fork (leaf 0xf21a433849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1da3ac728cd)) (.fork (leaf 0x14227c4b88f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23646b859)) (.fork (leaf 0x14624c41803) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e22c457831) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021c437869) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d639c718a3)) (.fork (leaf 0x16a2744a893) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x10218428821) (leaf 0xb0d5a2b2)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 110 [109, 112, 102, 126, 78, 46] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1c631c61883)) (.fork (leaf 0x1ca1b434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ce38c63867)) (.fork (leaf 0x1722644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b635c69853)) (.fork (leaf 0xfa1d439865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x79072)) (.fork (leaf 0x1da2c45682d) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1ba3446684d)) (.fork (leaf 0xe21b435865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x105147) (leaf 0x1de3ac6786f)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023e440879)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1d232463889)) (.fork (leaf 0xe21a433865) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130830))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc56831) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce394718a3)) (.fork (leaf 0x12e25449883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1de3ac678cb)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1151c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11f80e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021e434859) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xba1340e80d)) (.fork (leaf 0x17e2bc5388f) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xe21bc3584f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e891) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1be36c6789f)) (.fork (leaf 0x19e27c4780f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1da394568a5)) (.fork (leaf 0x1722dc5a839) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b63346588b)) (.fork (leaf 0xf21a432829) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1da394668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1922a444809) (leaf 0x106e06262))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c234467851)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xde14427847) (leaf 0x20238460881)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x10f1e3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb4d62234)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(bitC h 48 1 1 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f0415a42c191ce2f5c47542b591ee23c40c542b3911a2a4c47142b18cc62c22157c407055b14bc28642ab8a622b9458942a192be0a82154c98f13162caa153c3c307520a961a9835503090a8e144893d0543258c0c5429f8cce2c2214ecb130a5e02a410d429b961e1d545e1874e853304b40978188852f2b2c55f8514851f242c487818685170f0c5844289963224e40ab893c850f0b0c104428186a20d3c0c2427d86520cbc0c4427b9f9a3f720f5c1eb1c2509de0f58e1084eb07ac707427383d63832138c1eb1c1506ce0d98d2884db06cc693426b83663492134c1b31a45099e0d98d20836f06dc68d4265836e3462131c1b71a2d09860db8d1484bf06dc68941bb837633f212dc1bb19f509660dd8cf884ab06ec67b4253837633d2127c00b19d909260e78c948487073c6494241839e324211fc1cf191d08e60de8c72838b07146314237838a31820e3c1c718a907760e38c52837331140ee81b9186d08c60ee8c32842b2c0c41d4213960e1852108cb030c01083e58385c2841b2c0c2d340539602014a105c855144908261dd83a8840f2c3c3aa8baf0ea50816376875284071d5c36d872e83fb001c3f387c5102907e635886b3165507d60918b0a83d7381c0008e0883d333fc3718d0083af075c58741e38132024a0d8c1b10e6100c6176803105e9076e3978ba50e5907266358c6d038717f458841c18c222c6a0ddccf1032233ca0dbcd0f1a2205f637c8b0f02fa2c4c37d41b599fe2d9468041b39a3a065468f41af8c762c52083ccdd19b632bc5af8cb0816733140838cc68017002c66b8cc5198e043400581cb039e335c0598c85192a329c00581cf037a335c0598cd9197a32fc6578cb11946324c0f18c82821b32645ae8c9a8167331c6628c7b16a631f2005c1e90166073c64b81cb1912072463c81c518d204340d981b5036e06ec0d7800b1fb63f645fc400b8016301a0d7c1af182906ee0e08c1e836f06ec61641b5836e30f20d9c1b3189904360e18c5a8167073c0e581bd038a071c6558cad1932326c64a8c85190e31ec63e8c7518c6315408681b9036a30d461b8c31184a02cc611410d988a30fc620810d03b507a60e781cb037a33046618caf1962077c6538c95190e078e6398c6b169e31b20efccb1195e32645ac8c9a83bb0774610818d184507760da8c2483b719fc58541cf9916064c64641cb837a072463b41bd8396073c0de81b9036a311c6248c41186a30dc6188c250162308a0e7c1c718ad072e0e28c64839307240e381c318b107260e28c66838f313c0018c50838b31740c78c5e838706cc0de8c4a836706dc0d98c3a836f06ec0db8c2a837707040dd8c1c838307040e18fd91fae2fda0e1c00b180907060d78c12837b06cc0dc8c38836706dc0d98c28836f06ec0db8c1a837706ec0de8fd71faa2fd20dec00b180506ee0d78c10837306cc0da8c26836706dc0d98c18836f06dc0dc8fd51fa62fca0dcc00b180106de0d78c0e836b06cc60b81b5036e3f447e78bee836f002c5fe41b5835e302a0d9c1b3036a3f4c7e88bf0836b002c5ff41b3981a06be5828c0880172c045fd400980122e8c00541ad80122e8400541a980122e7c00541a780122e7400541a580122e4c005400780122de40054005800a2cec0034195800a2ce40034193800a2cdc0034003800a2cd4003400180022ccc001419180022cc4001418f80022cbc001418d80022cb4001418b960e2c0c5934189960a2c04592418796062c1c591418596022c14590418395ea002a0c0caf3001505fe558800a82e72abc0054171955a002a0b6c9d7001505a6435800682bf21a4003415b90ce001a0acc865000d055e431800682ab2184003415390be001a0a8c85d000d053642d8006829721640034147904a000a0a2c823000504f640e80028277206c001412b9032000a08ec81100150466407800a822f1c5c00341158e2a001a088c713000d043e388800682171c3400341098e16001a081c709000d0406383800681ff1c1400340fd8da2000a07cc627000d03de310800681eb187c00340f38c3a001a078c5e9000503be2f3800281db179400140e58bb6001a064c5d9000d031e2eb8006818b175400340c38ba6001a060c5d1000d02fe2e78006817b173400340bb8b96001a05cc5c9000d02de2c38002816b161400140b38b06000a058c581000502be003857f000902b6003857d0009028e003857b0009028600385790009027e00385770009026e00385750009025e00185730001024600185710001023e001856d00010236001856b0001022e00185690001022600485610015021e2ac8008810b13d4004408389e20022040c4ef001101fe1f6800880fb0ad4002407b8566001203cc2ab000901de153800480eb09a4000407384be0022038c195000901be0c8800480db063c0024061831a001202dc189000901660ac8000809b055c000404582aa000201ec0c5000900ee0618004807302ec002403781720012019c087000900c60418004805f01fc002402d80fa0012015c033000100a60178000804f00ac000402580520002011c027000100860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x9640688ce519ce337466d8107021a0344672810719b6337467386ad198e332c65a81c7193206bc64d410d961204d46628ccb196a071c64c80d7193503462948241198e33140868241198a153c29480d1038e32dc64e823f09e2072411b81dd0a0208c46178b411861153e1208cc50a522c246588cb501a2071a086ccaf196a04340e340d19932034464d44179d9a105c767454381b603640c2454196121f742fd82b08a7f357c3af8d6087ff0ffc0c24125824a2c2a29ec18d10ea16ec2c54205961e1d5c102453b961e0a6c24d875b031514e654a853794c22f7452c45018a02310a120c241199d0d761ae8fa08a6b0d747cf4529848233420e4c1c918dd13c62788c7e8a4b3df454b8f7e8a4339e41988e7a8a3b36c43df8db28a273b344b28ece8a170bb403c82ee8a1300140c445079bda06dc6f545059b7e37046d88db31b4a2ddc6ce44d79cf223e473d4375874e2d5c1d842ad85ea2cfc1784045809a01140eb406b80d616fc585425794e2135a127c3ad170a0e9a121ca9d08c6296211cc96112ba2caa0efcb1b05f5073e486891103970ab458f41bd8506148c21c41bb89a6066c24e41b7962a06dc12b8805161d06de4048b0a836b183c34b41b3961e1bd4214410586ea259458c40dd87f6129421c40b3831a162a005c1b50a0a06cc0db81c51a1a06ec1218239001606f40e581cf19da336c6778c9903be02cc64d8c9919ba336c6358c6d01ba193458440b398e6321c0598c9b1932337466d8c7b18fa04143358b0a816732546418c93195232f40598cd2847308e4651824f020e32e2121c24f020e090c65e8cd5001633ba282cd2b1a6906d66a48d470a0a34dc0da4505838a3424132826d04b734ac69941c584b614141208cd5038a090c65f450599d609046678cc5198e33a466e8b6119b509060e28cbb1972077c0e3c1b9193d07160dc8239194906e612085050a0e07140e385010371141e0e48c708a0b13c464045018a022c2c61f85bf1881140661f806b188113fe6fc80071bf513f671980051c690f7672082c71c850dee1bd8b0b1e0e0f74784437b9e0e0dec78444f79ee612e47ba435d86ba3e742928f9a86bb0d7458f44f59f7a06b47df42499f8a00247e34243847232a412484f10396321211cc24309ea072411c44f589e2320a0e4cc6b162231b40e4809d161113ce58d8e2510ae389a10dc21b162513c663d80ab18f913be66d8cdd0d821aec0c544ed9ce63a1c7448e791cf639b45c58e6489d7062c274c193031113962cc873089c71bb43a844df9342266c59544dd8a4a2ad428b44d980020afc13c826e89af29845ef8a5a89ab2924517440196120f141dd8401056111ee7ab847b1eb1133647e818a898b29c452f44ab878612aa261c62d0b26162a25dc17d01561edc10d44b190e629bc52f44ab910e22341d440e5961e1d3c24d80e5031512a624c87c30675128e49b8b1889431ec4588449b961e10a4080874e89331f1c3e582b4892f0d0419c8188891336c46d987cf162108961128b128903144c58f447990021a5a23bc9e313ca061a23acb0b0d361154239c6a7031511c617a8031088210e403d847081f70a6402380fa88e301b40c4407780ee0622237c4a109522ca2236c85512b111ae1e183c508d31994584446782f2086a231c8851116061a230c0cf161501ae2e0806b161d116e23184650311116620984110309115e58c893d17a624fa22acb0b0d3603cc34b445384fa0bba228c93916310cce58d89590666253a227ca7714f60a0c176444b8d7a1afc5954449947228d45198a3703161adc217c6b9165510b67ab8a3b1eb110ae4bc897d031510a63a58b0e884f11940b3843c842b2c641448939050a085211acdb1046a36ca212cea112623a8a211c6c30d8a2caa20fc77b0eee2caa20ec879030d0d767cd8f9d06ba2b0458c44198ea62eac3a8441792e225b40c54415947a290c595440f92a62c6a204c9ef13da061a200c5f716310fce6b28d7887e3214c1f7c959176e254a093c12716150fb64a08b1887d32154552832286f30fd41bc412b9636213c095895687cf120459443e58de628920d3cf87034e3e22199c0f706650f8e7ab8f591492292c0c541299616092c09443d182522c2a1e7c7e316290ef60c588331281048e5858b51024507061d58b8d074d02ae05581c116150ed674e8eb2874b2a744398a5c834b3c540d28f1687033e9c1c0438d8542254a1c4c4070a190e1e5c78514870b0fec287434f869e3ec21c0c34f1f5d0dfe51a8a3316550dee4e48b1a86f3148c28b43718e6e1caa1b7c7e302171cac085872886db2a7452e43698fea1d643a943678eb21d745954363834e0d8a1b2cf5708ce3d621b1c49f08be12f427b435f8e721caa1aecf9b0a4e3e721adc8ed175e23aa1a7cfab03523eb21a5cb91075d0d1e58d89b912ad0cd64ca833483c30784587433b91e623d45954337909e238a19ac9a3135a2c641a483a8866705a40c5422b9b6208ac6d9432391ca2f6c47142a385462c6218fc8010fa50c7653b8a9d063321cc52e40ab81562c4c3098b1a862f144458f43158b3e29dc39442bd857a0adc0c2409d813a17fc58c4313961e05ec26581d6862316743ad8730861f2c4c0b7822486032c3c379874a85f7255c5ec895485f3080458942df926e2f8449c42dd963625845688950859b) (ReplayFast.packedGroup 6 0x153a253c4a7037512fe25f849c8cbf2c244d1859f0cbb2c242fd87e90af5149e56585271631100648188ff16550a2e14583c30d4a100232dc0d301aa0612266c4cd0f921f3432d44cd8f8a1f343e787c9099a2caa32dc9010315196655384d311c51956256804b05d9194e10f8b67044105ce059818682e305c40b98a5c8ca31654059464d833a0612325c8e311ce053407246498b2e02ca320ca9d14b118ee1778b7d05e518ae58485f70d4a0ac2314c9dd13be061a313ca371472062a0e1c1c3161118965388a6487ff0b0c06a861487fb0ff41ff424d848a09345944623807e03540cc855c86f30de458f46218b12187e10081ff0309187613c818502c610140ff861b82ea158a30cc283096e0bb228cc5230a31185602081a30ab9184e16a82d703090516427857e827b04f40a28a248c073cd47a645cd9e6a3d22139cf291dfa09ca2e3ced31dcd17167538ebc8b8739fc74a4237846e39a22e0ce551cd113fe72a8e6e89e713fc27945bf9b6e372a15ec2bd1b4116b66c58da08b4f362c6d34281850235e2129c2531aad141e69e8d5689fb094c6a843dd9a7a3542138c2610a0e3a02130c23709fa39aa11bc3dd046e09841388e1c87bb0f7472b42378b4e08dc2e38de28b4f15442e18dcc8aa314042e08db88a030af42df8da2857b0af42d68d8c857b0a042d38d7a8503099c2808d6684cf094c1338d5283c7063c009828103c5094e12f82531a7d03ee00d80191612033c07d4035801e00340c68065057a00d21f0c26f07c113ae1a088fb120a0ce427541ad8fd606b44d08a81158e2bc227bcaed0d9113d6576861889cf2bb42e2425d95d6180a02bc25d00ad0d762a884e6868b15441a241b9837217320eec1b91996077427b8ce284bf06e412f84f51999069e0d3835c8b9317241ae46119eaa3d92300cf531ec917fe7aa8f628bfb3d4c7b145f59e623d0a2f8cf311e8117be77982768bdb3b2c77045eb9d923b822f4cecb1dbd179e7648ede8bcb3a7475a45e39cea3a2a2f0ce771d15177e73b8e8c8bbb09ac73041eb9bae07aa2edcdd903d517666d78dc28baf36b46e145d59b5e37122e9cd811b2d17466c18d988017002c6b945cf801635c22e6cccb04bd06e62e681b91941173664e8cb684933ed4124426d9f660922132cfb51f71096e7d98fb881a303446ad423181a23562005c0d1001635720e2c2311a8103462e6825b04da099406881c51a1517361188d448b9708c46a142499f6e09221a7cfa9069d0d767cb835c8a6b3e4c29a41a79ee2069a2e4cf6f034d13c67b684f086f73dac27842779e0a09da13acf0304e9069678081a506f63c3a0d2c1a51e39141e73384fd87ba394a135ce2304d509a6710826884c7387c13144f39c3609821eec27107ba13f470c84f31c5113f627e8e3687bb0f7472241eb9bd207aa12acde704a908fe6f2823e89ff378411b42718b8e09c427f8ddf0a0e37ba27fc4ff1bf9171e6e485c39b6a17066cf85bf9b1216b66bb85a79ac614066a7826784a634ea12fcce103b9094e27b850104ce097c6818cdf04a514066958d2c89ef332427acc9d1965072661881c884f730bc0e4424984f6092427a8fc2849309247e5427b84f613dc27a8fc089ef09247e441a7834e3e1427b8f7a834f069c7c744f189e23e0c27b8f7889e3069c7c6427784ee0dec7894277834a3c8213ac27506f63c4213ac1a51e3d09ce139837b1e1909ce0d28f1a84d709ac13984f31c6109ce27e8e3e84d70f74726426984d209ac2798e2e84d713f471e426987ba392a131c26304d213cc716426989fa38ea131c3dd1c910986130826309e638aa131c4fd1c7109861ee8e4683d707ac13085071bed098627f8e0484ab09dc12a85071be9095627f8e02847f09d411f85071be508fe27f8e00846f09cc11b85071be108de27f8dfe846308c413580d11a0e098a118cd2b1a6107760ee826904c2095468241dd9a5634ba0e4c23f09e2072411b81dd046214022d0c5a1009e2c222d2cef9078a3bda137c9c5163501de00082f5006201dc13744c388c6061c2dc84c28a6314c4236415d832206840ba815c89ab212c26a44e3961e1d5c271431994ee0c62272c19107f2058c0ae444b87861002065c75b09c9024e0c780cb0152024a224ca33146a112c22443f7800209e41fb826e8b3726e44e289c308c20eba28ac54d14b914365358a8914bd0be656c8b1f15c62b8417c850c855f0abc58f407b961219845d9829e80f301e403d843c8a232c7c28a8b910a21048e091812686d30da458745918e9e2c3a2c5c515163d16262868b1e8a2f145c58f45878f762c4a2c2c0071029160e3a88b0e8b031d4c587436b86d62c622bfc001104d06a60d48ae88afb00144364555835a15522bdc65f161115e632e8b088aef19845844575832618aa2b9c93f163115c64ab8b1a8adf254458d456d92b22c6a2b5c93b1631084e05582128ad300041374567927a2c622b2c0030bb9158e0c8815c86e70dcc58c4561832a1c622afc18f012515760c6803483b30764587421f843e2c4a110c2211625087610e8b128447088c589455b835a2bc22acc9551635155e4a78b1a8013002457b4553957a2c7a090c1211615047e08f8b0a8a1f143c58f454f8d3a2c2a17dc2fb163514a63508b0a84b31a5c58542418d362c2a0e3c7d316290436004855e81a3))) (q (ReplayFast.packedGroup 6 0xf641d940d781ae06bc5844845961604945a2812684f709ec2f84841819a066401f483f903a2084594437786ee2c6c2898b189077264458c4839961604945a383d0905f276c549862490533b5c3c9c78f1dd6069209cc1390d5a2c2a329c65316251a663ad86988f231e4c3c88186904f04540c5441f883e062a1bbcecd06ee3b3a412c01f003a337466d814902722c243a08b0a90472f340e3469f8f1a3b1434f8274904339e419f8e7a903f11dc418857e903b39ec73c833c8b8f39e45c58e7a84e7171c139481b923e2c6a20ec87f0839206632386450811205e4f78a58902b26444c4481390aa0aca35dc1350d762c22293c527162120463038b1a84172a4c105480f952a2962406cbc7094120266d28dba8e73167c39c466f961232c4337468186f61e34340480593722c6a386cabf0e1908d63868b18845708d41158b288fff246448e81868ff3010417645059b8214146cd8da48fe716ec23dc59301650c7e18f8b1487cf3d5c7ac847b07cd1fc66d8876b1b65114e25284528f73120c0c48a490f711fbe76d8f5f1dde3d3c13a87eb8f1a3cf23f0c5f703151f663238645030d1f5608f8b5502411f4e1508b1a8f9726e42ab47bd945e2f0c514405f80be048a0e1c7dd0bf615ea04ec09d03851eee02384538576114a3dcc00303151ede14184708f63214c2bf479d9626088c5a8821e8f3709bc2b647998f122c52382ca9510fa1c1225fca7714c911b64dc846c806f07d401b811e850f1534143449f9cca3a0c74284d71ca217020fdc49f097d07de6af8d6103ee07ec0c444738d4a11ca3cbc283094a0bb2120c5bd048104ce098813316511e5603e81888de31b845388728870b2c7c29183848cdf041c12f8713198917be31f85b90c910c7e321831e8bbb06540c545cb96321c2c2b545258a4a1bc22d2c5250cdd09ee2d285ee84e709ec2d28272834b16940d241e983d2172a279c6b109e5098e358826284d31ac413442538d621772118c1e9046107160f481c4839307240f4825281a307a4068426183d21ac40e48260846f07240f486b1046d0af60f481c9057914060f481c90a0109c60e481e90d6209c474a44fd839207a427e4551839207a42a88dca84cf07a40e4826684bf07a40e4825e820f07a40e481068ba7002c2e945d1801617422e4c5250b91069e29281a689e31494278437b8a4a0dea2fac27b0be917c613d85f084eb169413a42778b4a3bd413b478f84f63cb23c6c27b1e5d1dee3198635030d14ce29984c707b609442a5810c8ef305e42b1477782f6088a3bac82d08a118b631686508edf14146c28d8e8ea7032c2cc875b0ea51dae3e687c903151b1642886c48ed315ac5e885668ecf132c0bb81d68ebf2c2c06781248eab1cc43a9cbbf0e5507860ec8b6f03c11d4673c84eb1cf51c364c8870c8e9f010431d474d8b7a2a9447142f3865e011c179409d813a2c423a5c2bf058a06123a4c609081d03965878a9d01ca199a3a1cb110bf21f2c250474199ba1ab466d473f9636062c42283328e77164c39cc7e90e510a060e481e904ce0fcc140853f1a991cde177832d86560cb4594473593722622369c6d3163516ae2d5858f01651c9e2928f510dde18440d3837b0e3f0d3c29a83810e3d161e5e385868e3b21bc43a81868b9f21cc52f400b83d2173c3938d4b0e461c7400547278462002a391c1ed1a6d09ee79189f11e4907a60f48b10839307242d0827a8e430f34584471f9f76092238ec1c501a119863308b188e33132424e4717829a056c2b8415782ae052c2b84715908e15fa389ccdd026a336a37cc6f914591a163428b0e8e23019401f470f830e1b5c346403f807e1572386c5fb08a11c2e5d983ec8e13056c0aa856a88eb2c2c0c585b308e9192e5878a9d0b7a192a383c4cb09391c1653b8a648e0729fc37087288e032a742de88e2879b0f344d48b188dff010c2ae46fd819203142bc46fb8e962c3a37cc153144902963ab86db04062ea43984095814a025234cc757031503de2ab86990ada03dc0c546f788b610f2378cf510c2219bc377cf5f1ec20d947a28f4a8dd720ac2bf46e99e963d6a0f9cd5f03e635820eecd691ad606e629f8d4d07b9041e0dc810703b91b9e72c8e6c8dcb357c3ba8d6083db357c0f68d608dbf031c39546d991ee199236acb1b05420fbc17d884d0c0e062a1f7c3ef16351b4e4b186070ab11b4679c8f4a8d9f096c136414f961e06cc37a814e8d9b357c3b68d608d97361c6c7442b9d9a10ac76746c994ee296a362c82d0afd0b2e16882cb03091b0e4738bd511d11ae636b8186874b29dc1d246b39abe1d946b046b19c2a0a1470b46ab8ada03dc2ab46a99b621f246d9414f817a16020a4ccdd19b605240a781888d433b1476d4095812a157a34fcedb1ddd0396050809b017e039234ec18f03091a6e0338622852b0a542b44699963621242b6815b11d91a5e15a818b109223b2349c3bf07511a3639480c30e5d1a2e5358a7516551a1e5de872a8d0b2a540d946819e7a19f67a78f5e8cef0f641ba467390aa2a4c4764105820a0622337c5c906f60d3c29a825b070209b2336c3ad170e0ea2335cd8f1b4919963328bd50ccf16d454e88e88ccb16d454e88e687d316f41f446638b2e061a294c529176e09021decb1905460a842fc83bc8cc30a840c588330ae5153e58586a50c0e) (q (ReplayFast.packedGroup 6 0x52c0568b1b109a24343da856b0b96185c12e82110f122c5238ac715152a1be407e80ed04851c5658d884d0f7a1c5458f895a8f470c1417a4715962a1e2458844f58a862c2a076c15101d9084e0a880ed02a2052c05680a1015e13d4109871516322c6c48483ed12fe1d523d0c7eb1e9d1e7e4418889030d1c564b3896f163e256c3de884d163513d607e8a950df1084e4b3814b12de2c7c0a8892d12ce25bc58f80ad014212941fd897b112625bc4b38a950df21bd40a887a10f5625dc3d38925042613d43d1879f163e0fec2528151029602b405080af0e2a1f6458d8755109a26ec3de8627149228f40e3896d0fea25d24bdcb19163621343de8627149225b2496c92d12b61ef44268b1a92b702b40508627149212944ad49798b420bb24bbc909163525d615483ec8f43224c3d087a309ea084e0568b1b109a2424109496782a225d407689668ff30f2c3fc4975952a2962326c19f0c9903b658d884d01d925ce2e089718b7e13ca229c189008e114a4b7c96f16211ed620787b5042525b6141896c92df1e2458a496d8a4611024b5c0510af525a62e2827292cf2a542a980fd0df125962dd88e8829b05340af87bc92b7148c14183fb088125666d8822f1b65255e1198d851b66363c4044169963e1624287852b0a5a147c59483c107aa0ec20a8c15102d21ef24aacb1b109a1ef40b483ee92a70f6406783aa92a30f6406783ae929f118c4a0494d928e2c2c663871304cd252e0c387ff0afd252623186c284270fbc109840e8cdf0d5c1d3425f928e097c33749479932035c64d49439b223694463414b829605643de489391262c524a0c5bd138623ba49fc909163524f63c78e70927717ec25149398a460fec1c28b750a2d03c61df80cf075903b607880ed081d24de43d8881030d24d65cb8480925f1e143c38186925b2c642518be30ad5097e12f81070e82331a494cb130dea2a5437c492594861ef40a881a8924713ac1ad492194562f64516491f8342068c15243b987a60ee41d5491d833e0674152470d850a0a0c3864919805e00cc17843c1876e0f0231bc6370ca1245e3c48b14922b39e424b8e7a92273a1c2768e791cf6232472c88fb0fe2241e11f8dbb1b9d240673c85dd1cf523f63c98f3890ef1bd4518430d80d60c34471470d8e1a2c62358c06b00ca23a201dc36b00760dca12ac17909c908fe358823e83d71ac42ea8dab03d636fc1298dd30bc609541da878f0bce39c413d8e870bfa3a6c43b85a489e71ac427948f78d6209522edc6b10bb523c635881ea84c31ac413042378d6208da138c6b104e118c63188995131123ae7a2826b1e9e14943088f390b4a3ccc2168f5e91cf036c031855c91bb2c6c155820a88bb05ec22e48d99612268c2cf857a91af144c75c46cb9b7e141428e86ca91ab279412b48d38972280c4f8843890b32c3c2da885891a30aac2978a26919f1dac58848cd961e1bb43b085808efb357c3be8d608d531aa4588449b961e16f4400849a919339e44828e7a918f36f46c285ac904f1a34413872e918b2224461c5bb11c523065128be7144d22fe2da890511c922f67ad8f5d085a3ccc2e648bb9eae3d64525876891731cc445bcba90e5d1b8e3718b108fcb028405686608faf1f5c3f28b2a916716d43ad85908fc31f8458c46b58eae2c643ad86b50d3122c6264845c8c132c6c15087550c120bea06ec0dd094a01b603684408c1702ac10f42598c160962455cb1b16320a8c2fb87548fc31f84151478d9632257c3c6403d807a08823f3c6e30fce1d640d846e9814e20e2315cf390dd111a65848469174a18aa3f6c6b70d7a0f8a358cddd0fda376a068c6b101a222a46aa40d181a235b2454cd5f1ac235345b98d4a8ed33d5c3b48f58914f18d432848a58a9a1a4e1a48692914317ec2bd87dd16291ad62fb82a28d5f1abc35a818a8f17213c2dc818687131dfc3c4878b16262c7c29783490a9a0e2244bc7db0de1225643e89db152a29bc5324711833e1c42449c78b1621223631e863f030d15be58d855717c215ba43cc26f13720ec243bceaf1ebe3b147a78edb10c61faa437c5670789176658785bd0bb11cde2cc873690db1d5c36e872e90d7213c58d48698dea2a54512486790aa2c6a420c0b300a1202e4928b1a8f1b20d42e5475596360a840c5884d0ad91cde05e87548beb04440ed45f188c61fca1e0c3c1165111a62348b088bb32c3c40581b288d317dc35284688bab17642ea8db11b6636a46ce8b771b3505960b2861a88df11bc39b427784ee17d2131c2770be108fe11f8262846308c46b646b181a235ba2fac78d0be909ae3c68f3e834b06947698eec84d309a4358826b1cc5207e1348e5e8f1f09a472e41a5834a1e3a13acef104e906c62d081b08fdb1fb458847678122207a388c0cd0e211b1643786c48c2b06843b341e385921852006c00d03c518b6440862c8f73018c42045dd91f6125c48285dc8ed312143dc470b8ed22c620f0c1e1161d056e0aa8b1902b61c2c3844211813a08420eec1dd0a0f07a428348659616029c09245878b0e2c4a2a9c891111e061a259cad90aa512be25984af16511a7e34f8f3c90c73bbc13a48618b7a10a242fc9f113d6143a42ec59f0b420bb242dc5930de118b62db862c90b31d6c2c1455b958e156a42bc781030d21262018405030920364068b10835f) (ReplayFast.packedGroup 6 0x12a6254883d05e912a64d185a30af50c26231865480a312342478491000e2c442608b0f010612f444987870f0a054423180510ca90856443890c83771f742a087bd00f5001e0038b130efe2c420b4c2b50d8502d637e88e4800f2c6c05a8b1f091e001c1ab8b110bf61f74485890909222a4c4978635111614f442a8271021e2c2c49683cd0af6164a087c9c30b72238a05ac491091a121c24781bb161e001c58885fb121624bc05a89a31102085205acb1f091e001c1ab848d11261624588890b125e18d42fd87dd121212442498271016a124431a848d090e123c0dd8b0f0fba20040e340b596160f6449681690cde0f3412385410af6050405a82ff061215a4090854304321c1a003c4a9021e22ac003853d162112a6589877f16210b3625482cd0675145e58f851716ea143a29ec5fb0fba268c58d8b1f091a124c24788930f0a24bc3bd818d0b2a194429e857b0cd201ac2dc8b0f1616097412580cf026a0a941e8812310aa2224055826f0cb32b8c2b7458d96160f641d342158fba1e14497877b0c5a16543288669161615ec035813507b2033c09140079156043c58f8007042a2c4227bc6fd0ccd11d61c182ec842b123424988930f0a24bc3bd818d054a097458787f283cf0c24091400796221f7458d810f115623f442a8b110bf6123c58f8939092209c424684871526224c3c38785125e2224287877b0a5a14ac293851f09ee079c32a85bb0df2249419e884111c6240c59482ed1382001c1e6886f054608e449a8a530ab5079e246848f0a1e149c58885fb163621544868b1f127212445498b0f0d8e2c2c1258169000e079c23a89db0b1a2d6c10a83b08b1b0ea412783cd04de19642bd44759636222457180ff144a11d40be8b5b03c20ec403583cd01661634151492d87522d6c1d8483d879a25aa32cc0b10cb11b1e2dc89c30cb113de0dd830b0caa2c3a10ac3cd10de15042bd821512ba258c0608141107a13dc36348fd891e123444981ca9157043c445892f1621045e37681171241203e3768a3912411efe05381208f7b16843bac3cd05d91c1e0b1856286fb2b8443440438086036c01a410f910a00041be89ed10a21b142bf86eb090e123458884910926123c5498b1b121a1dd413887071126043a3dac0bb11d11dd63bf8b12821f2c6c5888b1f02a20974087852712660a5c2878531054a270c3da410f96362c442fd87dd09a62c7c07f810f0a861dd423a47b58086239c5854775854a1ac602188e688eb2c6c44483a9049e2b8c1e6826f11561bf4476410f96362c2c4e186590b6611d4150868905f503fe3df84a1021e03fc490437d961e1234247889302a2014458d84c70992224c442808f091a121c2488493091e2a4c4278767084e03741be8b130efe2c421becb0b02a2000458f82af0a5e2c442c582970bf6146c12a82a50a860df419a877486fb2c2c02186ff05da0bc4358837d0782125c09bc247026e2192380c76b0dc6128206ec9c30e0101464f686c5163e221404788510ece2c443bf8b13112615fc5878001091a121c2488493091e2a4c58d827100a2149c49982970872037428788dd0a62058c37689c3054a1ed458580430f7901464428b1b121a2c443bf8b13112617ec3ee89ed0d8a214458788fd0fa22004585880f124a0bc417a8051078a15ea47ec8851636243458885fb0fba27b436288510dd62c3c549892d101e16d4492859105ea031c06188fc901f2a4c4f68851162217ec49a8b1b0d8a2214375808f0ece15fc0008b1f101e2c7c2a181630ac610f40be816b1456237452584830b12062c1c1819300620622407c2a1101e21bc25083ab07520bd417686e304de0c141aa80431246061449dc16b0ac524d637687bf1456043c250492d9616126c23a49298a860e9a492c30b120a199a486c9910c721cd247ec3c50af1203e58d87e10542062c1e280f5075609bc0954475961618bc4e1854f08e91efe081811714551ef627586b10a8615723dacb1f05e2010c0c28201054a143a32ac1870ef616ec05a817284e30f0c32a426184260d344a382610b861cfc138471f8e2a069c38f47a782fa10a23b7c4b705d51cfe2e38e648e2b2c6c7d18ae31f490d36747834d1d1e2c6c4888e90869b2c641a68e908ba3084c6bf85d08d7336ac282461b85622e9c14f43ed8f7e08cc58943858b261ae205ac595016a02c442084b705e109760b1861a8427224c6ba4211962636746d4876e82a32c7c29183490a1d053658f854d06920e12076c14d01da084458d8a950df2084c38a87a7163e097415c83ed06ae08440768a9504ba2c6c426808d02961c54109814d02a22c4430b83d9129e2c2a37cc08d0b7625221f6c1510296172c1f6895516120f144a98b0a8c2f2c641ba83b116120f1449d425d842202343d38b1f01da1534231880e84231e9c58f80ed0422153454a86f901fa090a108cb1b109a2c540a587a7163e1c5458c80ed0426054449480ad014202bc39f83570ad6172c1f689550eaa1ed458483c5161609bc30b80cf04ba0eac10882c70afe24ba39fcb1b109a1ef40a587a7163e1c5458c80ed04260544449888911fa1cfc0c380fd152a1be239fcb1b163202b405080af1216172c39f8b0904de0dd247ec2c711ba03f40c3828f0afd222658f89350b11220e76b88fc8f570f0c4a847a78e2a2c6407681511252)))) (q (q (ReplayFast.packedGroup 6 0x149c36e844081f317ec07c859906c215ec53b8375060a0ab207cc5fb05420a8c251890f01f20c5414588c303160f0c0a5865d0b26102207cc90f121617ec36b8385051e15ec1ba83d9060a2c2c31682ac80ff2c4410186db14a6045c250402380462c443bf8b1480472c4c58784d309a2130407a8b110bf60ac458f8007091a121c2488493091e2a4c58d885501f20f344d1885d05da0bd401886f102021b1c02b802314aa294c535807f120a23b44748457017a0594398407f854201fc2938297088211c4155819302b101fe58f835713460f3417a82ed134e267458d8855162601fc27d82ab0a6210e42208471145e270437181b1032604545248a47083d01fe58986c716362c7c2c5851f024a19cc17d84eb067a02ac0b7815480470d5c4d183cd00620bd4176885d16362c4c58787290e561b8c0b2843900f20a9422b84fb0a3e009402080230e2a239412281f1018e0784150816f05f60624055807e81f303d458784d31636215458984d109822c442fd8b1f000e12342438491091e2a4c0ef80f51636215458885fb163e001c24684870922123c5498a710dc22b244ed84a101fe03e41ab83490dbe0a8a07cc9db0dc229c458d8855163e16241558a2f146e1bc4413885d01f2112a0efc1510d8e03f41ab810101920a8c15082970ca214c415586e304de270c2078315161602ac12581030af619a409a875e82b313540c54155849a086a092c9a7133a2c4c58885fb1382270c22b8b0b02ca05d43ce84a10f9e1f14595407f8452194a02bc3cd0b1a24b41d880e1004a01fc1f0805300ae0faa081cb0b10ba16841e083830786186c0a081248193166436f866914aa03243da4101962217ec003848d090e123c54986db0206149c14b84410556292c4688a2f0202294c39740fd891e1234158815101ea134c58d8855162217ec58f800709222a4c2c4850f0556149c081815705460a842518155121e164c147840901fa23720aac57b0cd20dd4137856f01e6062c0ac8155145e295c47641578922123c2cc86df0af619a452a8375019202ec13782c082072c4436d80ff0942294c2fa40f5962217ec58f848d090e1244249848f0992132c58780f512ee21040a8880d0dc61b6c36b843d08ca111422185630b120a941ab818d1636040c3c183cd1346115c0c3846305ea131a07ac00709962c3c2648b11163e12342438491091e2c4c29782af0b160a5c1ab8b8f1636040c1e689a305ea03d41b0890514aa199207ac0071622132c5878491090e0ac42478b13055e2c7c246852f052e0d5c2c58b8f1636040c1e6885d040e268c01882ed134e26744bc85fb0926055c52a8a6b0fe60a842e584bd0316064c22d843d0dc61f9c250874301ea2cac4e081de898f213c49144bd90560a264978b14840f1d5c36d873082af268c1e6803105ea0bb442e8b1f162614bc2c5851f0d8e0abc58d8b8f06ae0a5c2658b0f098e12f4101872b0e520a8437185cb087a1de447e844508b6115c01281930e2a1a64114860b02ad040e00384cb161e132458885fb0512159c35a895d12c225ec5878b1104061b6c25081030f82081c3458803162925ee151859906c219a452a80c90cc925e62fd8a7110da1d4c37882a110de21723a4cb1b12c61d224a3c90f0be20a3a145c35711860f0c145857b1616164c2d083d9051e0bc4337819105fe251a43ccad116551b763768a4b1241076e538875303b5115e1e6826f138621e44b58b0b01b60a920edc9db08ae0a8451c86dd124204040ed46df8b321b7c334497792ee2c42312c9db0c4925de56486e110190ac61588b1486c31d6c2cc872a86b30d641b085168563085458d40c181820ac24bac3d5076e0eaa2c6c3cd13220ea21bec85506f911de31786390b1903be07786350f0a11dc4978463028925be2dd80b292d70f344c883aa828b20c40a2496789e21c7a3dec5e70f7a09ec2fe495b87da06224aaca6f10e629924a7c9c70011085648482148f7b399472d84ed1cda014424f8eaf0f791db6418845082a7054c43447658eca1db40c549478ad2150a499c9bd13111ef676285951db63aac3de477588c61dd21e0c3c112f124366d88dba920702ec063859091fb2c7c1578779054923ae0c9818a91cb01ec2d0861a8eeb2c3c2de89c308aa192a30dc61b0eea0ac2461c7a3076108de11b85c2917b02ec2bc48ab9482291c595486991d22eb4476460f8c1e2c6a420c527052e110c22046cf91f6062a003c0071629183e42a860e8a6b230c204438189e2069c29a834f07021b3a307cb1b1386183c570856e8ccf0324333483d9e8a3d2c45e47bd9d82218c76b87eb0f263d3c79c8f5f1e96069c7ad834f09e21b3c393c53507011c561e08b2900fe0eaa363cb1f0a3614ac2c546558a36147c59446518a4e2b2421c45e590a621a2003cb110f12001a1a6c71511d507ae1a6871503d5149638a852485031c5439342138426251c14045a58e2a16922e1c34d0b85174e1a685e4876b0d341da41c9928e072211bc947042608da15ec94704260af2280c9470426140227ec94709f915464a382130aa1099e4a38266820f251c08343f384260fca2d1c2130ba5002e109800b1b0236621a7c715069d0e0638a83808b2b0d3474c453d842635fa184c2131af901461a68e9a800f001c58884c1161e1e14248808316360144485890f0611) (q (ReplayFast.packedGroup 6 0x126416641f189ce16a20f0c60705f500d6020803483bf3d5c2428f5883bb165c1af864883b72b1c5618b2a81d303a415241d5911a07420e9c787030d07464008bc9038d07065858b0f0eea16f44e1825882cb17042e14159905a1ec205bc0b70811055e1998a2e824b258c385411787860bb2087c8351425040e3ea8b0a81d3019409180e90ab904063c48b1e81df0a6409140e587560704437402388c6043a003c02316222c5431a8b1b000e242c497400791262c54588877f091a045c011848f163e0f3c58a8b1b000e13240778487162221042658b130a5e2c6c3178b0b0c6618d458885fb0fa21e144978463109e0394588808f0ece113422389ed0f3a10f43758700800f224c00340f9963e0d2449c400780462c5458d86351622001c485892e800f2c54588877f091a045c0118b15091e001c58f83cf092218bc58d80f9161e134c07781511d42215466381071a6e35341ee84d1098236145888f91090e2c4c6ce81010d8e18bc663810703ba0c246c78da51e66035c31c8b0b1636215473286330c6a10247a281c501a2174429e8d930baa1ae42ed85131d6e3b8c3c2892f1b8e118c36286eb1ba6394427788f712ea094c3c78e710bbe244c1da80510bce3abc13d8ec51db6218c3f58f4f0c22040c04d877d11920fcc4a185ad1b9e08fc72c8e6d1d0616547558ec11dae1e4c79c80531e961bbc139871f0b8a13c42e18f5b0b8204943b44103838a03442e8853d1b26175408381dd0612363c35c85db081224bc3628e5104a6374c47b878f1cca39c42ef83b50f0a118c58d88550dd6369479987f1031636ec0c98dcf047e040c2d683f30426357c6b08caf03e20f0c594851f08e1049627985bf01ff36c41f68db281df03bc58840f980462c5431a8b1b16221dfc07c890b125d03e6248802301ae2c543178b0b1636001c58885fb079e121c589885501fe16641b080f914aa29dc17a82ad079a13dc2bc83d9064a1b0409140ff891e12440118117162a18e43178b1b10aa001c69b81c501a2174429e8d851b261754663810703ba0c246c786b90bb6371c6e988f704d236746d2848d090e0f3c31a815702a23a8458885fb01fe3ccc31984091dc63e4409284d31cca1e1449784630d8a1bac72887f1031613bc3c78dbb032639c46e785df047e0ed408185ad042632bc32b83c30546149c2384125800e34dc0e280d10ba214f46c28d930baa008c58a862f198e041c0ee83091b1e1ae42ed8dc71ba623dc1348d9d1b4a123c2468491090e045c58f83cf0c6a18e458d8157162605447508b110bf603fc799853f0c663b8c7c88d4b07ba0fcc4a185ad1b9e08fc40f815901ae2c6c1508b110bf62a4c09282a3052e2b0c5638531138226d446f83670fa216420acce651ce2177c1da81039d6e2c6c28985e704f63994738885508123d143c2892f08c61b143758e510fe2396448985bf1cda0144279849f1d5e170408185951d8a3d5c7ac8eab1db6121476088630ea23b5c3f585c30f263d3c2e2861104e6014a0abcb110f0a0a3c58885fb12ee2b243788b1312f20d6442e415590060022092c3cd13461e8c4b5411796221e2458a40c7818e15e2081cb1b1d6e144c3de402380462c4407ec7891629014e7a28f3b107a3d2c02940f5821228ba076c6e30e51032642186ea811339e42008e7a810f1664353807a8107211c375407f90e612fa03cca7110d901561028b0f031616c429d402380461f8c58a40539ec20e02011c893004603d45888b1b00a61e0402a8057811617c202acae10f06061c20485e480a72c6c003802316220ac458f848d090e12442478b1300fe0f344d1899d10ba0bb417a820700ae0d5c42a80f90542014c14b8651158614c437187e713821a2c3944053800e008c589807f1346121c24883cd05ea123c15880f51622217424681511636215407c8b1f00ae0d5c1038031134e26742fd8493152603b427d8053163621541858b11040e2a4c0e981d1043602ac02a8b1308ae04940b28a6b0e51015645f808680a7014c42a80070922121c42e86f1040e123456f8ad106ce1cac3988a550d161b8c3f9843d00f201540c987c30d6e06242c2805b00e2032202ac92503160a8425e85ca80a72c6c42a89a3079a0bd4185808300620bb442e82a1081e15b4137845712d6003c070805311ca0154079834506ba062c27080050e1202241a140ed96221bc4248848705da2c7c246848f0b1610e423882ab0dc606c40c987290d32294c07640f986c2295449240c9836e088a043c2a105f5015e4d183cd00620bd4176885d0b12230c043805680ff2c6c003802301ea2c442fd8b1f091a121c248848f152601fc58d8007004603d458885fb163e12342438491091e2a4c26084d109a6074c0ea8855019203f41ab834903b6040436382a105460a5c32882ab0a621b8c20783ef04de0c540558b0b02061f542bd407f80fe0d5c1a481db0d8e03fc08b8527052e19445618441010e0aac371808101960c5415088550a62103c1f7826f136a270405580f916160f04123810281f31ca439887590d1501fe003802301ea2c442fd82b1163e12342438491091e2a4c2c4850f0556149c0a8807f01f2055c151894713de1bcc46e414b909a0fba08bc567054625744b0859906c219a45358a750d7a240c5958803162903fe588848d090e2a4c101807f14a6) (ReplayFast.packedGroup 6 0xf6417282e1074e0c9c24e80db01b201d443a4677859e19da455c1a303420a92453c55313110f5e1eb83aa905f221c41748a1962614bc0bd821a901314bc22e4777962614bc3bb47fd901208fa0dcc507088e06e418441b58ffa06d2374cb0b025a1ba2316cb0b034606840c285430c5921fe1ec892890eb06840c2406780ce0ffa436c54d07f62df424e81a3034209e432d82a6894736146c784a316212196585812d10c921866dd871490bb27c452c420f945e2f1451541f183e2083a09fc13f0311212e5848cb11299155632a8554908f3a1c028484392e2147458844d789ae394202cc05911a521061e1892c84cb026c215424984ca092241ec87d14b9103e2ac8bd5081d16962fe8eab0b4a3b1c3f743f38ea20fca413c5fb1611203644987890b1109560ff82548fe7149c55f85168fcf1dfc58947e580c60a9a1f4c9c307d11f8656481248e9b21544e1874c898f012c26347d58b76229a092c5f9024909d676b8274835f033c0d747bf903e39c235bc8550d6d07ae6c781ea8ec3080404941b383662c3a34bc2b50d2e16d436146f58a8606ba2b1c5f70ac5160658786f5029e16043b0818a8947169c25141b38366061a3b5c201055d06ce2dd87fb036509c6161827084db12843b5879c84b7096c13643f387e61efa3e7c78916291f0e3768a268f831dfc58a47bf8b5a0f820fbc1f712191d8e481818a8ec31d843b18b2a8f7b0ae40d7414593c605123dcc10707b91ed6743853c8f4f0d241dd892c8f470a940e5425d819e09741d443058886135446485c10fe225c20f3c30503cd139e05584e68ef33b1c76d4775962617440c2820105391da658580d703a11d9e5da85728ae3258c2b844879626150c0bc879c853b2c4c125829c83ef3674589848703ee231a3b2c0a301361f823afc2a5049d176e2d88590869726441a542698bb609a22e9c8f104d1094e2ed8252869f23c41294265869e099212dc34f04b5014602885d28e870144758453d80a23aba118c2310a790346068853c8e2b375447b43099ad60c220eac1d5162911de06b84768e03228458446f98efe2c52268c4d116291bce3bf8b14810f021c58441d183a22c52378c78916290a2e549828a828b242c0a24057811a015a375c08b0df11b7e49c8b1e8dbb02bc3f246cf8a5e2372366c77f162909662028258828715140a14035819a00d231bc87f0c6d1b163bf8b1483631b8c0d845ef90ea17ba30ac615161d13ce185843689d713ac279447d88fa11fc14c458588121612342cb0f0b761fec34246b7961e2c2c4e185bd1282126c22a82b48d6b1ad47ab40f1869203c235acf59142a292c19946b1931a1cd2357c93714b9017e585812f00bd1a9e58787f5119919f611c87c70931199e0548184893329140d4414999ba336c24c81488ccb0d241df866c8cbb22ac7ac4657813a157a146c28d0ad1047e361867300d609bc08f462d8152047a30dceb70bcd182e2df85d1858a17422fac1ff04021d2a0afc7eb1d6e057a0ccc199032e06122a8c55109e517c615c83c30f5617965c889528ba3066435844a989522c2220fc41f1ead171e58581390f7d170e4438a5889cf2c4c57087fb09cd16fe1aa85be8073086c01c822282ab2b7c0aa434b878a0d2c4b545bf854a212412c44a989520bc209bc137161513061a484c0885f3d5c7ac8a471eb20f8c3f68a41085d128e25189428b533adc76041c181560bea062c6670cca031414f4157961e2c2c40081c081eb03d40ab4209869208222cac82b0ae5070e0e18b088b0f26e4339402390aa008a2bac6070ae90c562fe83148b0b24dc0ac81868ac7258c2b9454187e6169a1a6cec11db60d3229bc5ad07020fca27bc9b9118913ae6c2855089d3118c42a80dc89cf1bd42c344e19962098226ace850b29134631781d0899326742a044a3894636ea263c3c305ed0f062de83c114461d32260c3bb075d12fe3a586fe83ef0fcc002895703ed12d666e813f19b510a666e8cdb0852052211ec5270a4611420a1c4b50a3e0f1c11e8554828305040a144bd881214da258cabf163d128e28e8d9c893f3d5c7ac83e3090a120c2744499800a1aba248c24b161d054e4258153145d08be6d88db3045e256a12cc19704b1123e125811e890f36746dd88c7090e1fc2216ce651cd908ce6d88db30fe208cc1178508864b3d3c14086111e723ccc2168324841f01ac1074437887a2e5c21b448d9cf239ec46486ce890f1b341f944658ea20592060c0c10af50d662ca85c7093d057e1ac828082a7057c0a944579ba623da225c04b022d111e6b48308888b29745f48a5888873a0c2ca4429832a1aba20fc30b1eb10d364318ed706990d7e74385e700a209ec75785fd1d8a0d7a200c3f31b210d363c9834c87df200443043ed87e616b21f5c40904850f864b985c2879f170448085c287832c3c23186f308510e163d3821e87073a0c2ca8eaa8703357c6b081f703261d921afc7ef0b490d7600284ee86b33ce47608828847f373c11f434587e636446d2434380920cbc17843259ebe0dec38f414382862ca218ac67d0b490c2e241848503110b364ed8a9309610b06150869703160ad45ea88330af9078e4598b0e80c7018c06681e2856322340c385b901650a2e4f5807e84bb1ee415240f590aa237415580f484b307fc12e410b8fb6042c2cb892e848b))) (q (q (ReplayFast.packedGroup 6 0x41238cc4ad05761c622c2c2c30b090ff620982a483cb06141fe8706837f07940b381be92732c7c29183f50ab924ce5878a950409163e25c84a50e7502ce2c785af016524a647b8750924b27ac491ca9314b112ce5e584b28fdb110c18288fb1cf119e654988ec8cbb15341678678828b22140a244f58fda1972008c011001e01ac2de84f50dfd19e61a4867886032c3c2de8aa50601244e1618658921b0a7c2d0490584c225a2463cae316350bb6437828505d9219e2cf87e30cd11ab60c385b702e508c61188d5f01a2071469b8b711ac10836584804f041906ee0dd8b08827f1ab409f47678ece2c62411c3d904de219c191461390ea184a011c08b00451e463c88b0a8fc31e2458a44a79212129a0dac1b51615158e2b18b18824b049458c47658fc22c620aacaa302a91c463bf8b148a2b02b43b24159921605621c3cb1f070e16221a8c8c716290ade1a8851485270adc149469b90462c52168c2d10d350b4e1698710820b041476648c191821bd2259c4b3163d240e2a682c30f4d23f600d801703dd23de010801d03dd23c63c48b1489bb2a4c4aa42ab85561372473c89305562ae42c448e5925e2c5239cc92f16290dbe53b859f06dd1b5e53b86d6820b3b3c1bb810488f32c2c2db863f08f11b5e36b873891bb2c2c1ec8069006d05a654e816891a72c641df809906d523362dd8a9d0645008e5498022845b0a64116813291932a4c40c85c2918f2f240e3473b8e7629720eccb6d03b11d864f883fb1526173a3a9c7e30ea5145604c876087ef2a4c28a429385260fda461cec70bda09ec2fe85c904921c9c1bd8f5f1e9e1fac43185a98b523b722a7c54f16352306223853e87cb27bc54a83e4840f1fa410348b7954a2502455caa5118121b63c48b148faf26e419b47979db21e4a3c8c24b0dd111b62368b1a89530ab4254477380d6238a3b5c03b08e11d263fa8803047115762ae8b1e8e772fac52d472193e2296454a46f583d22c3c6a68d550de91b2e6c782111b561b2a38fc9b9110e2154471470f81ae0e9a158c46305611c067af86b186f61c7a33cc3bf035d19de0c8877a8ce336742a8465d8cba3d5a247cb0b0152123a309c1850c26239a2accb0b198e1c4c27e44d3961217dc26943c986ce0f243eb88b687930d9c2ac41f387921c820f7cd5f1ac214fc58781f303dd197e038805b043919661dd87968c9309bc47146319636215432c462d90aa270c471454f84de0f642a745858c9a12b424e4067859e019a2aec52f062d019e0338b1f01fa2c42269cb091346167c2bc44a790e21ac217ec68b08c62a4c5324075883a18c2033c07516162c443bf8b13049601a40338b0907f6134c2a683d905fa15341fd84d308ee247c24e84a485fb129424e891f0c5a000449785930e022644043c3cd125901d60338b090c5e01d4588865f094a06ec35284d307f61f8c043854d094e12740e38b1b115619e43388675101a0aac2b7884d10a6062c49786db0b2602cc52a873a8343153433b406780ce0fec269854d0e910446147858480cf247c2ae82fd00ea1294156806716221e1c3c281a10a9a045c2a985a1060e0ac400081108abb2c2c2a6870e85fb019c17e8b0b0a9a1c3a17ec98d0c862c443c28787083a2c6c14ac9091265019e0d083fb00ea153448f837500ce153448f837504de19dc58581a107f601d42ae8b11101a0aac17e80d70cb6071c0008295125e15bc34488810c910bf62a681a103460a9a033c4a500ce136417e82ac8abb1f6c588406d80da10e2155c2ab16350336066855c8e9312742524741854a21fa396c3b50bcd1c3e1e1891f035d1c3656f894e80cf153432d80668caf196c1d443df8a5a0f7c08646258eb61cb22acc7d70e61042e0858b108a1f2c6c570874882972c6c150814b0315019e1678067054d14163c88b1289db1cec0c344c38f122c7a251c5530c4910ce231862487671e2458f413f9616171c09f41ef83de0622172c789163d01d603a8b1f0f122c4203ac2cf00e9089e5358a648353089c19641118cb60f0c1d9407587f6153458d8b11050a134c03a890916fa12740d484d316fa127448f811083532c2438685fb132208f4449891f0a1d04462698b7d093a01d413c828316221f6c142811114ea29ac0d0887516362424172865b07860ecc585826f0c861dfc44981c7101a2c4c3fb880705561fcc11c8559086615aa088c4a709a62df424e807504f22c441428875031e068458d89090fb60b9432d83c307662c2c13786430efe071c3c2880d16261fdc4038553114e0aac3f9898b131e1b4c08886db0daa16ac0d4870e886702ac32b41a988121ec2088cb1b0d1a1cbc3aa811502221dcc11c81a9165501d66c285a3094e34dc0e280d11b26175458d85131d6e2c443ed84d31dc614841418b7d04f221b4750849d10ea2c2465781a3123e063c12f8dc700ea11dc0dc8b0b198a021c32f80fd1b1e1d043bf8e511f2236ac2828213162636741a78457094616b428b876b0f1e08fc21084331e8a178472c8f571e660be41da84ed0bce14f413d8ec50bfa3b6c43187eb1e9e3d7c0d3825b0e4e13c47ad8f4b1e721e4c76b8ec11d56110c4e1885509fe15bc4b886070d521d54485878509851d9e1de82a10ecd21d60d1887491672c4c12588a08deb06e4193c723088d0b961e186f480eb085403484d3125a) (ReplayFast.packedGroup 6 0x2a109c2130b4d16b610985ac8a0f084c6c8425f84be141a0f4c25f03d1041e083850687832c3c54a83c0864729fc31b42e381460c8a170c2e105c51ab64d58b1e80230b140084695911a1ab233dc9ed1365174e42c8b0e835f0ae40d744dd933e2c2a0cbc9db09b905de0cb8176862f0c5c58f415990f60562011c08d0045115604f88ce863f02ac2f0417388aa1d8a03ac075196205cc03a8cb104be275c58f87c31ca2174c37a88010fb60c7c0e387870f0a035c31f831d0586229458d8b190221174e03a8cb104be07a40688d951b8e27342e984571b0a1b2a0b9cdc704be07a406889cb11821dfc0b946718b3a22d445787668ca71e1c3c289368c6f1b8431388371592284a20ec8710e6906e6142897a828f29dc39d40758f0a01d431c89d7163e18bc5858cc7020e18d431987c31ca21dec38e81b913ae2c7c3e18e51134a051c36441b98372240c58c882d10d615fc20441b983d203446e3831d0dea27346ca81b90ba50cd6161854d0fc90c8e34c86db0e6506e64d4845680eb371c4eb8b1f0f86394403a81b9198e041c0f480d10efe05ca0dccdc70d9a05cc11884d11a9905ce4e689ce80eb1f740b987dd09a21bd40838cc500ea27740e387850d220f0c0678357037218dc3ff8b1a837317bc38e892f028e1b24161854d075101d626886f5020e33143c387dd038e1e1406786950cf601d40dc82c30a9a240c19a89d9163106e618c8a9282e7331c08381e90dea06e42c1877f1a6e071c44987870f0a2c4c3a2874716160c8c13780cf0ce22c2c067859f083a05cc00087d5161617440348a77030a194c41e816302b91f563eb8b1a8ce30c742a687f88647167c19185f114ee24dc338899502e6051c453432386461f544278b1a934b0d5c161854d134a21024eec08b012223924ecc5fb10cd25a63ed896893af1e2458a44818baa12024e7c5d3139e115a4eac4570ba5120624085d2939f365410847c38f86273a4e9c10703d1273e6e389cf069d1f0e58a80d1046207a46a6810704be331c65888010c5e1f8c0e3477d81fe23f43be87c293a309fc15649cf801617546c28d92939b002c6ca85d4837f12dc0df49cb9616331c38981c89393008c2318a9308122962338c55314c91396016818886032c3c400830082ef05dc27245018a0219c24d6cb0b049626b2034cb0b07b201a24e2c789162126fe48f897a936722143d848bd817222f2165c2590595130615c84c085c709f4171806c908719143ec85530f6120ee13789870ff30f0c16183aa81ef02fc07b41e3961e2a940f1820503151dae58c828306921daa338c8430ce11aa614187f880d32c2c034848e8a13209425a850909dd06ce5878aa50365079632681e48bb30174094454b8bb22c3a1f8cb1b12160fc21ebc2cf0a960f5a2dbc6990fb602940c5859d06221cac37184b908711546027804b0e5105264b885510d520522294cb0b0b6e200429440bf817e238a40dc1ed161d0d661ac84428067231c207402d805a00cc091480b90162c7a2e0c88710360d2441d898889ab110c26a873f0b8106be1e181ae898b276c262449d8586153424e485983c62f0442c49b199ba336c41286bb1201233e05788ce83b32a4c265844483af07640eb49af84fe0622386caa1100e1c32407c80f05411bfe3f586fe88cf2c4c2978466821b094408646a38b7a1a8a4a9c3c30572254a2c1cb0f1a9614fc4cc44818d96115a08ac1150212160a1f7c3ef161d0c5e2408b9b062d0d1e0558346935b2c2c4cf8773020526ae30f81ca92972a5453248c590a6252a3e5c855154a23122f0cb1b10aa1f2a2efc5df0bc21cfc738424184822c2a4d4cd850d9522de42a88b68bb32a942ec43dd84be0f72328c6510ae51a8e4e186a2934b1ffc58d4651850a194219bc78708c60cda3afc5d10ebd1a5e4398696933f01a41ec810286bf1e3c2f18e71076a0d7a0fbc1f7047d205648488149333355422349978e960f0c32b465393e2299454a43858ca60e1214dc8c70eaa1d5c14d499393d614e219bc9c3066e074a182c4ff0609255e6d48dbe860b255c18248eb8efa23aa4c8c5fb0cd121de54a887683c30a840f0818a896712cc58f40bf817e23b2251ca9509451e8e3d18b1e8bef133c4c845758bee15d24c8c52d0219261637087328a5314a4585494f95be201c548894e93072a5440748ab88c624922e1ca930b8505264ac81488f87256428487f088831f0c37688ab0881260654a8a5892ab29dc4aa489d913a226c394435d904a1b941ae81ee92ff12e42528a6092fb231c56c858a8c330f2c02586188aef0bc42d082ad0aed25ee2528007093915d635289630ae925e63c284e892ef1e14588493b82c224ea38cc4070e311c0e3ed87028ec7126c3b149738f3e26e44714621918e2b643108b1e8fab061c38e87d492d31b8439449578e7e110a413ce6d0fdb110c3f68e7a8e0303fc4ab46ff9e9e17fc38041b59616270c0da44a9855a209c25442c9833e0b2437f495b918e2b644444519869214624abc51d0fe22c4c0018959031116c658785b10eb60a6a3e1ca4b0f8505664f6815892ab21f439d488f911e224439c49478efe2c524a1c94311221cea4a1c40914c123ae37288eb03dd25061ed813288fb2a4c2318a5e887b11f4099441791261e240e543f982c60fe421e440f881e2c6a082c4170006)) (q (ReplayFast.packedGroup 6 0x1fec01e883880132a4456f8008814b1f6c05242f981ae0ea216fc3dd07da25c47328165136209820f9c1f30755057658c852307761daa007c00f0c3e057215bcb1b039a027407b42b392e21df4275425f9cb613fa0e6c1cd16350906552896482e72c2c2de8173048108fe1618840844712b424e421f908e06fc028420f878617b20f7c7b907d907ae47583ec83af1ed429e81bf8e7e39b202fcb0b07b2017a098c4a5026106ce19489d082630ca413f82f080ab2c3c4008054823f118c52c40e384be111c18488a907b90276137859b17220eaa042c1d7161d016e6c28b11120e08fc28e8d9d07d9003658a874b058a0a9441b82b9058617d415f809d1ca2016c3e18d37023e021408f82c305721d2c0c7808d11563e4454982c7013a016c2628f331a6e071472887c3058a0a9441b85f5057e196c04a8f671cca0f0c137839307223b8c4448b1b1d6e14bc295852d0c622154289802310263d1405580bf1616331c03585bb0abe003438983d5020e2c3c5888d851d4218dc3658d8f0252039c071812f026232c420f8233095e084c4308733127a0ed42f3827b062a1fac4318edb1d8a1ed44108555107d021658d818f011a22ac7c88a93058e131479981c51ca2196c1528f671cca21542898023010a2c2c66382b70e26024c05481071d422c446c286370d9613dc7718dc708ae1ccc1da81bf03d621140738cb10efe041c6c78213038a18dc3658457127a367423385ad1e8a08fc72c8e6d0fda14f475585e91d8e09ec75b8edb1d82218c0d941eb919639440e281070c6e1b2c22b893d1dc6363c7508f911e662a4c5878d4b0d0a138c29f87b91b3a15041f687d5047e17a472c827b1cda1fb47558ec71db6218c3f582811e721e4c76b8eb71d8106fe011885515260b1c4d687e5102500b6023802d05d506ce76b85a8823f0b0c3a58a93031e0b1c2048a58813b1d2c1618a93031e12f43a582c5054a20dc15c82c3031e0afc32d85f5058e0234455811f04de0e444448631163602ac339855f001a228c44c889f162202743b087f305bd047e16182b915260b1c39d88a3010a215458d405b80b62c6a042c86911d201ac2dd848f161d016e25b804b078606fc175883d02861d2c16282a505720b0c54985f5057e196c04a818f058e21540f784b700960f0c0df82eb02860ae41618a930e96063c15f865b058a0a942fa82c7011a008c4558b0b0152016c0118b0b10aa2a4c163826f0722204c476830d111216ec19f852b03d62c3a02dc05b06721bac248811e80b70b0c15c8023096e012c1e181bf05d620f40a1874b058a0a9441b8a930bea0afc32d8095058e00b40c4819502ce10dc042807100b611fc52c874b0572008c58580a9011e023442a8a93031e0afc32d82c5054a17d416389f10872083c585854909f204cc10f88450365083e17c824f127e07320f7c40903de215425b88690e9a125c1a0833d067e2c3c0b3816f086e0c2c22d807108fe20b4107824d044507be0f7826f07222c444768789092e0d04444816709e620b20f7c855096e2a4c585802d015207bc24b8167086e0c2c22d807100b620b4107821e83df2c2c549811f0496190458741eb928204a20e6c9b901ed06fe41e8f331ca21d2c16282a5106e0ae41618a930bea0afc32d8095031e3d9c16383c304fe0a0c16c81ef1d4239e40e689eb13da27bc20481eb07220e8c52e8dc71dc62c6c42a8f911d4239943e185e3076a02540c7851300462c2c66380930152274c5888d8501a20eb42dd82b3138226d475b85e704f606fc0d9878f1b3a1b2c6c78da508ae24f43da8ec51db6218c3f582811e721e4c76b8ec11d56110c7368e59120e36c46d984890f8a1a2a1d6cd85198e274c0688b1116163e440f78b0f1a9a21146aa80e7025e111c658822f0d96363c2ac84570a8224f448387b51cb217a4736827b08863aac7638edb10c61fac1408f390f263b5c75b8ec083d727ac7c8818f081227c454982a5058e217c3d18b1b1d6e10847a28b111b0a215428980231eae2c2c05481eb072613da0f5c023198e274c0688b0b0b4621545498e65058e3b8c1d6826f102602fc03585bb161e35340948d551b8e04bc223823303d507361638858837f2c2c054804b108a123c0718299039a06fa27bc9b909ee26b458748599526296241ec2c315260b1c4ed8a58906f2c64141852311a520b6463852f145d207e51c8627054217e43fe410f8316189c08745ed808e18ea2d4c79304d5041676285ed04f616a476088c310c63d5c7ac826b14961e4c0828ed6864b111c391810684d709ac192481b87da1c8c2d645719636181c2b847fd96322b242b544679626187c459443f83fe119a1c6ca7f087d0e1e58d8b1f070e162458c8357071908a631b82108443091c11480a704410e9e2a68875123e03641d347e58b762c3a3ebc3dd07d910fe2cb8968887710fc5be843a8f2b25b403687948fab39443da853d0ea239b447b89591cb210043fe4107820e111c18488a90f711e3e4e985828ec7141c200853f103634da240c5a30901169e2d386370baa08444ea41c993a6072229ece890a791d0e744874280a33a2402847479d0e1d0a2efc81f0bbd1cd640f8e728e671e3c2ef47158f1e39ca37acdbd0e2908fe6de823e846308c46c946c984623652005c231001503460688d928c6f03446ca45a781a2) (ReplayFast.packedGroup 6 0x2c4c3e88893036e01ac7288733005e144c10a8ee3003a01ac0db88930f121dfc58987850f0e118c54984450e7612e452c89f1081216e43a286910fa236746e389d31a9a3554192822908ae3d142d38e510e6600bc10a8ee30a262c2c0588f3310aa3d9c7c88b1f0fba237c1ec82b9036217c469b8caf038601ec37f8a7502321ee41ae83cd133a04742e38ea11b4a0ed439f8e590e6a17a413d807d04fa0bd413f813f0376048200ece65127a011475083b501263adc2f3827b003a003414682591a6e1ee404089150e2a10b200ec9d31aaa0c942d3822908ae394439983b51d6e179c13d893d16162c4c0db87dd195e070c03d801d134e03cc3da8915014e171c09c8b5b07a1024e73281b716262a4c222873b097229644f8802f042a3b8c28985fb16163ccc42a8f451ece3e4458f87dd02da09642df808701260bfc073844b019e04d413c814081cf274c6aa83250b4e08a422b8e510e660ed449e8b0b195e070c4d3801d122a1ed42f4827b01e5024e2fd8b0b0fba1f0c14f8279019e0614054809301ce0f420b6c9d31aaa0c942d3822908ae394439983b51cca24f40db8b131526111439d84b914b227c401782151dc6144c2fd8b0b1e6621547a28f671f222c7c3ee8d370dfe29d43dc8183023a09ac06783c3013a04d447683d102da06ea135cd370f72274c6aa83250b4e08a422b8e510e660ed47a28f911b3a2c4c657835d1b4a1cfc0eb8e590bd239b413d83391d563b1c76d886304d61e4c76b8eb71d81060e7328ee30a262c2c589829f08d6033c04e828d1d6e23b42f3827b0102125c17a820f135d050633383d081e73adc28e8f59085e0f8c50a818301e615ba00ec9d31aaa0c942d3822908ae394439983b5003a186c13d401d9ca2274c6aa83250452115c49e801d0102050403e42ff9616029c2e38139072a0f420a0c4fd13621ed2040cd9d162606543ea807c808b00bc5858b1f0fba148c0a883bb037a25b428885450a92231c29580450fba0a340e1807b1262249c3cd85c6808b1edc1c883a103ea123c3a58045010210f40a0807a851b2c2c06785d8837702ac16e856f03022caa03ec019083e17f475b84f6805f2c7c58c815d0692148c0a883bb050625b41c883a106e600ec036807d03ea13943ca802f05d506c612c84b705721f7458585d10b7e06c4201827909b20a340dd834309520bfc0c4816f010906c6585854300d2061208cc4b914ee1e2458f82b902ba17ec5358a750efe2c4c3e881b70fba01ac1dd81bd0506148c2278471036206ec08c88070cea1a3c34482390bda249c17d42f7963217ec2b985cb133a076a0ddcb0b07b223742e380cf0375012658c8523096e0a0c1dd837300760ae4036827d0f2a012417b44bd952612f23bec49f083e02fc137803683bf110c3a141059186077c082471f9526102453242cb80d20b2a320c2c30c8113061ec84c0810f210404346f588ee021a1f0c75107c113b66ce8da50e3e1bd21b5ca710dc2095c46a89e309d900ee14185230075026658c83cb01320daa296c7bf0a591cfe483877d00b51c566ce87a516250d367718f331d6e3a8400586c90baa39444e9822904a6115c39983b50bce09ec3dc8d9d162620b4732873f12a632bc7a28f331d6e3a8400586c90baa274c114825308ae1ccc1da85e704f61ee46ce8b13163636146c78da50e2a396439a8ec51db60d3443184430fd613fc18a8f571eb2292c524848309de23ac28048059ca220122bdce590e69075e6ce8b131ca224f43ea81d70dca016c72c4087810e15ea41bcf451d423ccc75b8b1b127a1ed47628edb069a218c22187eb1cda0c5472c8f571eb2241c2418a490e01047e549811e86bb10041ae8506905b3a847288eb7163636146c78da50e2a396439a8ec5069a201640288270dca0fb2402ce511cda209c221892907d91fbe2dc81d282b70a840c58531052e056a153c00d054d1cae05e80b90e551f961fd84a50fc91fb6485867a8fcb0b0c0ae44f3880213ca3f1c4010a811a46663869119891f4e3c381108f87112c0dd47bd82f6136c0424433952610ca39ac73503ad1e966c2866b0e291dae6ce8da51626218437a877d0e3f36141f6471580b61df448346ff951629ac52e43399ca2331c5858d3708861fb473c8e7b13620af419c88fb11d50cf65498816817702ec05c833c8cd317f43da84f686e72c64141852306e50dae58c82830a460daa32cc9c51f2119061638a9314b110b658580cf1cb21cd40eb8ec51db6218c3f5826b1e9e1e4c3088ed70d623b047af8eab093e110c02f842c8bb32c2c053812d07a1006e00d801916160a6406785d88b8320142e045ed8c6a1f8c2c986688b5336cc3d28b108a7b0d241dd87bc805714f4013802b0cb206345888b190056009c29e8b15094a2c6c48482151612045c142867b0e71157e0b2895901fe24521f0c70107c10d3658c8ea10a263aac1a643478fa60d1a272c03709c914f60d18b0f031a14f458845558a9a03e229ecb150f0e1024382452d8f6a148228ec5fd09ef3b143f786b089e7369402d44af9d8a17a476d827b10c61bfa248c3310c7512262898eb91d8111fe42880be88cf16c40a54439962a190c0e843ad95261c7a1c9ce590e290cf63ee899081cb19bc072430b8a46145a184cb0916161c4c6588cc71b8e14fc69b8b1109d61b146ce403d836e))))) (q (q (q (ReplayFast.packedGroup 6 0x24c58d878911261dfc3c28787162600944d18111017606340ba4025963605b477187870f0a118c5498b1b10aa3944049877f162605ec2978d9d1126057c3c48f910a263adc2fd87dd00d60fd40a88889039e0a5c6c28ea106aa0d4c2d180030fde16cc2de8bad13da05143f680831a9a15c479982850fe208c40c581810bae255c7b38a5f04a612e46e384570e660ed42f3827b006233144e98d55064a363c6d289071cb215ec7628edb10c61fac2928f390f263b5c7608eab017202f40bb85bf03321d2c0124175934614bc2fd83f502a222242df81cf052e0dbc1514025897e009423a40bd9a6e1b940f740b992e20c12018c79d02e9000e049877f162614bc449815f16361e2444487870f0a118c549885502f600743ee806b1616092c30588b30f3a00e40558031000602f405c85af0e6e1cac22d8731125e12e437187ed050a10da018c7dd0bf62c6c3c483f50a5e0a5c4448175039e05441c382a10546287456f8ad110de15ac17d89a7133a0a14137818114be131428684b90d161f1425086e30e3610dc0fe845b084600c41cc812282eb1f2436d84a082db08540afc15f0efe2c4a0afcb190692024c297878906f103d631388768127057c58d809301ea18d40ac892e82bf00743ee81c6827f150402d40f581ea1e2458f40f581ea15340498787027e18d425e413f803a0d4209dc4d51d5504e66aa832481eb1e1c07a411991261e240a840f58f0a024c4498b190f1205340a889f114ee11f2075c789163d024e0498789163d024e3c387dd003a024c3c2854d1526118c0e3863508122962073cd9d09e5024e37980e71632057c58d85130c5e331c5898b0b0cb2024c6e380f50c1634dc083816d028a1fb414281811ece03ac2da8d4d069903ae0738b1901ea057c58d816d0fda0a140c08145110a025c3178dc70c6a102432c80d701263b8c3ee80eb00ce047a075ce651e66331c5898b0b0c1634dc083835715262c6458d851304963adc7508e5100d63d9c23e84b9027232bc146813f023217d407586728273399458c8b1b0a263adc7508cc713a6041c2d3822908ae1ccc1da85e71e6609ec42a8b0b1e8a04e473c8e7b13620d04133877d027605d20c0c2c307f626fa0bac3150af61a7a0b6c15f0c6a24ba07ac15f163621545498635081218bc58589c501ae039c58c85fb01261f74127826f07b205b40ba890b112603d20bac15f0c6a24ba07acb1b10aa2a4c444895b01e905b605f82c70956163445e415f803a0d42084c855152628bc084820a8283141c3918400827f3ccc6638b130c1634dc08380cf1d6e092c73285131ca201ac08c885511da2c4c1ab835504960a3406785fb01d60b141c5800d1092040c0ba80ab027e050417d4119998e274c7a2806b04de232c0fa8e7b025e127c08c41418db60a82075c117055a03ac2ee812912c6070209fc8ed0c621c5c14b826c8277038c6ce8b1306ba011209ccf331d6e3a840f480e30452115c2d38733076a179c13d8d9d1e8a046441b849f1b4a12d4283413585720cbc107412185a216fa08ec9d3045201f40f68d370a0e1daa08cc2290b4e115c1af40e78f0e039a079c259091e0612073c0f301ce18d4204878508c618bc0498b0b1526240c52c40f38f122c7a073c01d0fba071a049c01d0c720d42043c73d0e5d021656f8332810327b4497407d880213b200ec06b036e1d14449877f0f122c4c00e807d0c2a0c4c0d18b1f080e15343d1407d9636215400e87850f0e1f4403e8081134617ec38e81b70fba01ac03388d910ce06b408e8675161604d406783d103ea02ac137856f05ba060419d867881031dfc5898789163e00742aa8b1880fb01f458d80810f0a1e1c03e8b1b003a3adc3bf86910e8a35344e98d55064a371c2d3822908ae39443998d370f7210cc0338e650f122c7c2a685131f221dfc4498f33029a3a8410a83b51dc6179c13d8052810300740cd87850f0e1f4404082c30f122c7c2a685fb0efe2c4c3ee83fb12f60a143f6892f0fde06340588b0b0b7e021a040c9b90f3e2052029ce511e8a36746c287151cb21cd44028ec51d563b6c76088631dae1fac3c98f4f1e7218443778f4b00a6259c1398f5b0b8a3d5c7ac8a491496120c242870111d60fca03ec01d0f122c7c58c877f0aaa2c4a03bc18110f101166d2873e803b2c6c3c38785003a01dc49b8a770e75007603581b70e8a1e143c3877f162600740bd804480ef01ac0db874511261e243c287870efe2c4c00e8b1f0a5e01f458c85fb07ea1444293846301021ef45498a59010a12dc3c48b1f0efe2c4c12c83f50a5e06dc449817b00721f4414e85d10eea1d2c2df800104f224bc22584270162070c1e68076810b2c2c40387f70b721fbc3c58869051e04ec0b882f708a2269c11c40818e8a224c3c4877f1626007403e8b19042a3b8c6c28f331d421a446a689d31aaa0c946e385a70452115c7288733076a144c7b38f911b3a34dc3dc87151cb21cd42f4827b01021e143c381b7003a1dfc58988930f12118c03e8b1911c2236c46f8a59163e2284055856f1439020673288051d563b1c76d886302bd01f658f834912710116231836b03b2021200eca9306321e1c3c284631526296420485b90b5e02c40c684451e6627c439d84b910aa3d147b3877f0d221d146a689d31aaa0c946e385a70452115c3c48f91163e) (q (ReplayFast.packedGroup 6 0x21cc11b405d9b3a39941088d8f08ae369449e8733039e0ed448385e70042256413d87510cd1006e3ef8a730ab500563bf8b12801f021c58580cf001e0f0c02e824b002a096402584b70ba2182c145800d0a1606b410080a9012a006c0c4816f02ce1dfc187821b00e213e4281843a802b0174585800f1636021c0178e511a6e005404e877f1d6e36747a28075198e274c08386371b0a1b2c6e384570e6615347b387891f2217c438985131dc602c40f686330c6a10243c2811e8163331c0838d8f1b4a39944e986370d96115c49e8f33163632c442581f10e7e396410f825d0bce06fc13d8ec5020a3b6c75688630fd63d3c30886b11ebe3d5c7ac84850906292452583e0813b003c03a8e51198e274c69b81070c6e361436580151b8e115c399854d1ece2e440178b1b0f123e4458585f100ba144c77180871e661dfc75b809d0f12224c49c409d9d420ed42f3827b021632c40f686330c6a10243c2811e80a72a4c52c80b711c500566638d37020e36146c7877f1b3a369404e8b0b00ba003c4e986370d9600bc58d87891f2217c442a8a9300ea394406785131dc6021c6e38457002a000c07880b11ece1fe413788e3110a222c4724015813a2c2c02e800f1b0a00bc58d87891f2234dc2f880751ca21c4c2898ee3010e014c1fd8405001a3d9c3d3801480a7021c7998ee3161601740078eb7163600bc28980751ca2331c4e98d37020e18dc6c286cb08ae1ccc2f88e65127a363c3bf8d9d1b4a212c39f8e59043e179c13d809d0f123e4412b8ea100a502c67998eb70e663a841da85e704f63d147328837003e005c04f822f093e076200acf331d6e3a8466389d3020e18dc36584570e660ed42f3827b1e8a363c7328cb11096084c39f8014813b2c2c02e800f1d6e331c69b81071b0a363c4e986370d9617c40178b1b0f12092c1e18e51019e3b8c04383f50a5e05ec13e80b102be24443bf8d9d1b4a03b40018893052e1ddc01c87db0bf625dc7508f6707ea1e247c888551526399403a85131e66371c22b8733076a179c13d878708c625240e088e30e12270404e84cd1b66128448386e31cb206c47368ec51db6218c3f582811e721e4c76b8ec11d56110c73c801705b60b6437b40ed998e34dc0838d850efe0174007802f16361e2458580cf010e02c4750827d1ece3adc7c885f100ea394438985131dc63ccc658884b023a1ccc1da85e704f6371c076410b998e274c08386370d96115c4a680ec80132704401800881db331c0838d8f1b3a36947328e511e66075c39f8ec51cb23b6c12e81f4816314bc1fa86930bea146202ec77f1625005641b81cf002e07aa007c873001e00bc0338146801f0054076800f0a9a2c2c58d8b9110e60cf412c8a930786065c25b85d10b3619cc47c88a3098e1abc13c869c802b2c2c076800f04b202c2007cb0b01da00bc58d878914ee21cc1fb828d0ec2095c3ed81590216033c19a823f002a003c488805c851b21cc0a3428b819e1744153427d806208fa076c77f1625017633880ec805f021c58d827d005e1f943c2878713920ae43f28463023e163c4f8815c805f021c58c827d06920efc01d837305162c2c1258b1905061f9429188930f121e143c3811f08c627c42c7879500ba00ba145c77f16250416799810484fb2c6413e8a930516155418c427d8efe2c4a078c349077e2c6c0788003102624b2136c7e1112615720d6c259035a06120e4c1c9088d09ae54a8a60810f021c442888b125d021e0438a930889060e2f2895082bf0f0c0af83a90bea072a0bac3b50bd103c613789b901e1021e043854d02e9021e04383fb02e905de32182f8810f021c5858b1b02ee019c0118145125d05de08c8b18813b26e404e408782ea018c16183c302ee019c0678b1b010e21540c182a5152606443c38973013a118c4714183905e08fa0bbcb1b163209ac0bb8183019e14f41d6890284d70e2458c40878006021a133c6470ffe210a105ce65198e2c2c10582de84bb39946638b0b1cda209c22189b10b59095e58f8349061505de04981768463002c2ea8d85046107ae04f849e828307ac4b840f988ca1712022c1e91aaa03e427e8141008908de53b871e844726c4275420d83de08ca105c165004225643a841a9835209f20fec6530e7507d64318eab0fd63b04441828083e3099c40d41bf8e8e06fc3a141ef99ba1b0466d41ed8fb6071c00e87850f0e118c08f847b0811076648381cf8bbe06c41da84ae83872a7422241c194ea1cea0ddc2bf035906c673287bf030106b602584b704f2045a0d1ce5b1cda0d620ccc4d7046d065e12c800c804336cc22a8db0803f008400f8914813f026c04f848c803302b4057848c802f005c00c891482a32c64150815083071e2458f41818f6a135c2bd4177810e05d63c48b1e81f30c9c07140bb876a15ec2f4827b0b49021e04380f916361e1405d40879612065c4178b0b010e1dfc589825901630f0c006825c810f1f6c3708a710d1a021c058872881f305dc0ba8b190fc203e20bbc9db04ad05d63bf8b12829332c41ee8b0907da05220b6c04b07960a0c30c8b830edd02c605881f10419057e205840d004905462f9890f0e1502f63ec84a6817705143f740b98336088a018c3f5123e132c252849c804b003432b4003804a18d40af8b1b000605644974003804a18bc001402582be) (ReplayFast.packedGroup 6 0x1664438922801f3d7c2784003801e000c58d870d00d2221c02c80670f0e26f43218909075a008c5498409052a16cc113898b131e0d443fb807701661b52007c06901a22c6c02c8087000606fc3bf8b0b019e221c12588551526003c4dc890900ce161c05f8061152602f44f7807e80c3129403182c30786018424b820f135e0ab2030c24b032a05bc15b8347118e086c10e865f0c3e018413c843681a31dfc589406980b2000c58d80690f0e26f43218909129e1e142a988a703821cec535835113162c6c4de864312121fdc03b823901661b541f885ab125d02ce0ed867d165501a60598b0b00d2033c3c8877f162502ce58580031636033c034812d0166029c094806b075902ce3bf8b1280d3130c0688b1b0006016405980f31616033c165806905a22a4c0d6887d102e02f2079cb0b12120eb4443833d00d6033c2c380bd009612dc42a89b904b22c2c00685d10c1606ec1e180f30c3e0bbc1cb85dd12b61aaa068c77f162502f60ac80bc8167000c58d888f1372016458d80d1020e000c4848b0b0496137405582fb0f0e255409a82b90e7612e40d98189032a0a842e188c901661022083c77f1625017e58580cf00bd034666389d31a6e041c31b8b0b0e26000c58d80590a2624240438f331372221c10a8cb1109600bc35c878910aa2a4c2e188c9017e21744c4807503922c4c6ce876b112636940b98eb703961ad406883b50bce3d1475b8b1312aa39947b38d8502f5034675084250a4603420e5ca1d063e22ca0e4c7db0d3505ee6ce8e511b8e03f439f81d71cb21a84402826302f506fe3c48b1e82f717f475581171d82092413a817a80b31e2402c41a78ffe07320d2c7231331011e023832f05d5065e760809f0705046608387230391016658c8b1f00b20fec2a6811880b3000c58c8349077e021c2918955050600ec04c80591526221c2c7885d0f6d016616383a30c821d2c39d805910bd05ee340810482ef18040a983651e89052679c814882e739942f184d70e65059e76b81a482bf17347ae41538fd617fa0a4c7eb1ea1051e7638edc82433b142f5411d9d8a3b72005c00b0ba9045e7c885c882173e440d341059f221c9a078c29b161d03b60b98b0e801f1ba4007403d900200f2070c8c5030d037e40f8b1881a718e42e040bb815e0b8a00ac015163500ee01d8b18816f18d423d40b18efe2c42054c555163d02761108b12812b10fc589405d8efe2c5201cc52d036100be07185068007000c3c48b1e801f21942ec826f0ee5000e001800f0a9a02a458d802f05720f0c2a687850f0e2a4c42a809d13da037a017c0030a9a02c200ac9c30c61000e02e809507860ae405b835300060644152865b0e9e0c1c1d540039636021c799802f001e00e47a2805d00ce3d9c04a8e5107860ae42f88cc513a602dc48883491d4200540908d37020e034c03a87891f221e1c2898ee31386183c549885508c6367411480df13da1fb4041847d050a12e40d982ad085223ac19888b711de353400185b31b8e36143dc814919620f8c22b81f101ce396c18287330175037e3c3846313860ac43f7804f092223ba069c9630c0e270c17d40b780ba025415c83c3005e019c3ed80391636003c4a780150f0e0dd4336817704de034c06a8849060e0c6c31d84d9009e265c310819108c60ac40e089ed12161fb41f8810908fa143436a828512c224ac25c81f90aed02560178a7716360174033800f016e27bc04a40b78bde1f4a04aca930b9d0176007805d07f602a202ecb1b005e003c00a80950786215430789c31d6e1e243c382571d42037c48883550ae20174070804b035a188c05b863a81c33adc007802f0c1e005458d878904ae3a8406f8911138621542b8805d012a0f0c01c878701da12940708191054a1d3c05b83fe81db003c05440e18f0e008c2048a9313861f6c4a781d308c61fb423f80830ce60a140c58117055a1b6c084804f11fe2b44398877105f9017658d8087005e003c00a809500ea394442a8a93138600e47a287891f22144c7718f33058e0b0c0cb88130e9a02fc7b38d37000635341f18cb101c61b246c28dc700b9037e0178b1b0f12224c00787870046102442a8a93138600e4444895b0c62042430380df110a24ba06fc0bf02a6062a068c5310a2102c653b81fc81532c6c3c38023081202763c2811e807302741e180150a5e0fd40078787015215342a28b91128e224c058826d0f0a136c09a82b90a3600e4085880881531e2400a80a901da04840438015005e2c6c3c4809d015203b41a98d850be233144e980d100ce3d9c29082b9026a136c1fa82571d4201d41e18e511d6e14bc7c885131dc63ccc69b81070d96363c07880d51b8e1dfc30f84571b3a1b1c28887331b4a147c1da85e704f600e44048291045e241c72c857b1d8a3b6c43187eb05023ce43c98ed71d823aac221830309fe18ec4b880e101be32c466d81f081e302a415c83c3075600541fa8789013a02a429782b9078603b41a980f10a22136c183831b020a1172085c303023e18ec4f6804f056100e60bd845f0836108422d82ad00720cac12641058836108415640f18c3e0c1c3a740ed85720f0c1fa81cb052607fc32b40a9802a003c0548031016102de549830d0f0a118a058cb1b0f0e1e144e440a987ea105a04ec02f1636003c53b809500ce07f204ac7870046))) (q (ReplayFast.packedGroup 6 0x242454a86ad0c4222242b681cd01ee258437686a7103223444c4817f0551069e58a8003161e1f6c44383ad0b6a26e4016890900fe1e24449854d10aa2a544ad82af0d561d5407b8a5304050106020802b019902660828248810f3614043404796160f0c06781e705dd00ee2a681ae805b011c01682b90f562c2c58c83cb162a000c58787e1163e1e1401d8b1500062c3c0d381288077026401d81df152a07544f6897e808f07b458f81a7162a000c587802d16320f2c54a80910f0a0a0c291837300761e1c02382a70aa612e442e879483db1e2458a41a7963221b40544091962a1e14251808b01222392016cb1500062c3c58c83cb034e245c58f82830a460dcc04c803b03da00b458a8885111624ba016cb1b154a0f2c2c7885d041a1d340ef879507220e8401641ed962a000c58781ed14e1069e58c8b1500062c3c3cc8b1f050e1e6458f8b1500062c3c5528b19050612941fd852311261e143c38939062e1e7c58d88c7034d0a1e14389030ed10b7e13789b90ff108be587880108cd03fe4ac80ff0f7608ba09fc13f1051077e29187b70d522122023c2f303be011a16ecb0f0eb6176a16dc909110e1bfc11c846c807336745898d4b1a6e0acc3dc873e802f3ccc01c8016857b2c2c66387130579065e27085c4823b3a842bd86e71d422c64350811d032e10aa13cc59d0eb61a1c13c42d1817e352c58784fd05a10b66663878f1a962c3c2ac82d18a7e0d1213cc59d0c4902ee6a58b0f01761d5c65882790ab10ace3c78d4b161e34dc29f87b90689051e3bc8489028d037e06f8a12834f21540b98441034d09ae58d8b09012606d203ece650e7e1b9c043401f8bc61ccc00f801911d601f211bc6f1163d08162ab86090f660812115cb1916362c24239890d054208720cccb190bf6035c3bd896b046d003e135800e808b331c6a68caf1a6e0f745878045162104fe09f8ec0810f06641c1801f0032021a09fcd9d16260acc087813e82df331c6c28b11195e05bc58441c19b0a36743358e6516262c440fb86e70381060622b818083830e0c40e8821003208ac0cc8383038225c2068cea103323b04068420f820a20a4315800e830306c410781808017002c165c0630d9104e609c86c880b71f8c02d40d19d42034200ec01d162105564dd81548027004c06c875e857f2c2422484c906fd087e10f8b18823f2c644af8594803b2c5458487dd057e047c31a888b038e007405b411f962a1e143c38409023d02d645e80b4857f2c545848b0f057e222c08342c5961205143c2877a857f2c5458782bf0f0e10244c042bf910a0a22121c9ed0485055e585830102ad09a64ce868a82b7056c58c420d90ba249412b40ed9616270c07640c590aa0312061c0c3117a1642100c30108c505ce4dc87ca81c7399465781e901c618dc0b985e308ae26c401741df858e163a0b7c50102de0832084cd9d03be080413440f7821203da13cc419161d04a654a89db0251082623188b68277097c09d40459b3a2c4c65780631612039c104804480a309e446b805084d709cc13542a385462c62111ccaf0332088c1c1422184422c22151c2a30542194212dc11f08c614d2110c599117a1bf411040178dce1a8443182b70f4220a40bb8ec1022e0e0c12d8017020a127c13e426587060afa068c26501460342030c14902ee045c0308248857f3b0441482b6833339940cc42b79e660a7a158c7c7148a1582132cea1163220a413280d19cca0342153ca6114ba2244204429f829205dc08b825b00c3041413e806106ca3d14368429b8d060a6a14ec4e31756081214dc67f05f50a561fa829684d704847ad426983be135c135413f827e135c13442939eb60a2a148cd850d950a3615c8b0908d2153c1e283b080c707a403180be82731e3c4e9813882173d8408540619ec20182145cf6109e10a067af810a84fb3d7c03041219e72180a08bcf67022d0146028812084f301442f4402f805e1ae2136c4010d7109ae26a874284d31354756413f88863ab208cc119027d099e37a8b0883d710240f540258786009210ec70b0439097640c826683a7074c22941d783ae2c7a08cc1190ec509661348172849b115c24081728497193438c423796322b243b640c784de0d2c2b940c38186031a110c6bd0ac9087e41887fc84030804275410f9cca13ac2af810e84231fa410841c985720edc0e4421d85da15aa109c7e910b5083610689708233046405f42118eb616644c241158b760452107c959120d082647b86e50a1107c635f81f08177167c3f48a770175080600f801911d505be6638b0b11fa05ba0fec7b50af6007c00c838101cd07c658c823903e107e61b88822827f04fc29f41f58dae04420f8c1db0acd07b64ed826a83d7061c231808283b309bc1ec80f683af15341fd851683a7129415d827f06520bd20e7c06b0a75072e204853883930f4c1d541a39a96068c58741c1803e14da0dfc01903c506067328457127a06043da890700421d420d6cb0f06fa1a1420441a58d76134a0d1cd370a7e1f5a0ccc1a31d5505ee5878a9d0ba505be25a8500828318bc40086070d4a1a8a094ca7114c1043e732819904c1041e2dd80b681e70b0c10440d190521e5c1bb83cf0b8902fe0f4858281671b2410840878e02050203fcb1f123627ac25940698dc229c40874063834a038a030cf6706f5) (q (ReplayFast.packedGroup 6 0x840078e65161e0b642ac818103ee1a84373801710c6027c132407f93b603d202cc30100b1016e40083ef13861e1c1e0403b962a232401d835080432c54010877f162501663c384e8809f0a04020c293013100d61408ec1041e0922010cb1b162a000c58780210f0e25e2010cb1502022c2c0068021163224442898ea1162a000c587800f095a012c54e83c3172209c416180cf050a0bbc16f80411dc60eac4ba83db009e03f442a87ed117e00d458a8003001e012c161800d06a60fec5c883550b0a24740108b190a5e095422682a501c20334089811b1126086a01acf45162a000c587878500ba00d43bd80570e7100d67998eb71ca22c5403a8dc70006331c3c78d4b0166115c399872d04f6399449e8b0b001e050c1e18b0f196215640fe86a1006a218c76087a110521804368810b0492041414983e7093e08ec07d404f801a2e4416180cf07860b7c00784ad00960bbc138828500422c644888b1500062c3c54e8a710dc22b2442a89db117e037a020c00f04e20a140108b19162a000c58781730fda1ce2010c00f0096244a007cb150006003c5878b1b0f0e25e2007cb15001e1e2458f400f80fe394458a80751b8e000c6a58d37038a2c3c29f89990d92331c3dc826d08ae1ccc00680411dc62e441a48b1b1d6e3a84289872d00b2013c799827b01f22c543f3800d00822c6c58580cf17220b7c1fd807f0a260d247508e51162a01d46e380031a9634dc0e28b0f0a7e26643648cc70f7209b422b87331d6e1cb4771804f1e6609ec02c83570e26361402d80e11b3a003c1f680a112e232c442a8b150f0a1f6c6d88db300421f3444987870b52118c065815b06b5003e0208ee300fe003458d85131d6e0d247508dc7162a000c6a58d37038a2c3c29f89990d92331c3dc826d08ae394401c857b0d42218c03a87330e5a013c799827b00b23994068814902ee021c03f800d00822c6c28983491d42394458a80751b8e000c6a58d37038a2c3c29f89990d92331c3dc826d08ae1ccc75b872d1dc6013c799827b007215ec350886301a205240bb80591cca0d94007852f008201646e38b150006352c69b8b0f0a7e331c58587131dc600341a48eb700fe2c6c289804f1e663a847288075038a266436487b904da115c399872d04f6367401c80a1196221543c280cf17221fe41ea83db05be0fec1ab8a9d1cf2208444987870a221b1c231851f0caa041c1868941048e027449783d1120219ec05589630255003e1408165001e092207cc0f91636144c75b877f161e14fc6a58d37038a26643dc86c904da115c6ce8039056615ec3508863056e20a47608d8500f903e63bf8b1281c32c6c42a8b0f153a05ec570820481433a840e289990d921ee413684571ca215ec35088631cca13ac068814902ee021c1b282811b0a0924087800e810f3d14368810b04920414149828b1eae3d640af8a4b090a03e4139400f820a1714007404f80fe00341a48b1500062c3c1ab87db112e29c437080790d1a013c4ed87850f0e11f2027cb1b0542013c0a28ac907862c540018b0f153a1294161821d0c7617e40c588fb0dd624ba02cc7891629010604380a1162a000c587800d0d8a2c4c4438b0b073e0e3c58d83ad0f0a05cc2c3806b02461e1c20480e1050a0164096839b071e0d4c5c883c3094a0fec020861f054a1b1c1568471092e0cfc27d851f127604cc249810c81432c540018b0f0121021e3c48b1480ff2c5403f8789163d01fe58c83490019018658a8789163d014e050809b161604b43748123036e073a01ace51162a000c5878dc7038100be13a8eb71d81003658a800d0efe2c4a006cb15000600d41e1800d057225445878b0b100201fc1a8863d0c7e10241008980805b2c540018b0f10020d4431e863f081208044c0400d962a000c587807f001a0c0458a880106a2075431e8242801b003458a800300fe2c3c01682c70c821cec4f6802f0e4a25bc472402f962a000c587802d0c8227b4006802f11ca015c658402d962a000c587807f006a2c2c06783c3075e2c6c1378855152a2c543c2878704b50036016800d0a262c6a006c053058e2c540018b0f00fe2a542c7885d038600b401a8155163e00340c8864113da1dec658802f02c606f47508d4b0ab23ccc66381390f1e399477180751ca2371c29f805d04da039c6ce8457003e0e4c37380870af61de4028886304c601844148eb71d8100be58a80031a961564163807f161e070c7998035005a055466381390f1e2c2c3898e651dc601d47288dc71a6e14fc02e802f01ce367422b801f07261b9c15e810900a209ec09f8513163504fe75b8d4b027234dc01784571ca20e4c73286e702122c3c29f8f330d42218c0308d85027d014e01a8b0b019e01fc1e183af04de2c6c42a8b150f0a1e1c231805282ab1e2458a40f7953a16f419b407f962a03dc58a8003161e00d403f854d047e074458540f78f122c7a03fc2c307862c5406b83a90a9a0eca01ac035005a01de58a8003161e2c6c0aa89091192221c4dc835113121fd44c7898b110e2c6c37f807705b500ee3fa888711922c6c48489b90b0e26240b8898f13161d2403b846c806b2c6c58a8003161e10e4585807f007603da015c02b006903de1d6806b162a000c5878439161600b406781a7059201fc1fd87890376153430f88870b0e26e442a8b0f02aa) (ReplayFast.packedGroup 6 0x19c6e38caf017e352c58487dd0efe02cc22b84d1198e00e475085fb11b239442bd86a110c63ccc0f485a70bbe1cb413d87851616016454a83d9162600b448b88930d8e071c40187f5036e1e1c6ce84a5057601245848f571eb20f8c523836104d20302024c0690a7e34dc6a58caf02763614024406982a63b044148149009e1b447a2852f082e162c14a83530a3e015c23184090512252c11387ed14ea0a1411c80e510de150c24382f5012a029c0d44053963200742a68b0910de15ac496804b850a24744bd402f80e62c2400e82bb008e01c42a680750f0a01dc3ee804b163217ec0178ac9095a01bc03c8b1b12c601642b5821d050a06ac4bd404b963601d458c802f12c62c2400e804700e215343c285fb0fba084c0298059043e0a22017c0731612007415d804700e2153403a878500ee1dfc5898b1900d207445858079005e011c038807300ea2c640348b09003a0aec2a6878500ee1f740e88b0b07b2071c40187f51126276c54a85fb1636260c02580c1078a269c1a5892d057e036c06c8353124205f40f2402f805e1c6203cc01d0a9a1044209805a80d3276c5648b090fba01e43a9806880ef11dc317835716160f640cc407580e60074023807106920a1a039c01d161e01cc00e80470d9a2c4c2a683fb0f12095a039cb1900cd01c658480711632085458d4071803a245c449814c80df2c64056809b01462c6c5848b0b0d4a08ac294828e80b7007415d887f0e822474021405396162c6400e8b0900ce18bc58784a500a5016600e82bb16362c241ab828f0b26099a029cb1516122c642fd87e9008e2c6c2ba87a9015a026c0518b19003a0aec400822b06ae0a32025cb191592011c00e82bb16362c240c582a10f1a20d41ab86168093068c0b7404791e22c7a015c59d0e05005e58a80170efe2c4a00bcb1b162a000c587800d002e00ac43e8a95102e02f2015cb1b00962c540018b0f002e00341ce804700a601641a8802b112a0122029cb1500062c3c006801710fa0db454e89b900a605cc33988170ffe226c20e4059962a000c5878017001a191432381ca80a7005c58a88c880972c6458a8003161e003400b804704ae1e2458a404793e214e2020c121009d00f65688498805f247420b402d84a217da015cb150fb621f453b8705103227b40ee88e48043151c26783de802f2c6c58a800d002e245c054401796321e1405e400f85021b44020400d962a003c00686f91625003e3c48b1e801b2c6c00b804b162a000c007800d0be20f0c15c8b0b0c760cc43c28b150f0e0824587400d802e00ac58a8003161e10e40068017001e1e24010402b805605b4007402b80ee2c62010cb0b05a60d4c30f83fb057612dc585804b17220d541a98143123a161436381fb099e04cc02340179636003c00b8021162a000c587801702521e1454a87871286154c25c8721001e0ae403b815c804317c40168b0a802f0034010835707f6003c15d8b150fb6000c587891700ba1e1454a83c317220d240378021162a000c587805d001a129400782bb07860d5c1fd878508720244585802b11260a9400b88c709f600bc58a8003161e10e4585800d073e0e3c1ab8a95001e064c029812d0dd2048c0db806b06a2261c078402f83a611c40b0816b050a10ec12e807106a206dc11280ab0bc1005e02c8f450042144c7288b1500ea371c0018d4b1a6e0714587853f1332017405984570e66003475b83491d421cb40488f330872331c01c857b0d42098c0078521002e0e0c01787a10c023b041fd891717222c2c01588930d8e0a94389839f071e129415d81b3078603fc09a83571b3a1e1428882970a3e36140398b1500062c3c21c8b0b001e029c3748137007a0944196835100b60ab2039c1d3083e05840b582810f3a09240388105086e0a4c14286d1046a065c0b3406f8be22c2c400829d03a2075416e889301ae20ec42989ed05421b1c1eb81c90daa15c417d829b118e015405586fb070a144414b8083105612ec28f8a550ad601cc23787ad0aa1016e142825c80b3008458a8003161e003421c800f07f6245c5c88b0b0056224c36382a506ae1e1429781790a22147c3c38553162a000c5878439161601743ce8533001a0e7c1c7800f026a0f0c15d84a50366016422d81d3035222c4037832106c608b40914059961e10e45858b150f0a064c053803d06a2078c40c80c90fb1008600683491631005e58a825f01a60c22007cb150006003c5878b0b163616f454e81d10c7e1e1419b400f962a003c3c48b1e801f2c543f3800f162a000c5878021002d00ee02c8b0e802f2c543c280170c6a18cc1f5401780ae1e1c1f5400f8e26008458a8003001a39446a58cb1001e152c2ac8b0f162a1fec2a58cc7153a053c6e38b9106ae0d2458d8eb716323a843c4885515c2144c01d850f1dc601fc7998d4b059602fc7328b0f0522361422b824d02321cb4373857b04f61a84431829f10523b040df8382801f32c4010800d162a000c5878b9106922c6c75b8b191d421e24289800f163605140108b1513b61e14538892f011611f2007c03b1dc6003c7998e51162a01d46e38003017e352c05984570e66144c396827b0f1236740108b0f153a361433581810d42218c15b88291d8201f402d8558801f3d1402c8f331ca22c5403a8dc7000602fc6a580b308ae1ccc396827b1b3a)))) (q (q (ReplayFast.packedGroup 6 0x215402b8785051e006400f891d06a60d544bd82550a860614142801109c6238c15080c6803f00742a6800f080e1f0420b8b1280332c6c0178b190a2632bc0098d4b001607a405f8b0f16121f74016800f0f8208a40138dc708ae09647508157162636742fd88d91ca200640ba87891d6e1a84771886304ee36141b2853f0076331c69b801f034600e4799816f02a6082c06885c5029209cc0204035961e1bb400e83fb16362a9458485fb0a9a1f7442a87f3126a27b4406892f022a2342011c0c51635003e00e8027161200bc00987c116262c6c0ab8b0f163217ec016854d0586015c3c2828f07f6003c01189630f0e014c0c387f300961fb2011ceb7163600bc58c8513005a3b8c0098b0f0f822c4c01381571612015c3c2828f001e008c7998f45195e352c00581e9017e08a46e3845704b23a846ce85fb0fba2364728801902ea1a8443182770f4205dc3c480090092013c36888291d8214fc01d8cc7154a00d437687570d4e1b6c1588037004e3994563808907060164373403780262c3c5848057163600bc58c8aa50bf61f7442a8081126900d675b8b1b005e2c64289802d1dc6004c58787c11626009c0ab8b0900ae1e14147800f00463ccc7a28caf1a96002c0f480bf0452371c22b82591d4236742fd87dd11b2394400c81750d42218c13b87a102ee1e240048049009e1b444148ec10a7e00ec6638e65091a0e0c02c86e6804700741fd8aa516122c642fd802d05862c6c5648a7113b6014c108880e801f3adc3e08b13163600bc58c8513195e004c6a5800b03d202fc11480271b8e115c12c8ea102ae367458485fb0fba2364728801902ea2c3c29f803b198e1e247a2802d1dc6399469b80390dce088c0a3886304ee007c79987a102ee02847608cdd19b6209441486bb1176003a00fcb1b005e2c640098b0f1612015c0a2892e8033399422b893d161e2a9458d8caf16121ed40c0801913620b44663814100a9004e00f801d0026101c2a68031082d007e3798b12802700bc58c801d005a0b0c2a68013003e1e1458d80271612015c07b8b0b15260fec04988550086238c137878700b6061a009cb090fba00d401680230ba20074161802f16320fec2a68b09033625ec0138a9301262c6c42a861d0086192400940358d362c4a011cb090126008c585401f804e007401682c30a9a2a4c1fd8b09012600bc58c8b1b10aa01740178b19161217ec3ee88d91ca234dc6578d4d00c6002c58d802d006e1e240138f3301263d142898ea11dc639940238dc700460d3c66380e30de601146ce80b3003e1b9c22b80a3032602b40d884ef02ea09ec75b80a1023a23f447b8863083e1d443d085fd070600d200fc0271cca32bc6a68063016634dc1ee802f16322c242fd87dd11b239440058253003e36740238b1b0f122a4c7a285131d4200b477188551b8e008c22b8cc7008a24f437381b100a209ec02188e31382012403085fd0dca088c0a388630f42013c36888291d6e3b02030cb1b16321e247a285131d4200b4771848d0706051c43187a102ee013c36888291d6e3b0202ecb130f0609ac3c0846311c602dc137885700b700043f683a70371010e4428042808f008c5854037808e007401b819b163600bc58c8027028a2a4c5848093005a153442a80231616174402188e304de004c22c80b90c3a001a023c77f1625010e445892e8047009c5498b1b004618b201bc02f16322c6c0a28b09042624ba017c01d069215343798b130f121b7a011c0271636008c442892e805b2c6c0168b191612085458a402d803a01842a686c516262c5458487cf00c2007406986de804f2c54023801d05762c6c58480710a9a01cc03a8b190bf60fec2688b0b07b200b406b84770c6618d41a5866f06a60d540138a95123a016c1258711081225ec021819116260a1430f81e50ef608f43d8817d12fa04f2013c04700e22c2400e854d057600b423b8353005e0fec03980751632134458583d901ae19bc1a583ab094a17ec3ee8b1b00ba2c4c01b80a30136064c28a85630546149c14282e112f601343a08065004e048c0d282f0806f00bc038804700e6007403a8b1b163215340338b0909a22c2c1ec82bb005a035c1d5866f06961f742fd8069152a1e143bd811f0d3201bc58d802d161201cc023807100ea2c6400e854d00ce1f742688b0b07b20aec06b805d16261e143bd88530c6618d42048a950cde12940ca82071266080c27185a1036e295403581310afe00dc0918189050a2462037c18b06c208842cc80c314d629d42bc880303e101a600e83fb16122c642fd87dd1636029417486dd0cc216dc1b088ad047900b60168b09008e00741fd80710a9a01cc03a8b1909a22c2c15d8b1b00ae0a2400087ed00b60a140ce897a80b336745898caf1612039c27e84b503de08cc4838d850cd5012658483e30b32030403d89a7133a13d2016c075003a01c458c802f00ce371c65780bf1a9601cc58487dd0efe02cc22b81e90b4e36742688cc7122e3adc79985fb1636144c7508ee31a6e00e446c853f0bbe3944396857b04f61a84431802d0146026c05684ef0fe213ac09d8ec1105205240bb80491e8a0d940278d85120a0482024ce51198e3adc58d8513195e1b440858249020a0a2c0af82730b8a3614130402d80e23b8c0238073003a00bc1fd8eb7163601d458c85130a9a) (q (ReplayFast.packedGroup 6 0x6c5878aa510aa1534005802f002e2c6400c8005162a17c45858027121615c402a402d800e2c42013cb0f154a2c2c4008301111a03b200dc003162100660118b10802f00240058019002e2c4200cc01900ba001c58840198a9a002c58a8b0b1622000c0038b0f0cca16f406b8b1b036a0104589400980122c3c0018b1080132c4458a807900122c2c58d8787001a056400c8801152a006c44689370d6d00763c28010803700245858b1500320c02004cb15008e002200acb1b093622dc00a88110569002600e80091622001c2f8401980062c42004c045001a2c42003c007001215340758b14801300340018b0f0639001e58d8b15001a01ec58c801b00062c3c4398a9d1b8e0fa442a8009198e1e3c01f80a3015e1acc37687850d4e00b40198673048226d4088828f000e039c03e860d00ed001e58a8019001a0b34799803500463b8c03d8ea11d6e2c6458d8513007a371c0018b0f07d2331c3c7803f0d66352c09c8a9d0dda00cc136845704b21cb413d8b0b000e065404080cf10e61a9c00d8009005a19cc13786c300d6048c14c812d025e1e1442a82410222063c36c80a307c601440d886a110c6054c013827d0f423d141e184b704fe116c1d583f90e9500fe03d800d16322c6c0018b0f10aa00fc1378b1502b22334497403f963600340018b0f00f62c6458a8159007e16ec497403f80062c6c0068b0f07d200d401180071616033c43986d9153a01ec361889f1132093c024806e807b000c6a58230806b03ac58a4019801a21cc0018b0f162a006458588011636270c325860701ba11e4427892e803301fc029807b1632006401e8003162a2c3c54e8369001a21cc58d86d9003601440308b1500322c6c01f804900f60fec0068a77007a1f6c02c852711261e1c3d780350e521b3c2cb840880c31a5c0c582c1138226d420a4053962a1dfc589403f800e008c11f403d800e008c11f807b00062c3c58a801900a22c6c0068a77153a001c01180cf0fb601243fc807103f100660018b1500322c3c58d800d10e601ec58c801b153a001c00486a7005a19cc01740338006003400380ba805b003447a88f300a60cec0ed82390079006603d8b1b0006003458783e900fe001c0118a9d10e621540408b150012020c01688f511e608fc58c800d162a006c0018b0f0092016456181db0fea0064035859106cd00661fd852700920d4c48e800700320a9430f870700c225f410b821903b2040a016c00d10e62c6c040807b1632000c58786d905422a7400386c30ce61bac0358019005a0a9402483fd032207fc02c811100c21814019402d90aa2c640018b0f001a001c01682d5092a188401f87f307ca018c088408380062c3c58a807b163200340ac887302d216ec4974081962a1dfc589407f82022c5203ecb1500062c3c3fd858080f71f04589804100062c3c1d2800c80f301ec00e8b1100062c3c58c807900fa023404781d51616033c58d802309822c440018b0f00f2220439d8a950dd6228a03ecb1500062c3c3c381ca80f72c440758b1480f300345884047808e008c588407796362584569840e808f03ac588401b9342006a013c047004d01d64c681f280e70c8c00640718ce20032037c767001901a61de800c80270234009406382a20032030c2970961006616b8018805700ac006402184a2008202ec65d0015016e13c800c80b3049400640578eca0032029c24500190146052800c809f0e34006404b8efe2c52013c027049101261ab880a801b00340034027804e0412023c027022d01164c98b1e8087009c0eb4041804e02a201fc0270d5900ee01386c68073009c28b4037804e144201ac0270b1500c60138588805f270c23082de801f2c6c303800e805b09bc4dc8374804f271458a4023802e001a00fc2d3054900660cf80d5007d004649b80108027025c28240118cc61a52007cb1b12ba26dc17d4003800e000c58a400b9622001e11b8b09001e007475b80190026101c0088b1916362c546e389c50c6a007c3bf802306ae0d4c1aa800b0b0a001c14287ed125d008e58a801900261dfc589852f003a101c406401f803a006400984070062007c0588b12803f006420b8012803300742a682e51629004e11b80131636006458a8b09001e18cc0d6801d005a0b0c6e38b0f07f6271406b8eb700222c642fd885504de1c3c337834b001624744bd82850fda15cc3bd894507c9004e0078b09162a18d43198b1b003206b400e82c31b8e0fec4e28eb700222c640098357001624744bd82850fda24ba009c0111632003c58d802700322c3c58a802d1612035c00e82c3002618cc0d68b1307f62a9431a87dd0bf62154496858d006a1fcc05a82a110de242c497400b80222c640078b1b004e2c3c1628f33005a3b8c2898ea1195e352c00580bf0166115c12c872d04f636745898b090c5e331c31a86331a6e07d401c853f0f0a02840f58cdd09de193c1034019962a0064137802715262c24007863301262c6c42a88e312ee118a00cc01d07f600b4009801116322c2400780d705862c6c38783ab123e0d4c1aa897b050a0b9c3f686770c25004e584800f161618bc58a401180222c7c3c48b148023003c06b802d003a1534079400f962a003c3c48b1e801f009c58487dd005e2c642fd8013161e007402180231636055c2a682c3001e101c3e08b13154a) (ReplayFast.packedGroup 4 0xa40158527176a2b1c561802d001e02b4293801f00822c640018b1b04de0f640098b0a801f01d40378285004602b40078b0e8047008c245806c805b2c6458d82a103161984426883300ea227426f857d04de021200ec02100062c3c3718b11001a2c543ed831100a22c6c00f804116320fec167854d00160dd40d087f304de2c2c031802d12160072016cb15003e010458c854d07f600343ed831100a2239c36a402b96322c6c150800d00b201a40c58bd11342266c03a889d109a09bc2be875515be1052013c01f00822c641fd8b1b0036153458a8435159200e4024891d00ae0144015804f00e6018c314402396160f64077400f9002003a001c003162100860118b1080370fec00d400f9636005c00789c70791006e00d80071621006e00d8b1b004e2c6458a80671622003458a8785162a1e1c0ac8b0f0021006e167802716322c6c00f80050a9a2c540058b0b00be00b406783d90042011c1dc81a103060f1c03381fb00762c3c594813300362c42016cb0b07b2002c06782cf003e07fc5888023034203a40c1401b826e006c0c4806512760a92013c041003f2c4c0258b10800b2c6c002401b8246139c09340198016007c0d0401381462c3c58a88010026012400b401387f6153458a80430556004c14786d2802f16c40f04005805a))) (q (q (ReplayFast.packedGroup 3 0x2ed424582a280230004588800d00062c3c53b805a801f007c020800b004206845858003161e2c5458d8b19162200343c3878502b20042000c0210006002c00d891d03422c54007800116222c2c587830103a9003e00f801b123a1534010800b033a0092002c02100062c3c00d801f0a9a2c540268b11001a0fec0208b19000a247400c819f152a2c2c3c3800f0042007c00d8005123a010c1fd843100160b3c2a68375063615a2007c61f0062080400a40058036013400e82a5031a000c587801b0dc62c440068b150fb622e43ac875d062201440138b1b003e010458c83fb009a0b3c002854d001601241a982a50cb6) (ReplayFast.packedGroup 2 0xd9c3d688b8800b00140078349163200040108003161e2c545888051002200341fd8049059e002c1e2899b1342060c5858013161e20043ed8051001a2c6458d80ad00b2005c56189c706ce1ebc45c40138296231c4498036800b00440008003161e2c54588805107f62c6c007834916320124002801b00d2)) (q (ReplayFast.packedGroup 1 0x4007804906922c6400285271622003402887db00b200440008003161e2c440068a7700b5004615080690e160f144cd89a103062c2c1178ad115be) (ReplayFast.packedGroup 0 0x58a8b1101d600240008007162100061678b1b162a002c0108003161e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088000008000000824000000000000000020084020000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088000008000000824000000000000000020084020000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088000008000000824000000000000000020084020000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 77, 86, 91, 101, 170, 173, 179, 207, 231, 235, 250] 0x400088000008000000824000000000000000020084020000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j5.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j8.mp hpred)

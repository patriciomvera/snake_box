import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d88a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1be35c698c7)) (.fork (leaf 0x10ea1b) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x5d03a)) (.fork (leaf 0x1762dc59833) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16a2b452825) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10e195) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b633c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1c22844f891) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f636c6589b)) (.fork (leaf 0x10d18f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0x1021e42c839) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1da2f45682d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1be36c6b8d3)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(conC h 6 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe21b435865) (leaf 0xc658523e))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1f23a472869)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23646b899)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12222408809)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1e234467891)) (.fork (leaf 0xf21dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1722a452889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x117197) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1cc31833) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f63cc59873)) (.fork (leaf 0x15629c51883) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ba3546685d)) (.fork (leaf 0x1a625449883) (leaf 0x107607262))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b899) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021f43685d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc78881)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xb5d64234)) (leaf 0x2023045f8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(bitC h 10 1 5 (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e324638c3)) (.fork (leaf 0xf61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21d439855) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3545a875)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x16e27c4b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1762cc5583b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1da3346588d)) (.fork (leaf 0x1021c436831) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ee3d479873)) (.fork (leaf 0x14227448821) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16224446889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xee19c1b827)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c698c3)) (.fork (leaf 0x1f61ec3986b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1822c4568a9) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xb1d5c2b6)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1a232462889)) (.fork (leaf 0x10a16d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1da3946686d)) (.fork (leaf 0x14227c4e891) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x15a2744680d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xde13c1780f)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1dc33837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1622b4558a5) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1722844c889) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1be35c678c7)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1e61dc39833) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xf61cc35863)) (.fork (leaf 0x1722d44c839) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x20220438841) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd216424809) (leaf 0x7)) (.fork (leaf 0x1762d459893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce31c53867)) (.fork (leaf 0x17a2844e81d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xb9d6c236)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ca354648c5)) (.fork (leaf 0xde1b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x103133) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4b88f) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1ee37c6b897)) (.fork (leaf 0x15226444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x7506a)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x10813d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ae2644b893) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec5583b) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1b633c658c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0x122814))) (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c22844e899) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x14224447889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xda19416825)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b62744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ea3cc728e3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 25] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19231c62889)) (.fork (leaf 0x1da1b435865) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2e45b897) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc39837) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61dc39833) (leaf 0x124818))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1c62cc51883) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x13a2644a893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10115f) (leaf 0x20238440861)) (.fork (leaf 0x1822e45a839) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1aa3144a855)) (.fork (leaf 0x1021fc3785f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023e460881)) (.fork (leaf 0x16e2d459893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x17a2844e895) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xb7d68236)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1ce33c648c7)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a4728c9)) (.fork (leaf 0x13e25c4781f) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ea1d439855) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1622a453889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1f62ec5583b) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1d439863) (leaf 0x123816))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1121a1) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a22c448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822e45b8a9) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62895)) (.fork (leaf 0x102a03) (leaf 0xeadce252))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822c456831) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11a804)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d234464889)) (.fork (leaf 0xde1ac3384f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1822844f899) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6989b)) (.fork (leaf 0x19e27c4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2dc53837) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0x1021e43b859) (leaf 0x128820))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x112a23)) (.fork (leaf 0x1da2b4558a5) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba36c668cb)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1e61ec39833) (leaf 0x12589a))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16a2744a815) (leaf 0x133836))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2ec5589b) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x18622c41803) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x5602c)) (.fork (leaf 0x1e62d459893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xbcd722e2)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 93 [94, 85, 77] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1aa334648c5)) (.fork (leaf 0xde1b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ae34c63897)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x72064)) (.fork (leaf 0x1e62dc59893) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x10213d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846e8d9)) (.fork (leaf 0x13e2644b893) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2ec5589b) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0xced96242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1181ef)) (.fork (leaf 0x1822844f821) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x11718f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1422741081d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1b62744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc6d8d3)) (leaf 0x17a2b44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [95, 85, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfa1b435865) (leaf 0xc758723e))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1d239454869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646b8c9)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x15222414809)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21dc33837) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422644b889) (leaf 0x13583a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1e61d439833) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1e638c59873)) (.fork (leaf 0x1662ac51883) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2bc3783f0600be1682b01e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45a8a9) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ea3646a855)) (.fork (leaf 0x1021fc3d877) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f478881)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ce38c53867)) (.fork (leaf 0x1422744d895) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xb6d66234)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 63, 15, 111] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 1 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1d239c64869)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13623c45883) (leaf 0x12e82c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ea2e45a895) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x1a233c66891)) (.fork (leaf 0xea1cc32855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1131a7) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a23346288d)) (.fork (leaf 0x1021c434831) (leaf 0xd259d338))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f63d479873)) (.fork (leaf 0x1c22844e821) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16228448889) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x109145) (leaf 0x10ea1b)) (.fork (leaf 0x1622b454831) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3582f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1c22844f89d) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be3746d89b)) (.fork (leaf 0x19a2b44680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba15422815) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2dc53897) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1622b45582d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ea39462865)) (.fork (leaf 0x1b22e44c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x2023e440879)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x12622c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x4e01c)) (.fork (leaf 0x1762d459833) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17a2744681d) (leaf 0x13a844))) (.fork (.fork (leaf 0xe21a432849) (leaf 0xbbd702de)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1aa33462845)) (.fork (leaf 0xf61b43584b) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1e23a473869)) (.fork (leaf 0x17e2844f88f) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1922a444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe619431843) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1b633c6584b)) (.fork (leaf 0x1021c437869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1a224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d81b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0x120810))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2b44888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x10613f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1762b4558a3) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1722644a889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1da394668c5)) (.fork (leaf 0x1822f45d8ad) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6384f)) (.fork (leaf 0xee1cc29833) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16a2744a893) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde1ac33863)) (.fork (leaf 0x1722d454839) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826))) (.fork (.fork (leaf 0xd212422809) (leaf 0x5)) (.fork (leaf 0x16e2d459833) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c63867)) (.fork (leaf 0x1ba2844e88d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xb8d6a236)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11f80e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1e23a472869)) (.fork (leaf 0x17e27c4781f) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a859)) (.fork (leaf 0x1962ac45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214427811) (leaf 0x14620c11803)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1d432855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d22a453889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e639c71863)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x11161b268))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0xf61d439833) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x15629451883) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c23746689d)) (.fork (leaf 0x12e25449883) (leaf 0x106605262))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b839) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1aa34c4a855)) (.fork (leaf 0x10c17b) (leaf 0x12a824))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023fc778bf)) (.fork (leaf 0x1622b448831) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1de39c71867)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xb4d62234)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1de1bc35867) (leaf 0x121892))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f636c698cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x130830))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0x1021e434859) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e4748d9)) (.fork (leaf 0x1da2b45582d) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1b235c6a8d3)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1e61cc31833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1be35c6785f)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1be3646b897)) (.fork (leaf 0x18624c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x10714b) (leaf 0x5a034)) (.fork (leaf 0x1762dc59893) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x125643484))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432829) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1ee35c698c7)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x6a054)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ca2d452825) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1fe37c6789f)) (.fork (leaf 0x111195) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce19431823) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40880d) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xce595242))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x114a27)) (.fork (leaf 0x14227c48821) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x11218f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b635c698c3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 70] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae31c61847)) (.fork (leaf 0xe21b43582d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1c23646b859)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1322240c809)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1a233c48851)) (.fork (leaf 0xf21dc39837) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d22a452889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1d2394718c5)) (.fork (leaf 0x13225c4a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1cc29833) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x1c629c51883) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3746689d)) (.fork (leaf 0x13625c49883) (leaf 0x132834))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1f22e45b839) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1b235462855)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x101147) (leaf 0x2023fc60881)) (.fork (leaf 0x10e1b1) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ce38c63867)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xb6565234)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ae324638c3)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23a473869)) (.fork (leaf 0x17e2844f81f) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x15623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x640a813024043084)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xfa1d439855) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1111a7) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ba344668c5)) (.fork (leaf 0x1021c434851) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1822844e821) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1a224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1622b41882d)) (.fork (leaf 0x1722dc5a899) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e636c69893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x102145) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b232462889)) (.fork (leaf 0x10c16d) (leaf 0xca58d240))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1da3945686d)) (.fork (leaf 0x1822844f89d) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1181d9)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1540e815)) (.fork (leaf 0x17e2dc59897) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22844c889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1de39c678c7)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1a233c4784f)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be36c6b85f)) (.fork (leaf 0x16a2744c895) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a839) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x87)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xba56d236)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(bitC h 53 0 5 (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ca354668c5)) (.fork (leaf 0xda1ac3184b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e2844f897) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x79072)) (.fork (leaf 0x1e62ec59893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x10a13d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e639c728e3)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1b633c6588b)) (.fork (leaf 0x108a0f) (leaf 0x122894))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744c821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x15a29416825)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1ee3cc738e3)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43582d) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646b859)) (.fork (leaf 0x19a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1c234466891)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ea39471865)) (.fork (leaf 0x1422644a889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba354668c5)) (.fork (leaf 0x1822f45d8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x1e61ec3b873) (leaf 0x124898))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16a2644a893) (leaf 0x10960b414))) (.fork (.fork (leaf 0x10615f) (leaf 0xda1ac32863)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc2f83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c460881)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c53867)) (.fork (leaf 0x1422744a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xb8569236)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0x15626c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0xf21d432855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1722a453889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da374668c5)) (.fork (leaf 0xf61d439853) (leaf 0x123896))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14e29451883) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ba36c6685d)) (.fork (leaf 0x340580a012223846010) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1722dc1c837)) (.fork (leaf 0x1822e45b899) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35469855)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e22c456891) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1de39c718a7)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xb4561234)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d236464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1c22844f899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f63746d89b)) (.fork (leaf 0x19e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1021e43a869) (leaf 0x1288a0))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x15a2ac4682d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1be36c678cb)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19e31c4784f)) (.fork (leaf 0xe618c29833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f62f45d8ab) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1b235c69897)) (.fork (leaf 0x14624c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x5702e)) (.fork (leaf 0x1762dc598a3) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x125643274))) (.fork (.fork (leaf 0xf21a432849) (leaf 0xbd5732e4)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 93 [94, 85, 125] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 3 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ca334648c5)) (.fork (leaf 0xf61bc3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x1d239c728a9)) (.fork (leaf 0x14227c4d897) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be35c63897)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x73066)) (.fork (leaf 0x1e62dc59833) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x10613d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023846c8d1)) (.fork (leaf 0x16e2644b893) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd619431843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x2023c4778e9)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14227c1081f)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1b635c69893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fe3ec798db)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1762744d88b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1d239c728e3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [91, 121, 25] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae33c63847)) (.fork (leaf 0xda1ac3282d) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215429845) (leaf 0x19222424809)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1dc39867) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0x1722644b889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf61dc39853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1c62ac51883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822e45a899) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021fc3d85f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e478881)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11b806)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1d239c54869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ea2d452895) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ea1d439865) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23dc798b7)) (.fork (leaf 0x15229c52889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639471863)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc3a873) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1a228448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x102159) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722dc5a839) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea354698c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1822c456891) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb355f2bc)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 0 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1da3345686d)) (.fork (leaf 0x14227c4e821) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x19e2444788b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0x1021e43b869) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11562326a))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1a233c668cb)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de33c6588f)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be36c6789f)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x2023f44087d)) (.fork (leaf 0x17e2f45d83b) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x14622c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4f01e)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xbc5712e0)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ca33462845)) (.fork (leaf 0xde1ac3184b) (leaf 0x11e88c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4781f) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2e45a895) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21d439865) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3945a875)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134838))) (.fork (.fork (leaf 0xe619431823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436869) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1c22844e891) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x14224446889) (leaf 0x103e00260))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xde19c17827)) (.fork (leaf 0x1822e45b8b5) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e635c69853)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1de3a473867)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d232463889)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x120890))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c4e899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722dc53897) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0x1ee1dc39837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b22644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1ea3946a8c5)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446788f)) (.fork (leaf 0x1e61dc39853) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xee1cc33863)) (.fork (leaf 0x1f22e45a899) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x2022043c841) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd214424809) (leaf 0x85)) (.fork (leaf 0x1762d4598a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee39c53867)) (.fork (leaf 0x1422744681d) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xb956b236)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11f88e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x1ea1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a452889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ce38c51863)) (.fork (leaf 0x114197) (leaf 0x11161b434))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f63cc69873)) (.fork (leaf 0x1c629451883) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x16625449883) (leaf 0x106e06262))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xea1942a845)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43d83d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e22c456831) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xb5563234)) (leaf 0x2023045f8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19e334658c3)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1822844f891) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f636c6989b)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a26c0e81b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1021e434839) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1622b44682d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x1ba36c6a8d3)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c4784f)) (.fork (leaf 0x1e61cc29833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3345688d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235c63897)) (.fork (leaf 0x18628c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x5b036)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11d80a)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x82a183cb01099e08041314305833e07d44cf899b131e2c2c582849509050c0e296889510c90c06255848085ff12bc55b8afe85fb049c09481f685f70c8c19081d285f33e747d64285850a37ca179c2851be10bc61428dee85df0a146f642ed850a37aa117c22f1a0d0bae1178d0485d308bc68142e7845e3402172c22f19fd05fe0bf8cf885c705fc67b42e182fe33d216fc17f19e50b6e0bf8cf0847308e466d42d584723362169c23919ad0b4611c8cd4859f08e466942c38016332a160c25918e50afe12c8c70857b096463742bb84b231b215cc24118a109361268c40856f093461f424f849e30ca13dc24f186108ee611827b0476305215ac27b18210ace579859c85632bbc2be42a395e614fa0c0caf10301058e576816282c32bb40b040a395e2028a050caf10141027e578809e81272bb4049404795da011a147cb07154a20944f9428b8c7e190458b4289900e281441e4287823a2bda142cde7000237a2141ccdd0d02337a140c74f0ea21d4c3aa820b115622b458b425b83a22bea128caf102fa0602125caf90d962dec36442439892312c11fc57915f908e6667821319a105fe6768cef02fb2bec0be817f15fe1a34583423399ba2d2c66f422f99f6085c67e40d58b9a03545804107997632e46468b4481f3328c07c8ca48017002c65a8ca3194a08a4005825304b232d40838c6318e632140058259048232d40838cb7193632746468c8118e20a04630422998ee2d0c63c4107994a328c62c8b3918b5002e141810704b231d41298c6704a2315c1268c47046608bc11c823f048608a40058fab1f522f5a005c00b17c908a61148bf28487090c5fe423f847e302a11cc239183508be1178c2a8467092c61c410784b2094c120824d049e32246458c7718f231cc6318c6518b2316c6298c411866041c11d8233182630546078c0301da3002083cc23183a307c083825a850709641298241193e3284646827f190a31cc632828198a2312459a8c4a84ff323463b8b3f18f109ee13d8bff041e300213dc2331805096e30a8af684b331a410a8c6a84a709041288c548483094c12c8241047608cc6128c27183e304c60a8c0f180603ac6004259849e30d2129c24d18850946128824f049630da128c24d1889093e6168003185d093661d82111879092e1178241185108be11c822f183108e611f8239181108fe121823f17f5090e121824b1f523e9c5ea424b80162f8a121c22917e10906117823b182d08be11c822f180d08e611f823917f108fe11f82411f4e3e945e9424180162f8211fc22917dd08ee1178233180908be11c822f17ed08e611c823b1f4a3e8c5e8423b80162f7a11cc22917d908ce1178bf5046608e47d08f9f179908e60058bda846708a45f4422f845e08cc7d18fa1179d08ce0058bdc845f2fac114caf117cd002e5768bd8801300245bc800a844b00245bb800a844700245ba800a844300245b9800a843300245b4800a800f00245ae800a800b00145938006842f00145928006842b001459180068007001459080068003000458f80028427000458e80028423000458d8002841f000458c800284172bcc5778b1283ef2bc45768b1083eb2bbc5798b0e83a72bb45788b0c839f002c5758008839b002c57480088397002c571800883932b7400541c7949a002a0e2ca4b0015070e524800a837f261400541bb9076001a0dcc839000d06de41b8006836b20d400341af9066001a0d5c831000d069e4178006834720ac00341a19052001a0cfc7f7000506763f9800283371fb400141998fd6000a0cbc7e5001506563f1800a83271f8400541918d52001a0c7c6a7000d0636352800683171a8c00341798d42001a0b7c69f000d05ae34d800682d31a6400341658d2e001a0adc66700050566332800282ab198c00141538cc2000a0a7c65f0005053632e80028297196c00141498b6a001a0a3c5b3000d05162d88006828716bc00341418b5a001a09fc5ab000d04f62d480068277169400341398b46001a099c565000504be2b08002824b157c00141158aae001a086c555000d04162a980068207153c00341018a9a001a07fc54b000d03f62a4800681f7151c00340f78a32000a079c517000503c628a800281df144c00140ed8a22000a075c50f000503a6003850d00090386003850b0009037600385090009036600385070009035e00385050009033e00385030009030600184f9000102fe00184f7000102f600184f5000102ee00484f3001502e62758008816f13a400440b589ce0022059c4e1001102c62288008815f0dcc00440ad85e20012055c2eb00090246174800481170b040004087857e0002042c2bd0001020e0cd80048103065c002407f8326001203ec191000901ee0c6800480f3062c0024077829e000203ac14b000101ce05f800480e302e4002406f816e0012036c0b3000901ae056800480d3021400040678106000202cc0810001013e03f8000809701ec000404980e60012021c071000901060378004806b01ac0024033806a0002018c033000100be0188000805b00bc000402b805a0002014c02b0001009e0028029000d00960028027000d008e0028025000d00860028023000d007e0028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25643db83eb027e2104431830902de028c3c3837881472be458583730f6e05bc35682b1021e210443189770b320efc0518111074621bc0c381110b322bec11381d708760f920c3c96d15f21edc57f8b0b06e62bec0c3817d0562075c151843b060a2c1a0c3caf90f6e2bfc5858373055a10ec1c8841281472bec0ed8317169e110c18e81f5025d007610e8375003a044414e897b014618bc2df86268147256457c837312f60e8c1ee80a305622be41b989590146043c0b78aff15f20dcc1df85bf108217f419b874b024a05640fa831d08760e4420940a992b20efc57c8af7023a027414c82a9166e2c0457f87b70b9621042fe8863027e223c105816f05621ab419b874b024a07d40cc40a386122104431401d805600a4021821d15fe00e401d8af9118a2c2c1ba8b010b32000c01e804100322bec1338959003e005c007800d03b60c5c131817d169e081457e82510ae6061c00e80a90b7e210405185fd066e184c3a5436b96ce12221b2c74b15fd0d8e1c28482866f218c4478371066d0c76583881f0336067a182cab3104a2432156cb07156620944fa890d021e0a8a133caf9013e099c57b829906722c02155c10f0562067a10ecb0115f60a4c0ed821d04c502861f586350c662c1c1db80a083170efc1e0831d060a043c10541139602172c56687a28177172c5668841128d02e61f383ed033d02d61dc8f80814f0ee47bf40a187560f5a00dc3d31605006600c80b9008600a400b818b1616044c2cc800d0142029c00d82ad06d62c2457d80b51302044c2678b0106c60d941e8844101761f540eb822705550eb626883ac8763280c5008b16853b1f5414e8b0083172c2400c80b900762be40218029041e0ec40c543f7892a122a0cfc9f9160d053e0cf814e87db06d40dc885e87d71edc2de85fc87cf06840d1885e86ab2bfc10283e715f90b36166835487cf1d443a543e5960e0efc57c87b70faa0ac4087816f07461ab41e083db13f20f7643b886f10c50f6e0cd81f50ada2bf21ebcb070f6e16f41db85fd027e18cc31a820b162e20645498a0f13f90ede5648a9f0fa62b7a1d5c3b7160e2c5c1d58a1113f50ede583830513e6284454f8b1686ab203c582416f95f21b1c0b786c4821f043c57c4305860a2c1a18ecb07103206d4182c9f5179627e205cc0b916110a8e0a18354831b06340bc86c2817300b401d8af90032044c00680170b320284053801b06d62314585837312b2260457d803d05460c7414e83a3060a0064089859913020a8c00680170142029c00d836b01720d8a1aac35504150c764c081130b322c042de87d50c420c1405c8362860b21e4439886285630edc57c42a38052010c00c8113001a005c2cc80a1014e006c1b58981062e0f4405b8362831f2bfc1bd87030639062e1e18b010f6e16f43ea83a90d5a0dea087c18f03161b0a04fc95906ea0da200cc3db07ae2bdc087809d003200ec01c8043007a00b4014802b00062bec0ed8317169e027c10e8b0915f6076c18b8b4f160e05f4585820f07a2110c4be8825065a0a8c2a085010b020ac426784d11602256442085cb128d0ac65838b0b15f2083c007837312b206041df87b71082172c43185fd111e04bc0cc88d9119204fc10581f516060c1415886ad0cda0f721aac355036e217a1eec6ef0cd50f6e57b83d71616043c04e804300522bec0ed8317169e027c584803b15f200f401c802b07020ce40c0409f803e005c007800d013e0944054844b030d0f5e5848af7021e010c014820f07850f4e19f8b5f06810d560a1835487a32bec2208316879f3c941f18f2687933dac24f8f6c87872bec0ed8317088605f421d828f11990f06435887510c50efe4308bb710bd0ee67bd82231ef90e8e1d18af6876f05940b486c2876313541d6c95910820de21d5ca9313a20dbc58b8a2b0da6293a1bdc8cd06f50ea63d08ba90f4d006600c8af7007208fc01d8af9007a25641b487bd15f90e9e4498a2b10c50e960b5820a874718845c6862287431edc2de85fa8033006458443838b8a17ea0a5c14b0e950e06267833916010cbe412888a83032c040fc8262814b07d404ac6ad0127052c36240198302027401c823f002e003404f80a50126006404a41818052010c0c0817d166e076a133c95904ce1edc197437b919607d20edc1db15f50de62df837792ee251a1bac7bd15f90dce5178a37160a0e1420a4371828a05e4105436f9122224c58b42679602099c14387c506d317ec5c685f886cf1ef457e414f829e07d21aec1470612082c0d7885e86af0edc5af83b8865728dc1958b6d08290d560d7820a865b220c5db8880830300e411f803b15f2010c01e801f002e00a4015800f001a2bec19c8b0103022c0457d82a103b6087413184cf06a9060614c81db062e10ec0c08187003a02a41964355918a2c2a19cc7b7065d0cae5178a3706562c1219bcaf90d86218c0c68308861f099c580428f960e0c3c147426384c62c0204ec09d0b362bfa19ac38507160a3c5854333890a2c2a198c83f0ffe2182197c9590b9617ea196caff0b36027a195c37d08310ca61058309102e2222193cb0507660eec04083df03ed0c9657d817b063f10ec12d431d95fe2aa43a0431b82f60f32135c26b16b2099a18cca3d062f075457d43158eca0c22188c88517662222187c999133607d2184c895111e) (ReplayFast.packedGroup 6 0x8ec15c8c8284770af42068411049a093c203823a8823090c627440d87ca317a203c40715ee307429e8c1e880f30740328c1e880b37640038dda87ff384c0028e1487fb38844268e2287f33b7c4b98edc87ef0fdc5828f4314623d021fbcf4102223d0a049c0931eda0cac7b54093960a024c7b683371ed5024e0498b0a87db3e341128f8e85833e540048f96857f0ae464382c107ca094c63142b9857e0fb412182b887db0f9463043eb9c0a209c7034235846a2bfa1f4c17303be07621f3cafb03c6015c18b43e598b2027462d43df997232ec328864b041507567288e651cce395c72c8e4b16ca390a0e8c84712b2149c430407b95f6074403d81d487b714bc4ac83be87af08540fb43d392b214bc4228860834f2c2c53e86eb14dd068658281a7034226da1e4c33714a2122a1e1c7530ea20c221d4c89907510f062b9872487731c8457e43b78cfe1c821d5cf2507f23c9a1d4c89f04150dee79283e91e4d0dd658289bd175e26fa1b9c3670ece0dba1b4c8eb16050d9e3b5876f06110d766c78d910ee62bf219bc49706562c1219ac48716150cc63638af886572a3c57e418d95ee18940c6831d8c62082a032c06515f50ab61ef83e103ed0a9606580cd03a508161cf839d03a50666211842b1629063657b8625027618820c5c9b916090566326864f162d04965038a031402281410586470243192458b41179e4a2824793411188522c22052c15d06ad0106584841b16c6105201dcb01053209aa016c96912ea2c5a015c1230416001417e40298db61b5c58b4019805a231400c8b0b02222c2200ccaf7118a2c2c016803b15f20104014802b041e2bec00c819b022602840918aff16021f443db8b09160213444ac85cb12e61e8c0528946822313444ac85bf12ee21044a340a58dfa1bec04fc84503e9024e7b58f6d07922a045814043925a249c105403d969a075a01cc761162d00b601688c516162bec0ce8b0715f600ac0168039007a00ec57c80290082006404980a1118a2c2c04f8375022225640218003041e25ec08b82b1031a029451e831903ae2d340c540a595f22c2c0888375013e045c1588959031a25ec57d818b15f22c2c0888375013e045c4ac80dd029e029208bc959033102ee6a18d58814f162c3a340a182422bda049c02b007200ec049802d00320104021803d000600a410780a101762be4585811106ea05bc0c682b115fe2bec4ac897d077e029c04f859703160c143ec874b0e86056409284ad03ea0cc44008b03160a0dfc24a84890e02081458040a795f20dd457b811302460aa45808b09022e2be40b786ad021e0ac457f8b071566209415289f70dfa029a151cb09072210e410e422786fe0fda0cec1171611062e57f8597160e0ab455983190fb21d0a08bc3910876087205dcaf906ea256405d809f15fe2be4585811113022bec1518305044e1f6408b85bf031502ee57d895915ee044c09182a915f22c0457f8afb1616044405d8b010f6e0a8a0ccc8410b7e218c2fe862f0611052e0cc819d10c102ee57c87b715fe0efc11380bb0b1e066418e8aff15f21ab437d814b0d890c760fa85c30ad217ea151cb07156625f41df882503320994486858f0b2a082c0fa83ed100e1a2c4fa8b05147a0a3a132c2a306ba17e205dc145028217e205bc959017502561328b0081272bec01d8af901262c240168a37082e110c20a8a2f160a02dc0508aff041e0252189c3ff1629025658383350d160dea049c0a1008600ec020802b005200f400c8afb041e0254580809302250c1657d81db169e0c5a155c9f7176627ea113c3bf0416201c582828f031f10ec584409395f2024c3de8afc831b063457c409395fe165c57c82270fb2063c1bd81530125044e57b8299024502560508aff0dfe00ec57c87b7007a083c55481130f9a165c3a0809506f5044e0508aff0dfe00ec57c87b715f60064020802900562bdc09182a90532044a152caff15f20ac40c68748853b19d4335428f9612104c5b58416843b104c584418b827204fc31340b99eaa08847ab40b786562c22050c019007600e40208043007a00b4014802b041e0a7457d819b15f2000c05c8afb043a2c1c1478af915f6066c1b3800301420a4c1528af90b7a0ea4356837a81432be457d819b06ce0874583898103b60c5c18c817d016e0c4c4ac83eb027e02840c5882506590a3e580829303b60c640be8afd0ada0a3a05ccb0b0222256405c817b03ae10ec58440b995f22bec1b38b0701722d3414981d7160228f41f5813f014902e65838b0b15f20d9c0ed8181063205f41f5813f01710a76015803900762be41b380290082006401e8afb033625641b4414f96020a4c0c0412f870a122a052c3bf15f202e4158820b025e1fec05240b9960e0efc57c8825017205bc15586ad07b502e61df8af9041604bc05c87fb029e07d435686c484cf3c947938a15142e082a050cb07145628d451b8b09082a10d44ce80a0844f0f0c584421d95f605ec0eb843b1611066e57b82a10245061e0918af6823b2bdc59b811c82230dcc584409d813a166457b40a99cf63a42053c19b03e9028e77482191dd500767bb80a680332c244628b0b003213442678b0112b2172c420896d128d0066014802d00322bec4628b0b00762be401c8041008600f40158003041e0dcc13380a90b32007457c8b0b06e6))) (q (ReplayFast.packedGroup 6 0x3b3417844ff9d4e3af227ecea51d7913ee7538eba89f33a9475d44f79cf63a4a27ace7d1d2113ce7298e6889e3395473444ef9caa39aa276c2e91c7d0a166db828489d736e414244e99b1a3682273cd8b1b4113966c68da289c735846ba400b80163542270c00b1a9d137e65482da8477137c11d8c7e89bf31ec64a42c19f0a0b02175cf8305810b8e7c28f8885ab3e0c7c440c9819234e215ac0c91a6d002e064800b1a75093615a8d1e8193137c16a82eb05c603241268ce889bf0ad469144dd856a3482160cf87058102d67bc80b481273da404944d79ece024a225cf63089502e679f80b889a33cf405c42f39e760bca1fccf3905e50bc676d82f085df3b6417740a39dae028c1fc8ee28147028c777441d9c8a0ffe1f58e3085d3380c17442e79c020b9a170cdff05c10ff66fd82de87d70bb41fe83ff1bf20fac70443ff87fe385a1fec3fd1c490a166e4828485a3371c16842bb9b8a0aea202cdc1056d0bb624582ed080a36fc20e8dce880b10146ee448b9b52101e6c983f79afa0fb66b383e59aae0f866a083979a5a0b961678d1885b732fc13d42cf87160e5c17282db19c232f416743979a12342a1c5cca706ab31ec6484243981e090a17ccc0d04850b0617c82c107da3e4a160c2c11f350be617c835507da3e421aac2c11f3102e605c8f5307ee3d2205cc0b91eb90bce1798f5107ee3d1a179c0b91eb50bc617883f91dcd0bc60518ef285df0bbc1fc8ee485df028c77842e985d20bbc1f58e1085df0ffc70f42e987fa38b2173c2e705d20fac70742e987fe3872173c3fd1c550b8617082e707d63832173c3ff1c350b861fe8e2885bf0b7c17083eb1c150b861ff8e1885bf0ff47134285850a0b7c20e8dd685bf10146f242d185e60b4420e8dd485a310146f142bb85e20aec20e8dd2857710146f042b785de0adc20e8dd0856f10146ef42b5856a0ba40648ce505c10ad66848d0e84f709ec17382df05a2338a13dcd091a19090e15d83e504860adc13d82b5080d0a763418afc85130e5c583838b13222c1204dcf4b06023d32015c59715ee02742c7802a81130844061809b011104be5858495025d0566109829c814b2c141f080a4824b2804501815902490546109817702a1048e0fc835480930014144403595ee012401a8122890b2bf43918b850e410476585848b16b21212050c11d01410d5e1ab8b048903120458544cd89162c2a1e6c3cd160d132e3a48afe898f1d1457f44c38e3e2bf2260c71d15f912fe3918afc897b1d1c57f44bb8e862bfa25cc0070fcd12de3668af886770cec58142218442293a25ac9bb160912c64fa8b06895f27f458344ad93ee2c1a111c223158112964f98b06893b27ec5834225844a138a24dc7a3160112663cf8b0085670274159449782fa2bcc34842c580020b12246c21913110ece1d98b048913084c0a8433d867a2c0a19fc33f16050d0e1a18b0286830d045814487842e1aaa01bc20f006d075e0eb8afa87770eec58243b5876a2c121eac3d5160d106e20d8b08882b1054584441988322c2220bc4171611120e109866a846f08dc57f423d847a2bfa23fc9bd160911e64df8b0488ef1b2457c44758d862be2239c6cb15f111c63628af888df2704582446d844a2b62235c7a5160111a638d8afc88cf26dc582411b82362bda08cc11915ed11962418b0a84d309a4580426b84d62c02231c62715ed117e3158af688b7188457b44578c522bda22ac62315ed11263d38b0085a7189457b42bd8f422c02127c79d1601002600484ec808b011429a8af881930b4c0648cc3020e32e465d8cc50c6e2bdc6528ca91926093c63b80d518f108a663b85dd18f1032622482bd194a328c11482bd19461124064824f192a31ec15d83e504860adc13d8407056a30345958c0e845332346498229049d032663b80c918f1114e75480431d5507060e08af888a30bd417b81d2889f2bec0ba825a82e32bec0b881df03b511364bb884111110e261c481d2823f047c57b4407880e308215ec2bd1959024e0498f708897024c7b74449857a32ba121c24318990f961f28c5c8887079c57d443d95fa1d4c38f44379b1e1d5c6c844319612109c180837d083510b657e87510cf21c8a214cea9123a3aaa20fc00503ed10766e6827f1b95104e6ce8d9f1b1e36446c18b5b1af5104672b88971cb110363a08afe860328f421e8b0680cb019429e8af683b3076457d42c384fe1f3457d8af7088e018c12d42bf82ee2bea15cca7914ee2c5a154c30116150a7e220841e852f14a4430427f84fe0a5c1548afa852f1f5457b427f96020a5c14f8aff0fb22bda12ccb0104e60252129c2030402074a120c5970c4108e61a6891d160508ce107851e845f2bf43918b990e3d05fe33b871a81f32bfc34487510e8903d645e88b903e9002e119840d045e05fc1268ceb04720afc15c800b0482094c12c8ccb1972333463b827f01ea31e465d8c4b0bc903d66288c6501f231e463b8cbb1972316462d80f50c0e2bda07ccc7318c231c46438c9b01f232c215cc2b919020b0c0838c96857f0b0c08382bf193632cc0058ccc881b342468942339a4e34942068d150466345a206c24d19ce0b8c17582d59a123442126c2d5081a0af4659824d057e3272206ccc9057a32b46518ca5198e32ec5a38cb8857b093464c8c9704fe093e11d8c7c849b) (q (ReplayFast.packedGroup 6 0xc722d9c84112b2251a096c12b025a2c521b1cb0b092a0d8a2b4c5d50d5e14ec28e428392ba258c58b409b8506026c2d94283960a026c78f850d0c7e15a2126c2831a562bec57c8d170b5609346998d468b37026c2cd4505813615a2280c61b0a01028e30d80a289bb0a0c26e43fd8b220ff2170c59105c10b9e2c882e689db164427642b585060ad2167c2830499090e1218283059d032614180c8856f0a0c2c88243056d0fae141824307d50d56141824306a90b7e12182830b220b7c739438b84860a0c1c5436d84860a0c1b68daa85b70a0c12182da81730a0c12180b8820f0a0c121810685cb0a0c12182e51b09138e00584e289a3026c26840938136024a26bc09b09ad0bce04d82f287f3026c1fc42f985f21412281c2f90a050bbe30d82ee85e3186c76782f08cbf0be477d465d85f23bf22e1c5c30b8e07d2166c80d059a2c0a32dc17b047919662098d631ad9195e3b8876d0415195657e86e50ca71d4c11741c195f209cc0e04651947a0872327c43b02ee096a325cb090882087231bccbb0c6e32e2322c38913160aaa321c98b071211e2320cb01052609a231fcf2d1e5e045c78a8f188a4b2be4292863d8f7a11c231dcf2504763c9a31cc243050634ac16d462b95f60a4c314c17b03b1189e72586259c5e38da311c0b50896007430b462189762e7c206461f907e210c0fa46158dda2bf2270ca0907e62c1a005c28309c2187c69485990c2a002a30fc2b5001516662d58d1485f32c2477a82891ded0a0e66e82f919ba337c2cc828315f916660af8af885f32c1414e8cde8137026c5844243848614cc17c45918b221664581461b9da63b444b246179f160b0230ac24d0191168658080c70532168202ac055003200da11dca251446082a09ccafd15fe1d4c11d8139097900ee58080c70075184e2e985d703e9068e0db81a3121915762ae8afe80bf017c307461195522adc266460f807e00da306c0ff021a115228bc67308e103b607680eb08b503f623180fd08b506e6582820b0a2e201c0dc88688ab318c429585590c172e0c2fe455f95fe162c2af46098c6618d458b45158bce2e0c28a460795ee082c29c818c8bd32bdc317858b08c5014e00c8053006d06465828afd01ae037433e851703220ee228acafd0ea214522f3cafd0ea219f41dc45e59462044458241ab90c606ac430417988d205e426145e385ba0b120c4c0ad06a607da026c04d031117465848427082915c61848571041517362138b048b8b0c24105880710d116e62cb874c8b6f108458a45b596020a4c13145b39e3e14342b485b19e5a3cbc1e78f131e31130669e81f11a7d09ee69582ec84772bf42608b970985029e57f83090786029a083c23b020e09ea2d7cd3d0daa34fa2d6cf25144a3c9a2d5cd3d03ce34fa2d4caf90cf21b5423945a79aca35b2187c299061d169625e816b0819168e29c88848b432c04139830e8b3b3a04744459b960e3c541e785071e3a3cb42b445999bea0b346fb45938592074a2c8cdf5101a37da13bcd8f0eda3642138c27704e22c522c4c66d090516163a785848b0f19f450384668a7f2bfc3a8853e84f309cc57c8279076e2bf22c2c755162d160e7508eb68b033adc764457f96020a64131457d820603ec22a457b852a06022bcc309041615d640b888a8ae3201c432456f9e1615ae78e8f2c847308e40fb456989a20fe405a844b05aa0074175403b960209cc01d45678ea6082a2b2c6dd08e9158e584843b0439158624884cc8abf1d4c25e455d8ea6163c25e455b8a56218c2a6811517061802291c523046504164058861020a21a22acc52b0c6218022abcb09084e01022aacaf70c5e1634231454f8a9e2c222a9c52f145e21822a8c95f0a5e15dc3de85fa8a9f110410e432b95220cac581454d822a04142fe454b88d205041dc45498c5e15cc2ff4547960a0e2428b45118a222bfa2a2c21b043e096a2a1c301088222022a0c10d08e914fe34484ca89b30c243af84d88a7b093c5ce849a8a6b162c317862c8a63149c11942ab85562c1a28fc6af0d5a07d228ec5290465146e2ec87b10c5e15cc4ac85fe82b31ab40ac451984160c2440c888a8a2f2c142378479100e19f410541b588f206d40c545158cfa1302289c98d131e07d2288c58b0ea6143e1b28b9b09790e265028a07041500f657d803d062d0e1e1c38388844f089c58544df83fe07f40e9439b82ea12221ccc39b0732074a26dc1df03c607da24fc29304e609b2195c32b093e2c1226cc36f0eb20c22245ce851d3d10767428e98880f397473944059c66391a1ffce331c990ff620283fc87ef36546d543ed9b2a36c21f5c2e51afd0f966b48d7e87c335a46c242db85b63562167c2cf1a690e5e68d8d3487170b3c69742ed9a3634ba16fc2b7083a397a15bc2b707fe392215bc38b056e0b7c1768dfc87170fac71a42b787160adc2458dc287170db42038dac86db0d541fb8d9686ab0b941f68d8085cb0b941f28d6a85cb0b6c1f08d5a85b70b6c1cb8d4485b70b3c1728d30859f02e41678d1c855f290c34a416d855e05b2026c36d0099061626d818482cf13640b3423b8476137a13dc23b195209ec1c58cc0817308ec16d83551955024e05c809289af02e426b44d189a2135a286cf231e65142e7908f328a133c8c79845079e423cc2282ceff1e21140e77f8f0e8a03) (ReplayFast.packedGroup 6 0x1d6405a401d8eb200723bec7571ced1de63a48d5e8ee71d246ae476d8eae39e23b5c97b0a7622021b9c825095d0c561b9831506dd014602880368ecb2c2c2668b5708c9159e3a8856685bf2bdc2de897b0aaa181a15bc7490eae035415b84070d4a0b7a311c75909ae188a11dc3f1042a08ea3b1c00716291d863a480d5071602ec2cc82da8ebf0f941f6c3ed05751d76032825a8d4b1a9472147598eb22c1c7b98ab51ee91d667b984b31ee91d5e73688c888273624209446995fa223c44a830906e315cc1b88602874b035c074816515fa1ec423483b90ae60e92301c5ff16fa180a3a5c757048e2bfa1b8c46906e2130a0abc15707351d266a981fb1aa9196657f8d7b1b0e19622f6c2d30bda08ca168cf191d660b423a3c6911e391d16424884b03e91d0e5828a0508dd0fde1fb83fc8e8317244ac8847128d1cee42685308e6f363c1228d908e1f2f0448642298bca105a05cc0b901ab31dc63c822901aa2bda376cd6f1b061c3a0fdc1fb0dda2c02399c65f1c9d0da6581895f0aee0da2398c495070a0d8c5ab84cc8e5f23241b1469d8d8e1a72396cda70f2a3692395c6ef0de207d205cc0b9020e18dc65247278a4e211c4ac886687332c241c284cf0aad05461cc81508def067c5da849c8dc717242984343857636646d742d18d623c1a038c33b00e20d0a15dc6f705750a1637b84e51b120a146ce84ed1b6613cc16880a90cbe13e472786b71cca141c73c86e30a090ff637b83fc8e471bdc16844eb8dee13aa390c6f705090ade37b82b685bf1bdc16f471f8cfa0c7238ec57f15f5089624982248c832c042678640846b109c20c404f809e019c11a43d982f60f622b7c06504b513d62f28427035614bc57c41d59c6e39440ea84ef1cf213d474684f91d421adc75b85070d8e15bc282471b961623122d3c5bd0f621ea2270cd9d082610dc2d343f187e213840fb428985122c2238cc2ff095612c238bc65715f919065808641167a16d2389cd3d0dba34fa13bc27715f91c4672b88a31cb11c3e6cd8d6307c91c2e7808f06894b2c1c2528bc709610f8e7928f27142e0f8a384c4b716fe11ca0afc15f15f91c1e002820a8e0b145c176408181020eea381cb0702f61a3204cc099023d1c06583844706351bfe323864d04cd1bf657f8a9b0df31d5426346f79b7a1ad46dd40c9819234ac69943e39e4a0f8c793418b88ce2f1c0c5410d821a082a37ac59701f90b6616c82c486372c1c255831a896b2c1425a8bad08f11bb637a8afc83cb07940f08b148dd72ef448646e39d1a3cb47508f1d1d6e1b1c34846e19a2e0e5c57c8d471a9216ac69482ec8af715ec58046df84fe0a4c25e46db9002154a36ccb01012a2d0413444e9950a088a272c4e909ca363c6c88d871af62d6c6bc465d8bfa04fc2fd45918bb6126228bcaf7194608a40834503822a040422b45018c1e2be4107803703ea011428b411182222c1217cc50105f10bc617882f885c30bc428142bb85760b8215ac2b51a9503260648d4c85f3197417c42e98cba3c32051c0a31d5e3b1a173c2e70b220ba472046d785ce38f232fc2e71c75028e051865e85df3b2c17745c181aa170457b44b3956e12cc57f45dd81aa177457b46b595fa1f0a2edc0d50bb62bda322c645160d190e3218b048cdf19bc57e405f818a017a28ac51515f918ce2de87c90c660b4a2f1c2f50bc50fbe02e86b486f73c94793837b07dd0f8e20183e28d371a6c580453d8a7a2c02366c6ef0ce61ab4241433789a60cdc52a8334872f13741cb462184fe1f34135443384fe0a541cac62115fd05b60b6843287270e4c1ca81d28d972c2c10284648d9314ac43345e38726178a363cec905dd1b1603080368d8706ac10546c18cee120a35ecb07140a206c256466f8cde1d4425f4111876a0eec0af811108e10e361c6838f03a51ae606880d303a51ade28085028d6b0314307435386a610a4581411f95ee047c59781868d673acc358c65f1d8a028a31fca1d1e4d185e37e86fb03e90d4e75483531d5504c665d8cb9026218dc57b450d960a3c047838f1f0a1a134405a8617003a112c31f83f88b033a842c082ee8d570f3c1338b068d53395c44b8e588d4f040410546a59cae2d9472c409f908e027a351c06315f51a3e3478afa8aeb25b42ba44d389a62b4c580432b86562bf22e7c5cf18f2041c6528ca30c6e031c64680b88d432bfc6bc84370d3f360c6cc463d95f214bc31e469d87f215be32e856e87d33cb41fc43d587d22bea048c3cd01220f52161c8c3118e07d215fc2bf058516de21285b68827367c2098d791b051a6e1348b3d04c51a663de83aa8d2f034c01b43ef87de2c521d5c9590a5e17f2189cf251e4e0eac18946819b1e195c6c8415f82be1a0457c4665818603140e943e387c6100458381f7142a199234aceb70d273cb47648f1d05de1a4632e8f0a8d1f110412d446d8f6628b4236468d960e10ec1e643f187e2282458345e18bc2177c0fa468396060b2c33a411b82322cec08d467b96021784333467596060d0c599833c8cdb086458b4667818202f43338b008cd71f3420646698cf2082a333c7af0a3e126230ac61515f51996001820a8cc72bec0eb8b2d03b1198613f83e68c37256c4a9833a8c2b015c19cc2a104b50a76297833882bf057c14e8b048bab104473041fb8c2a07ec57f431d8c5e)))) (q (q (ReplayFast.packedGroup 6 0x216602f81d290af16bc389820a90a30a84227410d83560432427c06d03ed185e57f86170cd5212e2cb8afe8a4b14940fa445588ae2e4422a484992be14bc1df483f83d607da0f4c1e916290a5e4238296907b0a84192483b8bca106231fc17d04b509ee13d85990fa112ee25d84c7174a2bfa306c63f1e4915f62be860d08ed0a2e5008a03051520e6032806308b5196e57f84ab0cb520de3d7872b093120d66b6869f057509ee1cb827b0e7509063e68240850f2bdc03d828681332bdc09380988b131a1c2c447ef8fde3c921f0cd631ada0f8457e459184c21642419c7b11063172c24c482f9b321c8a1c7c107194a0e3a0cfc4af1736067a3f8caff15661fc23f4c65f0fd1120e06b867d0905143e2878afe905b1f1c265449d960e263c345849c9007210457f86e510050c061808b0886d32ef41b4482b9cca13da1f5c3eb10530fdc21b8afc9047041c65283789043179440fc80b10c120761c28556902f1ad413985770e912056580820301a2098a409c32b0a29101672184110809204615d82c19ada1a8205ac0b50581203e1298136901b141c74485051d461a523ddc4f90f7520260fd86f3090105e60bc8afc83ab197c0ea4135826a32ea402c1fb0a29200e4bb87cd0a221ffe18485190a720c42177ceb305dd04de06381368ff72a6427447f98dae393a13eceb505dd02260ff808882f315dc3d88178844b09f4112436597160d923f2c5e503a11f8e35b87e28e4b02a43b987e487c30f8420044838dca159c39243738ce2120a175cb07154a0dca16ac2d505d50fb635082ba8137026c1f68e368fef2dbc232413784e604da3fac10705d91fa672787c99cca1dca3c2ce950839026e7278e6509ee13e472587730f923a8404d476d9c5e117a2ddcb0715662094252459b9d463ada22fc3ff08221f22168c2d11e51054622f8af680230804008815089d7210c2dd859a85cf13ac17347218e420b9a276c4eb09d90b8e39084ec816b02d417142d5816a0b5227bc76d09ed1de63b68e8e8ee71db474642b5856a1de2064c0c90ef11c8e6da87228e7735243b941118e220442398c7e9161517262e4873a8af717742bd46fb8e622c2a103c1fb040d0e3e3c28b0082af0e3c0ab4367931e0d9a371c8470dc51bde37b8b068ad3210c2b4464f8c9e2bea319c63315ed056637d898f0d1605620b1c15f02c505860af81608fe705f425847f18d1619aa3abc7571e4d19ae57f85970cd50ff62c786e685af2c1c50386870ded0b1616b82c4850f0bf4143417f82fe2bf21b6c36d07f91e963d28f248fdf283479346ff9b4a0aea376cd9907d904867928f2714263c9c13386ff141a0482200c4010dd91fb674a82848fd73a5474e47ad9d2a1eb23ddcea10f751fa624a82fb0ec91b9e57f868b0dce131a1c6c38d08c91ee675b87b88fcf2bdc2cb8b07156617a423180fd07121bdc257868910360c723c9caff072a116c345876981e607d20c6caf7063a1e4c0c6435d9b1e36441ae87688fcb13e475086b71d6e1f8e36387e19e262c1c5828f01022e1e9a2b5c5070ad502ee05d83e08fbf2c0414a81f904c51f762b384c68fa727944ef8394849b09343b946e18dc21dca3c2c5bd0f9a1f4a2d0c6910f0910062008d98856f2bec69585ab056d145e28b80b90b423232388cb0507762d241da4137853209b209accb9026a04da201c5110a7e082a200c4371af50f5e7928f2704ce100c20083d6848f2c1c5028819095d09166c78d910d02091c122841e8bf70ba478e43678dce0d9a247ce571cb21c442474103820617ea3edc517017200ec64647c59a2e2be457d8d2b0b561f123becb01054a09622eac5d50ef91f6672587c881373adc74486c71d3a0bc4359809a8fab36cc39143f19e4a0fc479347d38dca1ec424d41d59ec207523e8cd470ee51f26730877c85170a2c1c447c585da02ea3d2c7a51e4d1f0e3448a070f8319f43a884868f7f13fc3ddceb70d6e1ee636387a68f6b399427c876d0d6e3a343d6c5071d421eb23d9c0bb1add162e05d83e488bf162c22f47ad8d2a14123d4c00507bd0aee6d782ba87d7323457b8ca30c6e0faa09bc13716291e9e28386910ad715ac28247a58802100c0fb47a38a56218a11dcf2504763c9a1b3c68b0d81055e0fe8156862b0d9c18a47a1960e1a2450b84b0890b19e424244078f5e2bf2202c405080d1ba637386e903e9046e08d8af68e97363c3a58d908f3f14e42a688828ed31da458b479d84fe1a6a2bdc5cb0b7e15ec57b4103820617fa0bfca8d02fd1e6e2aa820a8f2f17a43034743960a20243a1445f81c2037418e845f170217a23c9cb8908bd1d6634482aa84d30854105405184d22c0200cc01900a11d5e5068a13162d1d262e485270bf51c2e4438b8111150a36546851484d309bc14682688b3714ec298448f913a082a221c8250885112e585848f09421332221c97b0b2e2acc375401d88960072110c443044107563ab875903a9026e3ac82e90136166c38542858eae1d64142450d8eb2143231cc759013503563a480d50c711e163ac859a8a0b1d6428244078eae101a27bc75709ed02a63ab80a88487035412143eb81aa1d241f5435581aa1d241aa438b81aa0e2a1b6c0d50e920db216dc0d50e920b6a083c0d5020d02ee3a480ba85cb1d2406a82e489c71d24271400b8e92002c6b08d76816b) (q (ReplayFast.packedGroup 6 0xc742fe852105851c7e57b881b1199146e5828b0907222c1c57d867706ce05f41448301139a105c45581d90bca02c401788af08f211fc102832b059a012c027833d067612a425180af01662c52039cafb121201cc26d43a38bca151a1bacb05151a1d0c38f837480672c24019839116162312019cb0900660e8c06882050e350e8e584840f00660a243d482570bb61c6c10280cb031b2bdc4b88b07109a2c144ac851b1106251c1c487990f1a2b14565818d00ca22ac27582c2831b2bdc4b88b050dc60b4c1d182c311f6241436086770d0e12d40c68a850092229c30448ab91561b02392ce650e491cde44c8eaa874314bc1d0441f8e6e107c34046038ae6180a460c301083518f657c851f145e19fc31e47a9918a2c24130825d11920d8c58188b08e5f22c4581872e826304c42d787a9098122ee0f68b1487572bec0f188c082972be435688ba821b256457c852f0f5e0eac14e865d0ada052c4ac8af90a5e1ebc41e851f0cf219cc198809f02190dde4208376926714bc2384931817a02fc3a2896d110105ae0b2816a925f2eb4431416b82d60ee2493c9570b092486411895880d701ac26d491d973a11d248dc8810386222248ccafb00ba20ca29ec4cf09a62c042ec853c922f027c4a3491595ee25ec12043f58aa21ef42bb8b8d07e9244e05e809f0a391e7643b879d0729244658484510a9d243e57f88030f9a14fa485cb0908a20872258cb0715662094258490785f6241a484cafb03b22cc40ed490788862c0a480caf70b2e25c43e685d908c509a62d782690981067e0cf8b0691ff07e4160cafd1ac60b0247ec1fb0de60aa23aaca8d0eaa24bc50f822291ef114c001823891eb1794180841a91e7157418448f18bca0102477c4b315520c8a3afcaff1af210dc3af48ed9616094c1b148eb8aba15e2474c4b3178604ba473c32b14b213323b0c84d0339138e58582530fed026e08384dd019235c413d84e10e46197c27184e705ce13cc74a8b071a560f543b0823907ca026a472cbad10cd238e213886c91c310d421f8b148cab2bf42b98654853f114414f48df912a0c4246ecf35102e1f8246dcf13139e3c522d1c8950b45207e4a9881e87f72c2c24a837f07f51f8e7808ea309fe22843f148a39d12141675184ff0d6e141c451850490972bdc13f82931096116a46cc17d0d1d22ce35887858f0a3ad228ec6af0a391fde58587f706691c46582837f160a07dc156871090f705f40bd840c9087172c56589750b6520f657c851f08e1192e58482f70c95205e584843b0722106a052cb05084e0292314cafb087618a23dbc8b310d118160fe81ff08a112ce2598ab5160d14c642185308a6714bc3db8604885f0c24188413d828e04f422a42b5856a34f406482cf1a2e34545a98d3e8803179421740478a66011a172c09f08010b6e16d82e48eb7254c40b448381d2120a0e5c1cb0eb520ce41e8afa9013202457d483190f62bda346c68d160d08d611a8b088b0f20c4580424184822bda1adc833160108961ad822486d7161c582432396160dac240424f849e2c02044c32301110d9657f83650995115622a8af68b232b4c2c8405f85ee017a008c00f002108e611c8ea8879b008400b84c08117021404583cc91af0fdc20245a1960a3c0c2d0467186de00b418843c98ce212d217fc2ff079120de41b8b00842f085c22948d581fa082a469cb0111a3147c41b48cd863a233203fc07f03ed1da60a98768846f20942a1406f8dba0cc2035c06f00d608da039c07300da08da388c2cb0e21233e166833a84733aac1a98238919b2404482845691972bf453e851490bf217c57e48c180b60c5a45ecafb05320f9a45dcaf90ce618f239ac7351219171e2e385310a4e0f722e1c2130c9e07d42e180650a6122de2ac820a916b0b1c16c48b396fa2192457c1e103de092a456c58f1219217e2b9843c8bff078c42f42bd85920ed2127c2bd1742093a085c7b10bfa17fc2958573071104263358109021622ae0be825a8113023404448a995fe1614372850e91473cb478e86910d8e22863f58eb8913f179420a489d865629f43b2489b88a20a8a01ac07b062e00d40fb4899924624ac58b489785fe2aa4240488392b21562172c2e5057521f675a86b090f70a8404c417395f6136c0fb81730cc52166228885890a7214c4a3487996021eac3e3849a90ef2bfc3e6839490eb2bec220880887f70fec5854851959a2c2c2698acd0ec917e657d844100c62142140c5f9114a0a0242dc85b15f509ee26e8afb1a5634cc13d44e19ada19646c484e090e301ac036833c880307d4309851c85cb02e426e8d330fa235bc172840115f9188e1fc86228d9f14bc51786ce81232bec0ec809109b50a2e57b8389051614e4169486f912a1b221b6cd7b06d91d5e3ab8f248eb71d6c26c486d96120df421d841a90d738bc202462389ae188c00e8ad305a91a361c8868c898334f469f8afb098220fa42fc1f1066120260f1805b00791d76412897b110105063ae8880827f04fc0a084b88bf31614453828087f712ac19943f592be14bc2fc43b38dca2bfc26484a91011025e1fa83fb025901f657b82fd03ee025c08f407980fa0ed403f807903b9020604083b2810720ec280407d810601f40ee45a98b520c5a418c7b7106118fe13f863e806f031401b485d8c9e199242dc1e503b1) (ReplayFast.packedGroup 6 0x358c1758323094e12844588e811ec2173c72180d91af2095c032831f0136019418f82eb01b20974130802f11de146c57d818f0211026e652809b161210ec57d409b84f60c1412d8d6d07961a8413082570bb62bec6468ebf1e6a205c2f280b11c5e026c0864135961204d421d8afa826b25b410e841b109a17944ac855b0651026e09a81e301350c7e17580d904ba098401788ef0a36095c57b866b15f605f418f8b0888d30bac06c825d04c200bc477851b04ae176c0638af7122a19ac0328afb02fa096c21d8b0888730bac06c825d04c200bc477851b04ae176c234866b02fa2c2421c81090add11a65848af701a20bac130802f087211a415f890a88d30bac21c8af7018e034406c825d04c200bc477851b0f522c1412b85db008208742e1859508720874485884d04262564027879908d20b0a2e1c5e5109a12f44ac804f158a2b2c57e855b0b86159a2b7c9710ade09022e1c281100e1eda2a4c93315f111a642680c10b850bae06c825d04c200bc477851b04ae176c58482eb15ee1f342cb866b15f611a446c8971107111a62a48b070a36036412e8261005e23bc1758af70cd6276c3d483a316090bae3d48b05160e15245848261005e262c28d82570bb6031c2e389db0bfa27844b681650bb621042d982eb11161dfc19584688b8f2c1c4c7896d0b76194447a884d12b216cc3cc85c7058500ce02085e5043a074442680330a4e201c3cc8863041604042e445fd8d4623622a4c5fd15ee031c583825d04c200bc3d485db0a920c04582821d11ea21344ac804f0efe2b34464846515fa1954195855b0a8d152612e8261005e23bc2a48b07104a12ba2fecb070a920974130802f11de095c28d80d912e217f441284ae8bfb19ac0be85db060202bc08482408a932c1c06c825d04c200bc477851b02ca1ea458285db140a15243d48b05160e176c06389591082013c4ac8ac5159604940858afc8a932bdc3e68597097a2bdc2cb87cd0a911276080888a81b3231412e8261005e0b1c58385fd1036038406c8323046223bc0b287a9160a095c24e80d10c2e169457d461792da185c4c78643094a1cfc0d188c70c89185e583881b140a1af4257873f0ca202bc0d18616893b0974130802f058e2c1c2fe87a9160a2814191823111de095c2ed8af712e2090424e46458e8a222a321c651015e21341944617909a222224ec53b058602bc24e45fd84ba098401782c7160e23bc0b285db0bfa0974130802f058e2c1c191823111de05943d48b0504ae176c06886170b4a2bea30bc96d104a185c32880af109a222418485b30efe195230bcb07104a129434582c3126214dc57e85ed041517f657b89010f9a165c4b880fd0416051c412870e8bdb1ec432a45b98416159c2c7874c8b4b2c242fc89108a9324044b8814511a9146e3728afc82cb059457f851b0dca2bf228dc5db0a9209740b28aff04c200bc3d48b05159a232428d454992da16ca290caff0f9a165c2d2451b90261192254c44704b511fe0d28af888df0c0421d8441160e0e8e4c783a282cb059419583a505d50e8e41288c70a261d143b542eb805e098412e88c908c90596175802f0f5209840b283a285d70e94175445995f214bc23a43a592da02da175c02f04c209741638b03116105965828b07140e037406b8aa513161914175816511ea190a1d1c96d118e2c1c3d48b05140e00bc130825d0bb60e8c34383a50f2a00ca1d1cb0b12da2c1c4128b05074621344588b03064612cc38c84ad11ea263c28980330a4e25643cc83dd04650e8e58588250ca21c6419188b116050dd63e685b8858f2c2c2558322858b0b1c16243738d0e0dca19ec1e70daa2be2017c02f15f90b4e75483491d550a2e0be80ae849734540d88d168387201c10540b39566185a017c02f161102be032830104b501a62378b9908fd013e4a38bc0805f00bc3798b0b0de21bbc3c887830f2a176c1cf839d0d722bdc4b8804f0e8a0b0c29d85ec809f1d144a3403392b2245a017c5db1612012c1cf839d0d722bdc4b8802f0f3216ca017cb0900960e7c1ce86b915ee0a941c8803305121ea458282610bb6013c4ac802e809f1b040278af712e21e342aa8acb158a2c1c3d88b05126e0b0c49e8069160e0c0414586f680d3105c2f2855b0a4e0e241d185fd10c61bdc54281c30c11013e58286c112e21d04161404b96162312017cb09073e0e7435c8af7118e25c41528391160e05f401987b105121ea413082570bb615240258b09073e0e7415287b10bb61ae457b854912e20e44583817d00660a243d48b0504c2097412b87f106ce19dc34388c91162231428d806915ee15245848391160e0a24032802f040a013c259871f095e220c1c440698d1e20943cf8389095e12cc19a832b0969012e2908301139a105c12d8065005e09041028aff00d2012c02784590952128c057878d013e251a057c5e506022bdc58285a705a62b14565863106ea0e8c5cc8a8508fe182416681c5067a0cec12580b3015e216a290cb09073e0e7415287b10bb61ae457b854912e20e44583817d05121ea458282570e8601940178241040a013c2598521104a12ba3a1c39f073a0a943d885db0d722bdc2a4897107222c1c3d48b0504ae1d0c4128b068e871d0c1c4868f0f3d1d0e1c8828904ae067c25784b3009e081410782c28a432bdc5038a050712))) (q (ReplayFast.packedGroup 6 0xfbc4838afd03962bf43d885bd12ee0d1c584889f082a21042138959160a19541ee85e7113a0bfc4874143961225dc288880306022ecc46081430b9907fe57d824d00ee2c241d6814d0c960ddc0098166830b2bf412682070e962bfc043824d05da07e40ff81fd15f6358c6b682a100c606142208b0885db25dc0438b0715fe07e457e8afb049a081c58085bd00ee0e3c0328057083e0bb4426889506210bb6176840a871f2be40438aff03f207fc0fe8afd15f6369415d8d63049a35b41e38207054206140ed81e3083e14e417643779612110448543478602102a176c301010e2c1c420875c84ef02e41764087810e2bf2091c59712f618b2043c08704ee048c57f81f91602041c65285bd00ee25dc584840b08762bea043c27702462bfc0438077020e32940fc8b010f620d1c4bb884d095607ec4ac8b09016e208c4218ad3158a23244738377062a130c1dc85730aee0c24581867d0df62c121bbc88500ca20ca1a3c6051611072e2698b59071d048e13b807715f2041c6528afb0fb61f341cd87b1039625dc0fd884112b22c2440b88c9087617942138b05068e019430c8545024602441ee84bd0cfa0bfc1dc4347820e32943e680b90f62323429a83dd068e17ac2cb862c868f120c44e82ff0a4109de37087c50789072e0fd84d316b2126a01cc8931122072c01c84d8829b003c00a816681231d441e18376810f0d1c0438aff03f22c0457e84ab060201dc57c8107194a2bec126833902f60a84057820700c6363c6c882770e961dc4048897b029a118a1a3c6e10f8a0f1212fc03109bd0536426842e810f097c0a6807715f209341e287c5010e2c2212fc24d0305048e57e885f05fe157a043c107194a059c00a801315f60c040fd8087020e329405c8afb191a0054009830104be244410e8431109a2c14490879909d625dc57e87b10caa097c10e884d0b7a1f340fd85970586048c032862d0c6217ac3378328810f369415d8afd1ac60e3c3d88d6d15a61a84485821d086212ac419821f109a021c0428b0500ca1a344bb889d0caa0c4428a830886832c0c047834706b20d020a6c14d00ba2bea231c21d09a610e62e5896d0b65102e10e84d30b65053603b8af9049a0f143e28107017232940a68c8c87bb0c241bbc7a30b8905360c185bd0f9a0c042a2820f03f6165c584805f118a22c44ac837712f62c0c46482c315a610c447a8b0507ba048c2248153029a19ac259890305fe0bac2a5814282472bec0fd82550caa096c0be887b0246240c0a143dd8be217dc2fa83dd0c590ce657d817b0671049632f84f31c9e02a43da4077824a09340c183c50f8a041c652820f03f62c241c88b07058209341e287c5020e02e46468ca3024a2c2457d80c500ba0a8403b42c18fe20b0a104cb05100e2814034420795fe35ec0fc8d631b4a20d20e0c86f112a14ac497412596120e7412681668217049408541839602369c47f82ba82cf094c37f84df0581058e69987d080ef2be401f800d1ac601dc68b82cf07220e14307840f08162bec695807b04b616ac69987d11ada06140fc81c104a2058c0b38182830b096c6d282bb078e01ec12d854504a2081c0c28208878f2bfc6bd820d078d0f863ea872311fe36921e3cd8f0d3d01a60348b04878b2bf46b183e105761d7c0fc8da48737041c65285be863f1f3c2c2418b83162c12175cb0b0646239c40242b39b0e3672157ce4308221f62145cb0b03f20b1a13dc2050a9d09a6389826884af38bc32f825684c30744289425d863a042212bcf011c86104472784f30e49069e55381a6848f0a2418083c5095d0776144817d078e12b20cfc389033d06361918b0282cb0c8c2408b03117d04ee057842e826b0cf40ec4033940a00ca04dc175073606940ec4033940e1e5a017c02f01362bfc57d818d12da0984017809b15fe2bec01980d10b4a2c240b287a9160a04d40a1843b160e0974130802f01362bec01987a9160a2bfc06885a5026a0e945848165060223244638481096612944208543111604041058247034611bc4c7813b056506365848827104a2c1c38184ab074a2c2a0a1c21d083621342f289590612171444480fb10c504ee24b82af0b3d04d612e8261005e00cc06385db118a04d40a3813b121a23242598480826b042457e410d8a72237a019c25704ba0984017809b15fe2bec0868b0902ca1ea458285db108223144588b03064612cc09a803316c6153a019c5db04ae09843d48b05005e059412e809b15fe2bdc0868841118a25c44588b03064612cc09a8b07043a00cc584802f04c2106c2ed82570f522c140b28afb04ba026c57f810d108223144588b03064612cc09a80cb1216084c0ba839b0d1e07641618065028500ce4ac804f118e1e543c68afd031a15544c780330a25050e28e847e826b2c1c57b8971104a231c09a858d031e24343c187770292050a09acb07104a25c43ff8309026a0a2c2264135960e2094184844d0a7214ec09a4143828608ba0c7caf70b1a118c0a3890c826b082c28986bc821b231445882c71605016e02d81e303b904263d8860281b33aa475583490ec6226204dc09b11622c0a058c4a915f5026e234843905d6146c0b2802f04c209742ed88c51192119457e832b0f62217c09a8165087211a4130802f118a232457e87b10a360974232832b10be123c21b8b0b0926) (q (ReplayFast.packedGroup 6 0x277c4c682a305ea094c58085e1037f2c0457f89590952149c5658ac5037e1e1c57d84cb102e0a042f28862837f2c043d8844915f61ca440b83b9135a1f920a4c06702822bfc2ca8513135226940e84141851204cc4c58b0b16120a8c17b82f503962322099c133131e262c5858b09099e2c04269813d813e12a2099c0670265004e00988c70a25004e57b898b1616004c269806717121d02009caf700260a244c58067002a0502009caf700ce262c144813d002605061078b0b0b2e22c457f8b0309be0b1a09ec9dd13c62c2409e820f0512074c58488470ed60bd410e413d88762bea08cc78d0f2a103208ac4d90cb101ce58584cf051501ae1118929124a082a033cb0913162c2c4f189e513be263c4ee898d178e0a240338af7022a133c2698b0112ee184c57d870f118e04641d182c311921d1429d894708b62234120813d12b609fc0d1850315fe082c255817b00d60c34192406b95fa19f40a08b0315fe2bf457d817b0956083c26984cf03f6137c33388b512122be4039806a828308f432b8487067a2422035c33d15fe05ec255820f1606134c33e848701d2196c0fd845d09be199c19f88b500d62be208ac06715ee278c4ef8119160626344c7806715ee184c4bb855f1612262c58589e313be2774144870f118e0e8c16187450a76115c22d888d022a051c0db820b029209fc4f2898b178e0a241458aff15fa159c33e821d15f6121c186814082932c041208aff0436181410e4141867a0c1208cc97b0dd5019e4c58b0b1612019c58084cf13c627944ef898f13ba0a24463896d11620b0c3a28afd16060a2c57f814103f6080c10080f9098e1d4c0a4853715f6159c4888118829325b4184888c8283019c580898b16162c24267828913be279457e8433131e231c3a288c912da278c2af89dd09020f2c17681408233068c2ba408784ee162a033cafb131e231c45887451606019c13f82a10fa62bf2033c98b16162c244ee898f13be278c03381190abe25b44c685e113ca2f1c14482c3010e0194079833904b612ec1e58323099e134c57e824f0dca0882043c931111a0f2404384ba82332bfc41983c900ca24c4161406795fa27940fd89df0ade131c4f1870f029225b44c788c70e8a144c2068aff131a1784584898b161627745e380f900ce133c2698667009e2be40df811880cf09fc3e68afb0abe2c244f189dd0512160410e83b708a20c2c03180668443133c269867b15f225b44a38951023309fc1e1895711160c7c0138a270441019e02c806702311636405895310d1160613f8b090c9e0afc03283c3110d15be57d82a102f6157c4f189dd118e144c12d83c900ca24c22afcb0908762bea29cc52f12b2218a29acd83105d041e083873b1a561fd21b4c36916050d861cb87b306c234521b4c80b151a0da220fc3e509b21394159841e8a3b0f9426c84e50cb2107a246c98f115500b63b3814502921dbc58b802d091902463a9809084870f34121451b9cce1dca28cce670ef113de73384f68a2f39943bc413b8dae04ea286c6d71ca113c632f813a89df197c72844eb9b361c8a15dcd9b05750ad615a8d7089bb0ad46b9400b856a002a064c0c91ae113660648d7287cb032400540d581aa0f921cbc0d51add02e605c839689ab02e426e4107820e0e5a04dc09b15f5072e0e58b0a878f226c58441a7840a069a0aec15d078d0e6e4c7839a804f009c57d44b7903a2c22236ca8908d90e1e14c884a817f02fc489401f803e2bea0ffc1ff16150dce4c7837281d3035c074429d853a369c1c38d730e421f546b184e0883f1f5439043cd820e1372159caff1af210dc15943938e960f34389841e870f002c6b984e4834f2c2c1448393070e2c1c0d38b04878b0f1457c436d95a6192c398435586aa0db2256cf0309f61adc2c085a0895325642e5804e893b1c2457c449786de2c5c51c888a86db20a41b64483861223941ee447f85220a9c2db446f90ca218c166861a857b0af4582446b95ee031c14a80988437086c585446988d62e5422444458bca21a2218ce8109161e1220ac49d1101102e440888b00ca0f0c12d827f06c9101e297865c87df2bfc37287cd0a210d862d58afa80130d84222800887932bec031844706710b7658382dd0e010626021800303110f1e57c815f080e12da1e2c91d08ed0ede18483110a6e03ac28c88f50ae10eb653e87f680732bfc01c882d06dd0e6e50383c8871f3c04783850d15a618e21a3c34b068a079214ec0c9056a0b3c26e8d290a2e34520b9c5730539009e03183d0803f009c011801f087605ca060c60b0c0102f657c80c1017a28bc294883c86670b5426a80b481d303a438b42ed95f6018c34742a995fa1ef41db421b87220b1a01fc2a503a6114401f86c4842f358c270419f833e2c1a0ffc33516e20cca0e5c4df055106160be825a829b085c11c41438e6e3aa209dc4ef09e21a94727407780ee328c08386e10f8a0f1203bc077194a041c37087c5078902de6b184e0810f0f0c57e407783fe09341e287c5017232340a6818315f606140438b0700ee2be40fd82ed109a07fc4bb8185049a060c3e683c50f8a021c583807715f207ec57e81cb161202dc464813b01ae03a40a184b316ae100a0a1c8e70a2a05e4582812f160504ee4648afd0f6225dc3e681fb02862d5c10d821f11ce217c09d87fe85db) (ReplayFast.packedGroup 6 0x9fc0328ebf074a22c442185cb12da25644208b0b1ec22c0c74085b311921e345628b091e6a369407f85ab0782390c20f8b051e020a142c083cd1a5634cc07884dd1d2a3afc1d2884312da21044588b031d02172c58588c90b662b143c68da501fe0f0420f8b051e6a2c243c38f6100ca20941758301087610fc21a888b082a224418a848d104a25b4420888b11262c147408b031a560f3469980f104fe05c428d81150a3a1f5412b8ea91d56050c47b83510692001c0ca837301b206641128432891b2bfc3e38ab30b7615241b742eb8b020f346958d3301e2137474a8ebf074a210c4b6884111622c0c74085cb161623242d98ac50f1a369407f83c1083e3c045828e43161216ac79a87871ec2104400584e504fe1ec4032825b00f60c5c24681e303ce0b0c11c850301d614dc68b87f50f66104c3ea82e709e602a427c86b705d63a045848f35064a095a175caff07da1fe43e48ea11d6e1b1c3f088dd07220f2c2f282eb09490a165838f15102e10ec26d83d5060a38bc2f281b11b22078c68b82390fea1ecc14285ad0476033c1ee44a58caa15c220fce4316123cd47b08b0b08220e1421386fb06c623a420d881715fe0acc20f83e106022c1c78987c709e62094054888b082a2244449831506de1d5c0a184f9090e1f247508eb70d8e0bc42b586911e0612942a4c3b1150a1522243ce2f0e650f064b68b0901fe172c2d98ac50f0e0e9458588410f6201944398441096e18fc58282830586132c3608677160e0a2426d88f10f6e26a41dc428392b203ac497872681ff172c4b685b30f1a369479a8b09158a231c46183a5161622c4581895911923a047b0884110863afc2088e951a5616041e68d3301e2137457c863d0a5e2c1437d836315fe0acc20f83e10f8e173c72184f30152158c3e485e10b96230c463863d1e063afc20888b11d02160469583cd1a6603c41d28b0b160623244b685b30f1a369457c8b0516121bec26e82b306c60f8457f85cf1c86158c3e4841f09e602a474a8ea109fe1adc3e38f35158a3d844208843104a03fc180843b11161054789889305060f0207fc96d161222c458183a51616172c46488c3118e18f458286fb15fe1f1c1c28af90b662b143c3884300ca18fc20d85e5090e03fc2c786fc8bc312b41d381428ac71fe42b183ec8b9f2c241c2884110e614e42f280408b9b199403e45c98d5a04f207fc95915f214bc3d880ff029605bc04f86c28b8f176c01784988b87358c27045639ac635b2275cd7b1b06158c275459f8b3e114a25ec7f9097915d671b857482631ecc09883968b4b0f2c12d40ff81fe03ec19844bb9a56002c26e84e505c613cc05484f90d6e2bfc08a83250faa2c1c7898733022e12ea2d0cea91d5605341a88349117512be3d984ae8783050c3dc402d805a0f02292caf90a3e14922cfc6d30285067e22b819e8b2b03fc07d84748b03329430e8ca282431aac09081088aeb143419c45338cf21272141cf251e4e1fbc2998a13050515be03a825a872735ec6c18aff105e13ac1c985639ac6162a2afce81114514ce3ab82670ae6192429942ed85da2be22a4c68900d5146e39e873909490bb633f82ec8977141c3e484ba8a0719fc36744f7945e14e226dc27f064a2bfc3e782ba8997263c360417782ee3c1a25ec6270a3512ee75086950c4512be6c1824e890f1794420836f0a71120625384a11629118e71783ff08be146c451404b870a012a22ec2b31aca138222dcb090882087222bc5ed15f910ce4ac80c10a4e0b0a206c5e510d9102e57b89710bb21f3437a430f9602031c18743ad86560eb21ecc43b07b10f2625e863f098d0ede7928a211e4d0e8e415833509ed0ce63e4851b066b1a9472540958d6a1ebc04a431f8a722be2186c4bd0c7e12ea176caf9145e152215dc7530ea2210440b85e512b20a0443188690a56070a05cc0b90e7634ac13b424f9ac62bf41a182bb086e35ec2c5423d865629f419a4221896612ac257406f8a5a01ba0dfc3f70982162a0bbc6b111ee3aca0a4cafb00c60a6403d413395ee328c31b838a81e31f442cc810681ab162c2cc80d480cf136c0fb81eb0939004e57d80130512158c584843b0026262c5858289099e2c0423140139612019c57f884d0266004c4f189dd12da2204032883280cf213409980671612262c58589e313be263c4ee898d178e03c426784d31602178457e86e510f225b42ca804f1102222c2898957078623ec07984e9049e1f3c1b740f181e20f2c4c58b0b0956019c2ca851313c604cc4ee884d12da2204032858f16122bec21d801313ca2f1c1448afd02922c04372840a81e3019c2ca8513041e04cc4b68b0915f610ec4588b03109a262c58589e313ca2774144832303f62bf407882fb02ee07f420540f185122f1c4f280130266213457d8b09087625b4033858f0b2a144c4f189dd110201944c588b116062bf40a48b01064607ec078888b1616277c11384cd0656205c2f283b7106614fc2f3836b0eea214a0a4c299062e0edc19e87c0826704cc58188b082831654289413382922bf40a08aff04422c04372898d00ce262c58585950a26263c2f0809f026627944ef828911e207444d481be8443262c099828906460f2c0098b0903972bec14c82ec82932bf40a0806715fe262c5858595131e027c0a481fb0a26083c0998b0913ca))))) (q (q (q (ReplayFast.packedGroup 6 0x11a218fc31508990b7e37282de85d738dc15742df8f9a14f216ecad3102d08966528d2b0fe906e65628224820b1b944a98b0510162a342f288210b1a0dac08281b90416144c45388a501de11a43d58b1715361d5216bc20904150b06030820484bb16bc389825c832b16f406e8194833f2be42d58d1707c220bc09b819f1b050aa628b83350a310a2e02b83048507390c3fc826c84f7159c1e440e99b2203a46c7426d88221f22130c21d04520a3c144820884bb1c1c260425595fe10dc6bc87b31b061bb46b1858a83b73afc46281da849f38bc3b683ff0a31091e584820304f5019e3838066847b09fc234422592ae11b205bc4d9016e0f82110c0a90aea13ec35b880c8387148447541a38d8e3d843d3419185ba137a019c3890065062e57f86e50b1e1d4c186416b8656062c2f3854b0385056e6b1881082a308ac118825a82971eac3e3874f097104067b087ac81f7179440b40d9800e00b42e581010dca2564584819d109a205c2f280d908761ec403288c701f622c458188c9118605442f2842709ea23a457c814b0a4a15743344151960a02441b2817d0ed2096c224829904aa05441d6816b07b9040657f80fb81f6001c01688c512da12ac58483910876172c3d8806506460a2c0fd844901e6087440b82c3106621344ac841f119217940ad8555160a239c0c883dc81f722c458140eb916203aa07bc83305bd03ae016800701f62bdc4b880eb005a08845828013095603ec00385cb15ee25c42aa895916120e4442088170202179446488e70a8d03ae57f86e51566231c205859710ee100c0d182c1118627c43b480f701d61c3c2d381af126e219a07dc02d000e03ec016806505420c9458440fb95fe1b9455988c7032e15744ac8b0908760e4410e841b109a179407d80d909ea082a110c41f160500b6458802c83bf01940be81d683b73d842af419f8e0a1eca05dc0bb049d040606c8bad020103c669980f0832f2bfc559853e832b038412e418580ca05f40ed4033960e2acc01982c2805f0c04220888a805b001c3d885cb161200b456984a901ee2114395849b099e2c2c462402d918e25645838007063e2c1401786e515662104016855d0a7e0c240e082830712144c16180338d160aaa016cb05118618f4420800716121b945838ab312b22c0c0328033044200b2019c1c100660614144840f095e1f0c0ca888f0d7a0a0c34582c2832b1b9416f85b9054206520c2c95910820704464896d0dca1ec444e85e708ae04941ee403392b22c1442081c1030a0a245828b07104a00cc180819e80672c142e588c30c7a23244b680070f621b940328545007a105c0d4826d08d200cc3b482a105d6096a0c2c8c910821b944ac889f01b202440c2419582fa096a092c8f50af1040608086c881f72c144ac80d90416201c130820881b304043d1402f960e0c7c58288c51ec2045c7808f351d7e3a547408f130f62019457f802f0dde04f404f878f0e5a0bb42d58e2f08220b0c112853b0a6e34ac7218af7194a0a841e681951a661f44092402f9af62bfc583831f160a23147b08b0b1e6a2c2475f8e811606104421c8843104a21044b688c9158a230c31e8d2b001603ec1108197060210d421f840f1116214444e889111260c54248849306ba0aa406c84e7005d065e695800b15fe2c144628f6116163cd44ac8ebf00ca12bc01e84db03c6077c68b824d047208f207dc31f15fe2c1c58288c31a56002c31e8439158a231458588c912da210441288430822001c6bd8f611e023cd44ac8ebf1d0200b472180fb06021054445889111260c541ae84e7030a0a240cb802f1d56114c47c8a07048d08f616784d909ca00ba110cb05160e231458588c91082209421c8b0912b2001c43f8873044a18141618513042619dc16b8451078208f411089b1136621a21e0c4b5140a146c04482de832f22444208b05118a2c2c33f83c10c7a25642e587b109b6147c0cb846908661a621e0c3b106de2a1425a402f9c8638bc69585ab15fe2c1c58281171e023a547898d17049a0b3c08a812509da369412b81f9005e127c1e08284886707e4017849e830b1ec444e889f077208bc33e85730b8903ee7178aff160e23147b08b0b022e3cd44ac8ebf1d2a3c4c03284af007a105c26d81a903c6077c68b824d04720b3c2198124805b2c1421c8ac51082210c00387b116122c1c4ac806510fe21cc220822504520b0c289820910c621a433b82d701f6171416f82a1030a1bdc50089b30059146e5628acb12b2172c08544db8f621b6c28f8502895f01940f3803c894b022442c448d81ae03742a344339b4a07e4136431f96122c0c5838007083e2bfc3728ab30096157429f8433104a21044b683091116230447a8427063d10ce5848959088201042ab828f0bca2be4426853909ea1a9a20fcb09118a0e5e46486fa872735ec2574373879a045414285ab15f234541cb8392824b045428e87d5024900ce5838b05006603cc28985e915661f9c15583010d121da411483730c0d09b6149802f04d90f06646827686e71ff403442eb960e2acc11886bd047a14542dc42858f6613aa112c8730505001e00386f10dde187c3c084a8832b2c1c4128eab029a114c47c81e3140e076c18c87f2800f001c569843882e32574448886281ff10ec2d2400788223a546958581079a34cc07884dd0016) (q (ReplayFast.packedGroup 6 0x2f45848f350b5606e475f8e43082225b44588841104a2454188888112363a042a183a9194a1fd43d9841f05ce13cc054804b03720c5457f8ab30dca273c4f584c7007223ec274404b9c5e0d740458e37055e3a243f1804b01d7109c20d408b87da01dc09b8da4803f0364695800b017e345c167824d09b2139405e8b091e6a2b345858ad3160e3c541c8843b11c606744208e2f1e02007c219817b09560c6c6d2808b104e0b8c0758191160622c2075ce2f1a2e0b3c1268f6116163afc721841112da22c4279816511123a0403b84df112a02a471b8031055e00f405b8e8903c60d7411d8504803f036457f8491161202f45838aff0dca05d421d801f0f561d3c1b2817d0cc6079c0a5822f0bd5007e695800b017e345c167824d09b2139405e8acd16162c245698b071c5e0acc276819d01d60bd41c8864b07de36943ea84f1003e2bfc372817511c63c0440b842b08763c5479a8f61159606e475f819f054e0a440ad8b0b160e2bfc15d415b86ca05f43318e9506f622c4740815b01523a843df81e30471067e5858b09160e018c57f843b04b605f41b282ba82b73a040ad857481d722c474080bd159a2c245698b07017e345c167824d09b2036457f8b95122a067c3cc8da51a56002c71784111c86007c0ba82230dca10dc4718f0108763c5479a8f61159616ac0dc8ebf01d60a4417281cd039e1d3c0a5836502fa198c0f182390c121934652823b058d03ae4588e81017a2b345858b0915a62c1c05f8d17059e093426c82b301b22bfc5ca8915033e1e646d287d506ba38bc72187331a56002c27284ed082213cc054801f02ea088c21b88e31e02205c2158423108203ec21d8f151e6a3d8456585ab03723afc1f382810472078407581cd039e052c304864d194a08ec16342e591623a0405e8acd16162c245698b07017e345c167824d09b20acc06c8aff172a24540cf87991b4a1f541ae8e2f1c861ccc695800b09ca13b420884f30152007c372817511c63c0440b842b0846210407d843b1e6a2b2c0dc82e512da2c2c583884101f606e43a98751065223dc00180ea85cb0d940be866303c608e407542c787921fb2075cebf09f61adc4588b031c5e2c2c58383911e2a3d840758e3700ee0c8c08084810c1a0edc33640d9959a2c2c56980d8833f05d40cf8aff0dca0a6423487b0833f2c2405e8b0702ea088c57f86e515a6238c7808acd087602fc1268f35159634ac1f3819f0f561d3c0a582e4833f0b1c0058d17059e13642728e2f056613b42088e4309e622c474080a915fe10dc6bc80bd16162c1c42080fb1ec206e409b819f00ee121c71b80ea86f718341db866d06f50b962f5822e858f2bfc37284690f610a065848b0708762b345858ad302ea2bfc3728acb0372198c0be83650575088e57f86e5161210ec5ca81e704462b4c5668b0b159606e415d422386ca05f40ef8663122905d6695800b017e345c167824d09b2139405e8acd16162c245698b071c5e0acc2768aff086e35e44718f01108203ec0ce843b1e2a3cd47b08acb0b5606e413f878d0f9a1f1c1ea8da515ee32943ea83e70fea13c43d983ed1c6e14341d180eb057e0bd41e3866500fa00941f881599ec23afc6b1858b07ee118c74088b081d73c5475f8e43055e22c472585190abe16b430683b704762c5c067895107b902fe11181590502056411188c3172a02f45668b0b15a603ac05f872b0cfe1ebc13f8787058e05d40f386ce82eb2c2422081d9062e009c0be817500c22bdc26582e50422081448542c78f0e230c5ca8acd16162b4c07580bf0e5619fc3d78acb037225b4420831104be1b3a140c8c3172a02f45668b0b15a603ac05f872b0f5e10cc23486ad0585097e18a819306de2a141dc415984462e545668b0b15a603ac05f8aff02b20b0a11ec96d108210ba111ca2f017a2c245668b0b15a62c1c1c8843b102e067442081b104462c1c3728aff11fa2322111c2230d761abc3568787103e2c0c11e817b095600f412f82c6847b2b4c5668b0b102e06c45848841087628bc56581b915fe11b4331817d06ca0a04432880103ea231a111c0bd15a62b345858b07102e06c4584843b0f5e088c315823d0c51088e583867f0f5e1b3c584843b017a2b4c5668b0b102e06c457f846d0cc605f456581b9097228bc5848ad3017a2b3458588410d7e10ec40b81b115fe11b4331817d15962e540dc827f03260c1403280bf05861b3457f893710c60efc1e1836f134626a454e84af11f6088a25cc3650575097e045825e83af075c18b817d04fe0e52257caff153a1be201bc06305ee00da24fc8950b2a22220c8cb0b16122c1c1c8821b0c96064224dcaf90a5a1592058cb090c9e02c408d890b02fa027402c88ef07290bb657c852d0a8102f657c87af0cfe02f417686ad0585124657b8971048111b657b897104820b7c06c43ef899e203a1d4cab30dca1f342cb83ef0a420ea4454444d918e176421ac8c311a5090657b85d904810e5e21c88b115a60e5c5814237960e00b411b441f95fe35e421b8534881f1044721873310563c5458283cf1e063d8471b82af0552157c2148e950959102e2f2841a8793041c3d98d2b0fe90f0621084350835025e58282cb012e0eea024c819111e01221b5c00b09ca358c15a435d9c5e390c20887e8866b07d428f85290bfe20fc19843258a3e) (ReplayFast.packedGroup 6 0x5ac119cf2d039b073416a422184420fe208cc16b05aa3a5408c422387d200720e6c3f9003904662c1869d003900ae015811881273c0c58281cd0b620fe400e82d50126142c0e783cf1e2508867968f070399087e721841109e50866037820a83d33aa4755823906a20d240f4421195f2114c05e853281473acc05141e185d214220ebc2e91e3d073e3488508839b1a4478f41c39d463ae20cfcea109f906467508eb8831b0f94273400b8016139a0bac3e509c905ae7b084d082cb3d8426b401d9ec200720aec49502d5056e566836c82af00f40eb415196b2091a098c1070261052e1c2871a827f1ef4281406f80de2be209bc4691601048e17b8054820b0e6c582402995f205342968af9160a0df47548eab06a6053411c8923055a035c014833102ba17941ab40ff9ec22bfc21b8d7907ca139c26c82b309da13cc05484ad0f921ccc20f8d631ad903ae2d181c281b338bc20740299d523aac229892b005102fe12187d0817b114c368859e816338bc17540af9a561fd204dc311015e222a04cc573045d022e57f8ab3032e23ca035c44102ae114411a405f89f61adc78a8100800b210400284a8809717642ed80988067147c2b48836803f19ec46840158dca231c2e485868013129c1538008800b22c45668b0b161202f469580bf1a2e036400f8117000a005456984331b4a2bdc4b88241049a16ac65187f507260b3c08a87b309d6147409d804b10ea38bc71b850d074600cc1c88f13096e3c047b08f35022e3a5402f4033959a2c2c5848ad3096e3c0479a8f6108b6181401984ab1e263a54458805f9c5e2bdc4b88ebf1d0215d475087bf1d56053447d863108a9012e06c8af712e209046bd8b091e6a2b345858ad3159616ac0dc8ebf1c8610444588841104a1fe47408543063e20ac3e48d911c5e38dc1578e8900960e14075404b9d4613fc45086c705f23d847808691071e358c358858b11ae10c200ac0bd15a62b345858005161200542fc804b073a129458188b0802b02f45698acd161600142198da5017e345c167824d002a04543ea851d0542007c06c8b091e6a3d8475f896d1162210441283111d02150c44a83e7029a017c1c883851d2a095a02fc2a1161225b442088250a860f9c1888895029a223c3408e811a2e0b3c126851d0822390c2798b03110204543ea8d7b022e3cd45668f6116162b4c10e841b11ea38bc2138f0100be00c4035832105f6137c04d406b913a358c6b68d83068638dc15782211e26236c00989e90c5223f40f3848d15a622740dc8acb108225b41888315112a209448d823d00d61dd43c081b915960c54569889d098615ca035c06b0ce21eac09f822e80bf3a0468b82cf049a10447218f611d2a12ea025cb090882242c04488b11605005600280bd159a2c2c58480150882018c2fc81510a8a00cc1ce84a5160622c200ac01f15661b9400282a101b202f45848acd16162b2c0dc896d1162210441283111606150c44a888f01120054025820500ba00f412d81e702fa1f0c2dc404b92da03645848841104a150c4588b0315a62b3402587c3067a198c10f82310645012e5848ad312da036442088250a86106c213888111ea06e45658311002a0c544478891112a2acc3728b95047a16e40be868b13b6273433182c300d2079c42a88c9046622743bd843d00d604fc24b403395a62b34458818c802b0c54448889515661b943ba87c706de0ec4542806b0cfa097c3e1400581b22bfc2488acd16162c245698d2b172a2b2c7b080bf049a036400f804b08822bfc55986e500c6062c002839f11e203fc695800b017e345c167824d09b213941598acd161602f45ca8acb15a63d8406c801f009638bc2768b0900be001400a83ef1b4a1f5427880b11e26110457f8ab300c6062c25b8f01022e3cd42d5827f0f9a0f9c013807b194a08e40f387f50f861ecc247808b1c6e1434415803281ff065c42080ef92b20f72019cf611d7e22c4740826d1d2a1eea002c8411a5602fc1268acd161602f45ca8acb15a63d8406c801f00962c2402f80ff073a0fbc57f86e5040a00140cb828901621104559806303161b943d88959090611240e080ef006503fe0588f13017a2c246958b9515962b4c5668b0b1ec202fc12680d9003e012c2208aff1566018c0c5805f0016345c16784d909ca0acc71784ed096e3c0437284371af2045c79a85ab0372116c20d890b05ea08441f78da50faa13c40028197020a3a040548d631ada022c71b850d02b21fd465281230be617bc24140058186084405e8b091a562e545658ad3159a2c2c7b080bf049a036400f804b08822bfc55980630316230c13f87870f9a0f9c013807b06ce079c03e81f50f8600140a540b1817a2c246958b9515962b4c5668b0b1ec202fc12680d9003e012c2208aff1566018c0c584b70dca06e400980fb041221040588213057e065c105819715fe25b44128309111a28e44f583650b0a2544161886301de148a058cad3159a2c2c05e8d2b172a2b2c7b080bf049a036400f804b11622c0c0dc8b0900be2c2c17d83c7102e10ac2118391108206742208aff1566018c0c586e512da209418580b116160e4413f87cd023603fc02c81648163065c184888d147227ac1b2866b0b0a02c410c82a7052204da0a5c523041504de24085610331012e57f8d17059e1364159800b09ca))) (q (ReplayFast.packedGroup 6 0x1e34032808b062101765848b0b000a2c141c28f350012003400b8b03092a20944b68841011e003c1eb835308220d8c0398f13194a2bdc75f87af1d023c0c03f8b0b000a2c141c2829911da0174015407f9d2a019e7178aff086e0f346bc818d1c862c2c6d282e31a5613cc05484f90d6e141c0b582d5003a0fe479687470d8e160c1ae80f1016d00562cc8162801f14b444a841511ea11ba006c005160a2c2c5848b0306c6125400682c90cea10e47178005160a2c2c584838510822bfc0048ab30dca01cc789896d194a0f3457b8ebf160612543d78e81158a2b2c79a8039084e345408380b706ba003c14c878d0056065c2ae80650479003e58284271a2a041c74a841115fe10dc1e68d79031a2acc4b688251c863a045818f031b4a0b8c69584f301521fd40cf86b700de3a241578e37018609541a688ad04b900360028b0b161200245828b03070a2bdc3d7800d053223b402e802b0871003657f80151d0232941e68005161238bc6d28d2b00e63afc006800f1ac6032415987d506ba3a5403f400d961200146958da51c5e01cc65283cd1d7e3a04033800d1ac6032415987d506ba3a5403f406795ee1994695800516162c245828b0306c632941e68e8103a6019c04082cb06ba13040b180b681033a04721841115fe10dc65283cd1af206340028b0900122c147178da505c613cc05480731d7e3c0c74a819f0d6e019c16680810bca0f6a040cacb158a3cd4585838510822bfc3728f1312da2094460888b0116224444987c70eae050c283811880df3c0c5828e9d03861b1c04987471e0e142c359816b1d560b54496801d07c60fa201ccaff0dca2094460806f15fe2acc41288c10776020401c87a103121cd2037c08b111500ae0028b050f52210457f8ab30dca25b441287990f1a065c045802f1116026c20d807b062e23d40be842700de00aa04ec5dd0869021637382c280ff2bfc21b8ca51af2369479a8b0516160e144208b0306c625b403f8d15084e106c11b407f9d02390c20883cd031a0b8c27980a9020e1fd403f406795ee01741078005160a2c2c584838516060024039849500ce1ab41614067841e2b2c5628aff000a2c144208ab30dca25b441287af026e09fc46388c3058619cc3458039084e179424e849f0a02102418b818b0b5207c4033403995fe2acc41288c10776222c2588a13007101fe781819f0d6e0292039c8c9161602742558af7160602245848005160a0e140398009092a0fec0fd81fd10a219ec0bd82a112da209442088c701362464419807f03a6019410a8001065a0c2428f81f513ba162203fc17b054210ec5828615123218a415681d307b20af404282c905b201fa04ec09d1191036600e80b4813b2bfc5848b0b013a2b4c2678014813b00145828ca5079a2c2c5848af715fe2c0c0048841022613642e184111e6a10dc6bc818d15661b9421d896d104a390c1c28ebf092a1ebc7408f0306c604bc471844b102e0f0420683e10796129c74a8e2f06ba1094096848705ce087c415819f0d6e03643d4829901362254045888f0f1a1e243c5804f0432256c164809c81b32bdc5818e811e063694331808d0b061b1c0498f070d663a7474482af1c6e0fb46b18d6c818734ac3fa825512b213d413440a596163a045818f0302ce358c71b82af1d123a740e186c701263c1c359887d1d523aac20e834d037e1012004c0090d5a1abc161408d8b42000c0f4407182d60732014c01d05a900264648b0b000a2c140048b0716122c0c1c2807307f607ec24a885106b5002600488c880373cd406c8b0680132bfc3728b09160e10ec57b8b0b000a2c141c287af1606002400b8023004a00a4031801b12b601c416682c900aa04dc13f864f0cca01f40c3845103a62b4c41d8037093201142ef8861108a1402038caf700c6049c3728b09000a2c145818b0b092a1ebc43885e300aa04dc13f885d023d006e57b8b031616125400d8071018616441648186805300145828b0b001238bc1a98f35194a0f3457f8b09160e3afc7408e431082104408980ff15a6133c00a4009994a2bfc3728005160a2c1c57b8b0b16122c0c3d780a51a2a00a400482c90596130402a808d000a2c141e6810709b22c1c2e18d7915fe10dc0c68b0916062c2c71784ed1e6a0f3c78a83851d023c0c56983630c9623b41f081671b4a13c471b8d2b015214343fa8158811b2bfc00a405596160e14267864b11d900260028b0516061ebc5858b0915ee2c1c57f86e5092a00a402a808d06760d640048ad3099e005202ac5e30dca2c2c0028b05070a12540c384cf0b2204dc15f845103a600dc02a80450221002657b80c3001a178c5858b05070a12541b1844b001223b402c813704fe047c09581290b6e0c9a0c3cb0b070a0d8c1e3864b04a60afc09b40298822390c0028ca5079a2c0c3d78b0b16122bdc5838aff0dca029468a81071e6a3afc7178439160e2c0c7408ac515962b4c07f8211000600a2052c43b160a0e1424a88e3014a1c442678661026d044e0838d15084e0b7425440ff9d2a03fa05fc67308e501b60838599017d006e57b80631606023c093801b00da044c08f409d8cea0cec11f842d00861c3c04e858f030e0194194421988760a64271805d031616a410c830484873c1c0494113822608e613f813682230ab408841a389f2160c35b81a2846b) (q (ReplayFast.packedGroup 6 0xbfc07782b1098d00d657f859715660f0c042402b85c200aa014c1650051005e72180b11e2a2c1c74a84bd0b061b1c1788e891d3a005a019c97b0bae14ec1c3401f8e8e045c00f4003800622c2011c7510909005e00786b31e0217ec1e7801e800b05ac35980168007231458480011602133c0018af7018e15fc1018299060e1144220826b0a9e0544230847b006e048c06f80db01ca0cec19f811f029202ac4274003994a000457b803b1a2a041c5848b01018e133c2bf81831d020f3426c821707c20a0c14e813b01523a540cf8035104a0a644b68005160a0e144208f0303f6060479a8e2f1c6e0abc7448e9d03860b8400188f5082a3afc0198044800700147818ca500022bdc01d8d15020e2c2458080c7099e15fc0c18e81079a136410b83e105060a7409d80a91d2a067c14c8b05006a38bc71b82af1d123a740e182e1070a0f0479a8b03108212540c081fb04d62be401c8ea91d560d4c0118033125a0d3421f80d700060c0c11e81f7059a019403c40458d8e1acc004403985de002475f86b280672bfc5598eab08a623ec07c4005806a00045808af70532031c584826b00762be451784cf0afe21040198f35194a345408381831d020f3426c821707c20a0c14e813b01523a540cf818115fe045c21b8d7903f6358c6d38e2f1d7e38dc1578e891d3a070c00286c705e207840b58333003a0fe479681d71e0e3c044ac8553012226d413c4035994a000457b803b1a2a041c1e684d916022c242678217018e15fc1f0829d030604ec1018299060e2c1c79a83c71c5e3afc2078e8100022c0458484cf15ee031c2bf820305320c1c58383c7194a00ec68a8107030638bc71b82af1d120f3426c821707c20a0c75f8f35053a04ec054818115fe10dc6bc8d6300663c545838da716023a540cf8e9d0386001436385fb05e2142c007816b1e020ccc1e782228067345465280ae80573a7420e802a801f3a5478a8e9d03861b1c3a3850b001e01c2015cf15160e09f43a3850b02d60b5400e83f91e5a3cbc7928f270b5a3c641f98f0711ee028a012c49b0fb9008e7548eab06920d44138402181ce038c46783da803f141c11a40178bf608ca007cf15160e3cb47978f251e4e16b478c83f302ed00267818242800b3a0458186b310fa3aa47558353083a0d340df886a800322c40028b0500022c240a54001918a21042548b0b000200145828af91612109c4b68ad305ba210420d82368003231400085d916122c2c0048ad3099e231c4618032801300245848005160a2c0c37d88c880132c24004844100022c2c0028b05070a2c0c3d78aff0dca1f3416f864b051e0bd446488c7118623b41924009800215a45858005160a2c241c28b03092a00244648b0b0eca2144267844c80132c2c5828b03092a232457f8b0b05be1f34372884112e22c141c286110a4203ac05388f50a71000657b800900c62c242208b0b000a2c145818495001e022415080170002023c418846b0096031446488c71186147c41b8847009e113c2c9861a8003232400f86f10dde07ec0028b0516061ebc5858b0915ee00240078089070a12543b283b303fe13142518af70542018c2208b03089e01ec013825b08a208b441d811b06be07940108001058a0cd2010c66500422bdc150819b012e00d200fc8c9000a2c145818b0b092a2c24004844115ee018c00782a1070a1d94267801f0a8a096c11881fe803f369426284c90112005c74a8ca5079a3afc7408f031a5620cc227807b004e0dac789845110763cd403584191a2a38bc2108107044a0b8c04681150faa13c405484f90d6e008400082c505fa13040fb839303da15d42c186c70e8e142c0b580b5003a0fe4796831306be02842ee88c7003d00862288b03160a19940e9803700a601140fb82cb0d0602b41a58345076a16dc0af81ef0789005e1c285f902b5003e57f86e515ee1ebc01c800f04fe0a6409b867b0d5a0b0a007c8c915fe003c01c8b0b161200243728af7024e0094011801700c611040028b05070a2c0c24a8021099e00ac00082c910e2047c2ee801f118d00ae57f86e50cf61ebc46388c30586147c10985c700fa074c228808280432bdc0318441161600145828385051e00ac17a802080732bfc3728af70f5e00e413f8299026e1ab435782c280732c2c0028b0516120e140048ad308820a3c17a800f15ee018c5818021119200ae220856f06c500860128023002e2bdc2e68376801f232457f86e515ee1ebc007827f053204dc35686af0585003e57f86e500122c245858005160a0e14015800f099e19ec01c8af7004e07c422083ab0042018c3d788c7013a0a1c18588c3058620ec28f80be80732c24585800f098a132457b800900c611040028b05070a2c0c24a87af00f6009c0fb82cb0d0602b41a58345068e0eec1da85b70bca057c0f788c71186147c239400f80122c0c5848005160a0d8c57b806308822c2c1c2800e805700245818b09000a2c14569836315ee018c2208b0b070a003e147830b0236016412d807506ed00265848009000a2c141cb400980122322006c7d506b900260048ad30871002621c8009000a2c14006801716062c2c24a8b09070a20944b68841011e003c1eb835308220d8c57f86e500e63c4c6528af71d7e1ebc7408f03158a2b2c79a805d059219d41a0834f00723a5423f80670056) (ReplayFast.packedGroup 6 0x38bc57f8437191a13546bc818d05c613cc05480c905661f541ae80671e022c1402c8afb1a560fb402580b107ee3a244358069005502060d4802680ff1adc03ece89003e01a4363407b8ab21e6a03ccaf90c7a15b41d040758a56156c2a688e480e715b41c14071960e1fdc24a8f01001d01be24588b280d70f2c33140698fd6070a033ce95033d01562c182ef00a9017e5838a070eb1017657f88c30165016657b8637194632346b6806d15f5001624586c709f60bc42838004803b2c1c08b8f131c5e0ffc2ea824f033e068c35b8429003a007a02ac2e1003d0076740801c80a72564420886080973234651803b01a901162778338808703240ba403f9e263c0c154819f03461adc7898b071d520d4c214859d00dd00ee6468132806718941d140159e0e075c019801502d63c5416a81170445007e5838f13003d00de4058a2f109100ce0e7850b022e3c52017c4dd0cb100960f182990515007674486c71d3a064200ac4fb0d661adc783850b1e323cbc038400b881e2c1a001c015017100060008b01000607e43208b088007002c00e800308862bfa005c8c9004a000c00e800b00022c04584803715fe230c55985970882133c4b88273007600cc12c869b0f3a0334065838702fa08140ef804112160694244402595f2000c00e800b00022c04584803715fe230c5598597099e010c5828a2f0cfe00942e985d70076184c28986b504261a2c37382090f3a159c10182490936244416083d0804b010c582802f127e2be433f8a2f000600740008b01161200dc57f88c31566165c2678971004a1a6c3ce827f05321a2434580fd118e24dc1618793052e03b423888070806082c386818f13ae278423c402f95f219fc5178003003a002c0008b0116062c2401b8aff11862acc2cb8441099e25c4012869b0f3a09fc14c838702fa1a2c0ef88c7118a0b0c3c9820f01da11c423b809503d607cc06581a70d9601044858493005e1222019cb09099e08041018911073a00fa012caf90cfe28bc00e8001161200dc57f8ab30006165c00584411602133c0fd8201040624442288289073a081413082a500c2055c0198af90cfe28bc57f800116020a6418785fd004900ce01986210c7e009635a802480870004584800b08822c042678b03051e0bd402a88c480672bfc2cb8971006500ee57f85dd0c2618843458394807312541c6403381fa2c1457f8ab30b2e14442018389103601a40d7870e803b0004580801d099e2c22010c7cb0fae2c5a00ec8b1003a00040198021119100ce57f8641161100be200816d02c100860018597160600744b8800b160e111c0008b010d360a4c584819d102e0e4417a88ef0f3a05f401082590efa17742448387034a077a010c01d00060004580869b0526165c5818b0716120e44477879d0532205c2f28021160a0eb413f897115f219fc01788c300661ba416186df02a615f42b3403585e600a2017cb05100e068423381bb0e1d008600e8b03160e0dfc24a8465118900760058b0700022c041008203078d006e11d814d05a1002e001800116022c24267803715fe006c2cb8ab30072000c0008b09006e2bfc00d88c5156625ec2cb8825121a110c58188c91602133c0fd80f9005e0004584803715fe006c00184431d0234ac5808d63056a0acc21b8d790016369c3ea82e7043e02a42cb8ab303f603e4462897b104a243446484cf1c863a5408b80210b5600ec65183cd02c6060c25e819f016221040868e8908a6010c74e859b05de0bc400e8ebf0d6500860008b09006e2bfc00d81170006110c7408d2b1602358c15a82b3086e35e40058da70faa0b9c10f80a90b2e2acc0fd80f9118a25ec412890d1192133c74a8d1506ba2104086819f08a6010c2c1803500022c2401b8aff0036000c22181fb108225ec0868af9145e19fc58188c90d6a05740104035861e328c083818301623a2474e82ef05e2007475f86b2805f2c141c28841092a04340218675059a0b24476820f006a0b0c017870b0dce106c51d8a390ace111448f892680731a6c3ce80330d160b0a00ecb031e6a078401c816b0cea0b5424a801d1e02088201ccf3503c205ac16a801d07f23cb42fd81d71e263c1c40b83af1e0100de58081f90c81006e0018597086e00045808b09099e2c1c2088e2f072210ec40b8f3512f6390c6d38d791d7e006c2d5803b11c6108c2158ca3160a3c041e6818d05c613cc01c8e4300022c0458484cf160e10447178da7086e35e400d803b19460f340c682e309e6238c7808b051d7e3cd474a8d6301920acc3ea8733105622c44628e8106ba067c35b800f1d1202c401b81828073096434d85dd116209fc14d838701fa2c0c7408d2b00ca23bc054816302ae13640f1808d118a0acc11d800d00bd00de000803b19460f342d58d2b02c5006e75f8d79086e00045808b09099e2c1c2088e2f102e17947218da715f23454167818d05c613cc45888c511922c0c6b180c905661f5400d88b1160600045808b09099e2c1c1c888c91186231457c80030b2e205c2f2897b0cfe00e40008b011612133c58383911192000c2cb88170bca067442681fb006d00e634d83ad112e0d8c13f829900661e7416186e902aa054c3428139036a00e200dcb0500360d8c24a8183020e328c010830e807315f4105403795f219fc3de85390a5e0f0c25f83b90ae6)))) (q (q (ReplayFast.packedGroup 6 0x206c403828915661af439f868b05861c9c0db870e80a335ec1428d8309e202a46b1858b0dda15d474a81a2809323c410e884d00ea082c403820903a2263c1614039847a21044b688250212051c0a286490c8e1fec24b401f960e2bfc5598959160a2e545658ac502162bec0168049160a1ec458388c7172a256400f82890a2621044788527002d007e5838aff15662bec5848441008200e457f8afb160a2c1c5598b0912b2082c00f86bd109a1a2c16185270905012611e884112da209408481470ea6192432384e9092d005e0d5801680832bfc37281950ea6163c57b8063061900e657f88c70dca25645828b9515962b1408587b100ea040c04f867706ce1a2c25a87870e2a0d9201bcafd0022013c5668b0909a62c141b4821b15fe2bec4ac819d109a03ec22b83dc8057033c07083708043065445b401f88820982006c7991e6a369400681a28023013c0088a5e803b232c57f40178cba156c1054011809e134c584801d00220d8c4644011802e004457c8afd009e134c58185510b8216d457d401d95fa25640088af90a5e1ef400b8da71c5e323426a8d15017213640ba82e316122c0402784d3160a3c04517867f15f634ac0a784751e6a0a4c13b857b0aa21a642038b031d020bb410d863b160e3c4c1c48e95003a034c0688ebf040a014c191880710ae082c3d982b1067a104c01387d506ba13c441280a90e32068c18c8057029900765828d15191a34ac13b8af90a5e3cd45178f011b4e38bc26a80b909b205d417184d315ee328c31b813108261f5427880a900a6201c42b8ebf05b638dc6b1850d06aa007200bcb09002e013c269872e802f369c7178c8d09aa004468a80b909b205d41718afd05661f542788af90a5e1ef45848b01009e134c5828f01145e19fc57d8d2b08ea09dc79a801712b200842bf82991d7e170406980d10aa2101c34c82051d020bb442080a90356082c42b833d0f66009c1f6835d016223240338e8908ca1adc034832b00e21b1c2a38013003d008657e895900222be429787bd00e62c245828017009e3cd468a8c8d1a5609dc57d8a2f1e02369c71784d5017213640ba82e305661f542788d7915fe134c57b8ca30b7e0fd42cb8131080e3a041f680a91c6e15d4033802b0722210447781ab0db6008442b83eb0eda3a240348ebf11920b84038402b80222be45828da71c5e323426a8d15017213640ba82e315fa0acc3ea84f115ee0fd474080a91a5609dc651813107da15d40338e370b7e220c4ac87bd080e2bfc297804f1e6a28bc7808d7909a62c1c75f86b7003e1b1c0348e8908be0fac2d7885704ca012200bc03716050046008802b009e134c00b803915f5005e58188b080232bec008804f09a62c0401587df01a62c24068820515fa2c1402083230db2128c354821b160e045c74a8f131e6a15ec78086b512b2210403a8b010fbe034c06882051d7e0a546d38e2f191a13546b1804305c6032413782751a56005c0018e4309c222c427987d51d0202a41ae81a305a6053447088bc80832c0c4584017804e17e4028401195f6369c6468b090056358c57e8b01009e134c36c8b050afe0a6406980d11d7e081400888b11d0238bc26a804305c6032415987d509e202a479a8f01160a34ac0018d6d07da15d403386b7003e1b1c0348e89016202040204011809e134c57e8b01161200ac36c8aff010615fc06980d1040a0c8c75f82991e6a369c7178c8d09aa358c02182e301920acc3ea84f104de10ec40b84a1094e3a540cc81bd035206cc35482d31a2e004405c89111ada390c1f688b10e663a0441584f9002e0f2c0ec405183520a7a015cb09009e134c3978afb1612013c2698b0515fa0da4015821b1e022bdc31b8ca31b4e38bc64684d50b5601b426c81751ac60b8c02c84e10faa13c479a805115fa013c5848af70056134c582836904363cd46d38e2f191a1354651863700da13640ba82e31ac613843ea84f10b563a5478085bf11063afc02c8b07022e3c4c57b8637194638bc6468d2b10ea00ec0a680bb1c6e14341d1801d03460d54046857480a3390c20887331a5620ac01d80bb1c6e02c415480671d7e22c435b8e8100f900ae74a8af71e022c1431b8ca31b4e013c2698afd1c5e323426a8aff1af210dc4638597031a0b8c01588c315662bec69585ab00da00ec04984d90f660acc1f687d51c6e13c428683a300423cd475f801c80572bec74a8afd15ee18dc6d3804f09a63cd40158b0515fa0da45848b07009e134c1c883230942129c028881703320b4c79a8da71c5e2bfc21b8c8d09aa35e40c682e319462bdc31b806d09b20acc3ea84f108763c5474a89711e0216fc44189591d7e22c47408d630152016427c83ed0d6e15d40808f251e4e16b411d8a23077a01ec13f805a8057358c01588b11d01008657f8b050b7e220c4ac801301f6210410485670dce07d429380c110c618bc31a831d0a8e1f0c0b48a851512071c010839480ff019c03f4093807610dc57b86371946369c64683f71ac6035201ccb010532098c40a80d3119200e2046c08d1d01023e5838ab3100e1af40e8868b058502361fa8d16809f10e402740559e02015458240899d2a068a042caff156603e40a0805e809f2c0402784cf1611013e420895906f22bdc02785c10e39020e35a8b030aee1d6c45c80f50dd205fa015ce430822) (q (ReplayFast.packedGroup 6 0x358c6d381fb09aa2bec69588e300062c1c7898183104a2acc28780b10a86131c36f8e890b020614034838b01aa078c1fb87a510d60012004c8b110823a0400488c5002a369c57e800d1602009c0fc8c8d09aa358c06482b30faa0d7479a8b09160a3c042088e431c5e010c17184f30e6620ac1848b5909ee00f403b839101623afc01d4009918a00542088e431b4e38bc64684d5160200340138d6300860b8c2798afd03f2032415987d50e6620ac582835d1e022bfc21b8d7916b207ec067803308a61ef457c8d1700ee02c4744800910d600bc1fb40099e6a3afc004402f991a00ba004c0690d8e019c170848b00de002201ec95912da03bc0e08124806715cc329402f95f634ac027402796162312010c84101dd006642084f6802b22c400c8b0880130054004401995fa00340fd805700322c040108af90a5e009c269838106b615b4356813c804f015c00c8021004e2c042e58959070a003457d8441051e213430284a90836005e57f8af90a5e2bf43d8800d03f6179427a80170ab6159c158816f0f0e0d92013c02100322c04582801195f214bc57e87b112b20044039863c8043006458080570042134c21c402180322c0402b8afd001a12dc5828021109a1814254802f00323cd402b8afb096e2c147808021109a00343028d631c5e0bd464684d51a56000c17b81671c6e2c042e58afd0f62256403a8aff08ae18ec6d284d902ea0b8c22e87d509e21434019803d1d7e3a0402280670d6e231c21b84a9159a35e42d581fb102e03ec0208b011a2e092c008851f0472009a020c2770b160fdc3b68e8900d21b1c0e780511e5a1d1c78a801300a60b5a01ece2f1d02369457d8c8d09aa34ac00184d908ba1f540228afd15fe231c21b8d7916021ec400681fb15ee012c4b887cd07ee090409b88c30eda1da407981db00ba3c52017cb0700a6007a010c05715f612dc7808b05003236947178c8d09aa34ac00184d902ea0b8c2d584411e6a3a0400682a3043a105c23e802100c600bc57d802100c62bf4220805705462c1c130800d0452006458084b7160a172c4ac8ab30a8a0104029820b1082156a017caff1af600bc150803d0faa358c12d824b036213c4106827700ee02a46c7858b1c6e15d475f83f70eda00ea010c05715f612dc58282a3160e2bf42208261043a0e74006847d00322c0401684171b4a38bc64684d51a56000c26c817505c6172c4ac8f351d022bdc6518637110625c401086810482014c05b8d7b040e21d426f84f11c6e15d46b1814d00c202a4033804b007a0fdc125876d056e3a242458e9500a9006602b800d16b2080c100845100b2006458283850a9e2bea00ccafd15f21ef40068201040611440fc8aff16b207ec517867f15f6116422082a302a22c1c0308ab304c2006457b859702ae03e436e820b0ace026200ccafb00c211040e581490d2e034c00c8251009a011a02cc0570732003402b81f915fe2c14100820308a22d6457d84410452016c1448391040a2c1c04780611566016457b82990d2e009c0d6841680b7015c0068afb16b20804101845108b5016657f8afd001a07ec2df88830b2e09ea02bcb0b118901460b583f900522b4c06c404b9a562bec57b86370095013e2d5808680773a0403f4011945e20041e9400d801a2c2c462400d809e134c008800d159a2c244588b0311920d8a01bc6e50ea21a241ba400d809e00445658ac5159a2c1457e8369006e19f43d884d315f6003419184b300762c1c016804900a2232457d8afd006e2c1400887b1009e2c24006803b160e0da42698acd064612cc0248441043a2134478802d15962b144ac867d113a041416185270dc6218c3c7831507710146420896d11920c4444e8315020a0ee4161878f0dc5012657d802d160e2bfc372853f010a1e1c371403b86d2134c56687b11612086c57f86e511920eb42f3400d991a135457d8d2b000613640ba8afd160a00440278b0915962b1456680370cfa16b478080d709a638bc1448391160e3c4c0168a07116212d47408a851d7e003475f8afd006e2c1433e82890022013c5848391160e281c25a88b11d022bec79a8acd1e02134c22080531d2a015c5838a0715f612cc02c8e2f15f62c1c02484b31186281c78989590b5a03a406b863700f220240a6803b00c60a8412d817d055500ee64684d515f634ac00184d902ea04542768d7b194600ec028837303a9016657b80630542096c0be82aa80af232419b400d9c861044420896d1192209418883370a860dbc25986330556017c0ee868715fe045430a8e95058613b40a686e309e602a4006405395f62bfc3728ab30f8614fc290833d04fe009c57b405195f6323426a8d2b000600ec57b863719460d846c186ed1ac6012a024cafb046208ac09a87c2806f004402784d3159a2c2401b804911920d8a024cb03116100e64ac87b10ae61d24161403795fa00444ac8b05009e2e545658ac5006e2c1c0858afb005a00e457e8b0500221ec40278b0915f6134c01b8b07172a2564220804915fa013c0088b0511862e544ac87b10ae604240a287490e5608ba024c049108200440278b0915f6323426a8d2b000613640ba8afd006e2c143d884d31d7e007c4ac8b95160e045c7898f011e6a2b34717807508a622c41058e81100e154c57c8d1710ea16ac13b82450f66104c2768051160e) (ReplayFast.packedGroup 5 0x2c1c78a800f079e3a540118af91a2a09dc0128f031e6a3afc45884391086002c7408ac504aa0d7469f8713017a068a012c02300220012011cb07001e238c57d400f800a172c00d8afb002a2c1c57e80050f622c143b08f01003a10447178aff086e323426a8d79031a34ac00184d908ba13b400680b709e2390c399882b1e6a3afc458884312b2231c74088c300ea0d7403386b7160a001457e81b91e023c5400a800d1d2a003c74480b100ee147c09f8173017a18ec0d1401d874a001200dc00516160e9200cca8d02f100260098391113a12d2002cf3515fa0034580802703f22bfc002875101ba035c00a84111c86369c7178c8d09aa358c02182e309e6032415987d50e6620ac21b8d7904022d640fd8afb1a56000c0c18e3701620aa400c8e2f002a390c6d38afd001a2c0401381f9191a13546b180c905661f543998afb1a56000c0c180b11c6e0aa45848f35000a037406b841100860b8c279882b16b207ec00482671d7e006c0cb8aff15661a244128afb003a0a3428a8a070f862a2454281e70046064c420827f00260c144ff8065038a0724338402380be00ec4d58f0080372c1447188c51d2a00fa004cb0116122bec002800d004e07e45ac81fb160e238c5828f011d7e0074004401995f2345429787bd0b5e19e4011827707722c0c740858b00ce3a241fb806910d6006c412819704ce3afc4ac884112da1b1c03783a705e2078400c827f06562be433c87bd0a5e2c2457d8391033a10ec40b85e508b205c419e819303b20c141e5806500620cb417d81c90572047200ccf130031006e57c852f1e6a2c1c78a88170bca3afc08786c700de3c9c17881e1003317ec79683f900522312004cf15000a16b471780151c86369c57e800d1602009c0fc8c8d09aa358c06482b30faa1ccc57d8d2b0006060c0588e37055207ec57f828d1d023a24034841100860b8c279882b00ce1b1c1788507160e035c21b8d7916b21d1c79680351e523c64783806f10d63a541fb8e9d0096009400d4005802a10447218da71c5e323426a8b01001a009c6b1804305c613cc57e81f901920acc3ea8b5900122c2479a8385000a0c244628ebf108225b40178af91a2a14e400c80b90306002c47a832e805f25b442083091612109c20d830111162bec41288e3160d0016580800d004e2bf40fc8aff03f615cc3a9800515f21ef425f867312b21d2416140059162003457e8015004e2c040fc8009118a03841ef80cf08a62bfc2c78753042a10447218da71c5e323426a8d6300860b8c27980c905661f54399882b086e3a041ae8b0112da2c241c28b59084e106c75f85d1109a3cd40fc8d7915fe))) (q (ReplayFast.packedGroup 4 0x444128afd0f6207ec007812f160a001c0168843108225b40dc823d11120c5404c4007800a005c58588c9001a002c5ab800f025e2c1457d801115fa004c07d82090036019400380f68037005400280171616003c57e800b119200345ab812f160a0e4444e80110f6207ec2e5802b0479005e1d28004802300444588b0280232bec002801111922c245838391001e002c0068b5715fa1ec40fd843b002e0e940024017899a089c1958b050816172c0158020802300141d28b0a8017002c4588b0280172c24002800b001f2b4c21c400b803a00542088e2f15fa2bfc21b8c8d09aa35e40c68afb1a56000c26c845d09da003400d80b709e2390c399882b000a07ec0058825001e0044789802d1d7e22c421c88430b9621044b68f351d022b14188891b06ba225404581210f8e1e1c0a1853105860d9c78180888023001400d800f15f610e44ac85cb1082238c00b8816801f2bfc0058ab3001e2c140028afd0872012400f400f800a2c14008801b15f62bf400287b1160a1d8407d843b07222bfc0058ab3003a232400681fb001e2bec07d8ab301ae19f401b87c302ba2bdc0f3806b0999003e4ac80ef01220ff401c400b803a00542088e2f15fa2bfc21b8c8d09aa35e40c68afb1a56000c26c845d09da003400d80b709e2390c399882b000a) (q (ReplayFast.packedGroup 3 0x358c02182e309e6001c0748afb1a56000c05b873310562bf40028011074a07ec5828f010cfa281c00c88c91d0200241ae80170512004c10380b11d7e00ea00bcb050cfa281c464800903f6006478083a501d2227428a820701623afc01d40139566017a008c0150822390c006800b001e07e46d28e2f191a13546b1804305c613cc003800515fa2bec6958003016e1ccc4158011074a0012008cb09072e2c1c1c88f1501d207ec5828f010b5a00644648e81113a0d7428a8067040e02c4744806905c2141c79a80511d7e1a4a007c005074a2c2a003c00711622c0a003cb09002a001400b8b0b119200340058b5715f6) (ReplayFast.packedGroup 1 0x15fa000c57d800116162312001c00500062b4c21c40039612001400583a5072e3cd400a84111c860034005800f03f236947178c8d09aa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000888a000000040002000000000000000044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000888a000000040002000000000000000044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000888a000000040002000000000000000044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 157, 174, 205, 207, 211, 215, 219, 234] 0x4000888a000000040002000000000000000044010000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 105 ≠ false
    have hv : Q7.OrbitH7.ext p d 105 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

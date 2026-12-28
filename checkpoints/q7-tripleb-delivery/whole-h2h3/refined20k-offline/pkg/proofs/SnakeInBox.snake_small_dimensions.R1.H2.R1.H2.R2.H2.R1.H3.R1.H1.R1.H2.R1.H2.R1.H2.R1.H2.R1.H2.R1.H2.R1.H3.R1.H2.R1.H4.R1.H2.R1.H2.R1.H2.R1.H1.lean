import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce394718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3946a8c5)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe35bf24e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13225c4a889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x120810)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xfe5f525e)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12263d272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb8d6a236)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023f478881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12b826)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x114a27)) (.fork (leaf 0x17a2844e88d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd7da8248)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xba16c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10960b414)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 22 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 2 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19e27c4888f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb0d5a2b2)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1822844e891) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1b62744d893) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xd0d9a244)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x15a29416825)) (.fork (leaf 0x1822c4578ad) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x1035ff3fc)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239454869)) (.fork (leaf 0x16a2644a893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11e80c)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x6a054)) (.fork (leaf 0x1722a453889) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xf7de825a)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12681c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x17a2d44e895)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2bd))) (.fork (.fork (leaf 0x13224444809) (leaf 0x10e615428)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 2 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 23 6 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 20 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x19a2744680d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1b235c6a8d3)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1c22844f899) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe5dc4250)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe615429843) (leaf 0x121892)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x17e2bc4782f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x130830)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239c728c9)) (.fork (leaf 0x16625449883) (leaf 0x125e44274))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbdd742e6)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2744681d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdbdb024a)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x20220438841) (leaf 0x10c611266)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb4d62234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x12a824)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd45a1246)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xea1cc1a833)) (.fork (leaf 0x1622bc48831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x106605262)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xea1cc31853) (leaf 0xfb5ef3dc)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe05b9370)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1da394568a5)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19623445883) (leaf 0x11161b268)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 41] (by decide)),(prev h 21 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x19a2744888d) (leaf 0x11562326a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1a233c668cb)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1822844f89d) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe45c124e)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1422644a889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb615429843) (leaf 0xcad8e240)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc4782f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xf21d439855) (leaf 0xff5f73ec)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a228448889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd216424809) (leaf 0xbbd702de)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023c460881)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf15db256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x2023c4688b1)) (.fork (leaf 0x17a2744a88d) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd9dac248)) (leaf 0x1da3446688d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xee1cc33863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10a60d418)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 14 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 22 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x19e2bc4788b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb2d5e2ba)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1c22844e821) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1762744d81b) (leaf 0x140850))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd259d338)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x620bc1682b)) (.fork (leaf 0x1822c4578a9) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x1318b2)) (leaf 0x1be36c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f2fc)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a452889) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x12e82c)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4b81f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdf5b736c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x14227c4e89b)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x19226444809) (leaf 0x110619268)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 9 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 109 [111, 105, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1e63ac718c3)) (.fork (leaf 0x13e2444788b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1da3ac728e3)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x14227c48821) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe6dc638a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x17627c4e89b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xced96242)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x1025fd3f8)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e23a472869)) (.fork (leaf 0x16626c49883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbfd782ee)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf55e3258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3345688d)) (.fork (leaf 0x16a2944a835) (leaf 0x2b5))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x10d613424)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 23 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ee3a473867)) (.fork (leaf 0x12223c46889) (leaf 0x139842))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb6d66234)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023fc778bf)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ba2844e89b) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xd5da4346)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xba16c2684b)) (.fork (leaf 0x1e22c456891) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x132834)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1ae2644b893) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc758723e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xfcdf225c)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144858))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12789e)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x13583a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 21 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2344580d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1de39c678c7)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4e899) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc9d8c240)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2c45788f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xfedf63ea)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224446889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb9d6c236)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x2023e478881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2f45089d) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd8daa248)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf61cc2d853)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x109e0c416)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 22 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4788b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb1d5c2b6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x14227448821) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xd1d9c244)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x103e003fe)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1f63b47586b)) (.fork (leaf 0x16a2744a893) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc2d7e23c)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a452889) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xf8dea25a)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4b88f) (leaf 0x143856))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3545a895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x63e))) (.fork (.fork (leaf 0x19224444809) (leaf 0x1348b8)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 20 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(finish h)⟩⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe65c5388)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e2744d893) (leaf 0x13f84e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xcdd94242)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x101dfc260)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c72869)) (.fork (leaf 0x13625c49883) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x11d88a)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x4e01c)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xf45e1258)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14167b284))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdc5b124a)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1722d452895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x10ce12422)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11018f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb5d64234)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xecdd2254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1de3ac6786f)) (.fork (leaf 0x1422744d895) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xd55a3246)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722d41c835)) (.fork (leaf 0x1622b454831) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x107607262)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2744a815) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xda1742680d) (leaf 0xc658523e)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe618c29833) (leaf 0xfbdf03de)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xe0dba372)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1de39c578a7)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x111e1c268)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 6] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 21 5 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 27 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4e821) (leaf 0x1458da))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x128820)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1b22644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xcbd9031e)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0xffdf83ee)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x340580a012223846010) (leaf 0x125643274))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xbcd722e2)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5)) (.fork (leaf 0x1ca2b452825) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf25dd256)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ba2f44e895) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12589a)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023c440871)) (.fork (leaf 0x1e62ec59893) (leaf 0x15787e))) (.fork (.fork (leaf 0x2022043c871) (leaf 0x10ae0e41a)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 22 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 18 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 64 [60, 56, 128] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19e27c4780f) (leaf 0x1388c0))) (.fork (.fork (leaf 0x103145) (leaf 0x11a804)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023f47d8bd)) (.fork (leaf 0x16629451883) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x17627c4d88b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x123816)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1622b41882d)) (.fork (leaf 0x1822c457831) (leaf 0x1538f6))) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xc4581300)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22c454889) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xfadee25c)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xdfdb836e)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x17e2ec4f89b)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x110e1a268)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 21 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19e2444788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f63cc758db)) (.fork (leaf 0x1c22844e899) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe75c738c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2744d81b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x122814)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14227c1081f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x102dfe3fa)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1f23a472869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc0d7a2f2)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x15229c52889) (leaf 0x160eba296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x12d8aa)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14267d284))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdd5b324a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b9))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x10de14426)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d239c53867)) (.fork (leaf 0x16224447889) (leaf 0x12163b272))) (.fork (.fork (leaf 0x101147) (leaf 0xb7d68236)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc78881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de39c6786f)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x124818)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1558fa))) (.fork (.fork (leaf 0x104a07) (leaf 0x108e0a264)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12f82e)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148689288))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xe2dbe24e)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ba354668c5)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x113e2026a)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(inc h 14 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x114621440))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be35c678c7)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xe35bf37c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x120890)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc5388f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xfedf625e)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224446889) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xa212422809) (leaf 0xb956b236)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd85a9248)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x109e0c264)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 14 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 22 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d2394628a5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb155b2b4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1c22844e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xd159b244)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc56891) (leaf 0x152874))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x103e00260)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x11e88c)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x79072)) (.fork (leaf 0x1d22a453889) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xf85e925a)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12689c)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ba3544e895)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2bf))) (.fork (.fork (leaf 0x15224444809) (leaf 0x134838)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 23 7 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 20 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x19a2b44680d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c6a8d3)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x14227c4c821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe65c5250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4728cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcd593242)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xba16c0e81b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1308b0)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239c728a9)) (.fork (leaf 0x1a625449883) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0x11d80a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x87)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xf3de0258)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdbdb035e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2cc52895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x10ce12266)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x10d18f) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb5563234)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1c629c51883) (leaf 0x148860))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x12a8a4)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd4da2246)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c4568a9) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x106e06262)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11f88e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x12620c09803)) (.fork (leaf 0x17a2b45288d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0xfbdf025c)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ea3945a8a5)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x11161b434)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 21 5 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(prev h 27 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2b44888d) (leaf 0x115623444))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1da3ac668cb)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1c22844f89d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe45c1380)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1722644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xcb58f240)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7a0d40e815)) (.fork (leaf 0x17e2bc5388f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xffdf825e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a22c448889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbc5712e0)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x20238460881)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14a864))) (.fork (.fork (leaf 0x10316d) (leaf 0xf1ddc256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x12581a)) (leaf 0x1da3446684d))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62ec598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2022043f871) (leaf 0x10ae0e264)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 14 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 18 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x102145) (leaf 0xb355f2bc)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x110a1f)) (.fork (leaf 0x14e29451883) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x17627c4d893) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd2d9e33a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622bc54831) (leaf 0x153876))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x105603262)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12c651278))) (.fork (.fork (leaf 0xda14426845) (leaf 0xc3d802fe)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x640a813024043084)) (.fork (leaf 0x1722c454889) (leaf 0x14c868))) (.fork (.fork (leaf 0x10616f) (leaf 0x12e8ac)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdfdb824c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x17a2ec4e89b)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x110619430)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 24 3 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 21 1 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e2444788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1de3ac738e3)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1822844e899) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe75c7250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b627c4e89b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xcf597242)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1422741081d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x102dfe260)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc05792f0)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x5702e)) (.fork (leaf 0x1131a7) (leaf 0x14b866))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xf5de4258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdcdb2362)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x2b7))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x10de14266)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 4 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 19 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d239c638a7)) (.fork (leaf 0x14224447889) (leaf 0x1398c2))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1de39c678af)) (.fork (leaf 0x1ba2744d895) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xd65a5348)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xbe16c2784b)) (.fork (leaf 0x1622b448831) (leaf 0x15587a))) (.fork (.fork (leaf 0x102a03) (leaf 0x1328b4)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xc758730c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14d86a))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xfcdf23e2)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xe25bd24e)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63cc5d8b3)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11361f26a)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 0 (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 21 7 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 14 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 28 3 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d6394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x114e22442))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1ee39c6b8c7)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x14968b514))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe3dc037e)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1b22644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xca58d240)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc588af) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xff5f725e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16228448889) (leaf 0x13a844))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba56d236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e460881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xf0dda256)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023c4748d1)) (.fork (leaf 0x17a2844e81d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd95ab248)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x20238440861)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10a60d264)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 14 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x19e27c4788b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb255d2b8)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1822844e821) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd1d9c336)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc56831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x131832)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc357f23c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a452889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0xf95eb25a)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17e2844f897) (leaf 0x144681286))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdf5b724c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be35c4f897)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x15226444809) (leaf 0x10fe18268)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 9 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 20 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x10f18d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1d239c728e3)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844f891) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xe6dc6250)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2744d88b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xce595242)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0xbe16c0f81b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1025fd260)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16625c49883) (leaf 0x13b846))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbf57723a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x4f01e)) (.fork (leaf 0x1ce2bc53827) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xdc5b1360)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2d452895) (leaf 0x2b3))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x10d613266)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x11518f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb6565234)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xed5d3254)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422744d88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xd5da4246)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10760740c)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc6d8623e)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x18620c21803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xfc5f13e0)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x146685508))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12781e)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x17a2ec5a8b3)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x111e1c436)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(prev h 24 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 21 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 27 7 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x15a2744680d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f63ac6d8cb)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1822844f899) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1288a0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722844c889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x121812)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15e29c4782f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x1005f93f0)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x12e25449883) (leaf 0x125643484))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbd5732e4)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x85)) (.fork (leaf 0x1ca2d452825) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x12c828)) (leaf 0x1ea3746a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2744a81d) (leaf 0x142854))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdb5af24a)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x2023e440879)) (.fork (leaf 0x1722d459895) (leaf 0x1578fe))) (.fork (.fork (leaf 0x20220438861) (leaf 0x1338b6)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11de34270))) (.fork (.fork (leaf 0x10c145) (leaf 0xb4561234)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1c629451883) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xeb5cf252)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x123896)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1622bc1882f)) (.fork (leaf 0x1e22c457891) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04406)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22e454889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfb5ef25c)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x145683504))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe05b924c)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f636c5d89b)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x110e1a432)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 21 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x15e27c4888f) (leaf 0x1378be))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63cc758e3)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1422744c821) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3946686d)) (.fork (leaf 0x1762744d893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x122894)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x1661cc1b833) (leaf 0x7a0d416825)) (.fork (leaf 0x1622bc568a9) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1035ff260)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d239464869)) (.fork (leaf 0x13a2644a893) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc157b2f4)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5d03a)) (.fork (leaf 0x1622a453889) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0xf75e725a)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdd5b3364)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1de33c5788f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0x10ea1b) (leaf 0x10e615266)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 57, 89] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 20 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 12 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(conC h 6 (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x1a224447889) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x104147) (leaf 0xb8569236)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc60881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x149862))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xeedd63aa)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fe3bc678af)) (.fork (leaf 0x17a2744d81d) (leaf 0x141852))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x124898)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1a233c2884f)) (.fork (leaf 0x10e1b1) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10960b264)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc8589310)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12f8ae)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10615f) (leaf 0xe2dbe37a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1da394668c5)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x113e2043e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 2 (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x121e386870705c9121635a88ad0df1120e205870d0db5120626d895488eb0c1c239c39f06f511ae3ed87e312dd117e3c3845e88cb0b741618461852a0a5c16a428985121d5c22fc78b05c9116e26f895488b30e7c22bc08903a111564ad859d13ea165a07dc0fb01fa0b62229c66910a220a2228c7210e4a0b5a227c1d9134e0752225c2dd12a90a264b0875305121d5a224cdd51bc90f2e1e58c44888f0f2c621444587963102221c3cb187d11061e58c3c86c70d8c5ad443f86c62d6221ec36316ad10ee1b18b5488730d8c5a9436986d22d3221bc369169510ce1b48b4888630da45a3441586d22d121b6c36d165d0fd61b68b2c87e70db459543f186da2ca21f7c36d164d0fb60058b1e87d70e9c56343e9874e2b121f3c3a715850f961d38ac087c70dac552438d871a2a521f0c38d15250e461c88a86877f0e44542436794ee0efc1b38a6887bf0efc53243dd92a610c21edc94f082908ee4a8823a845325341144227929a089a090c94d02410f6648283d78cf621021eac5530b350f4e2cf85450af90f4628a851712dd0f3e333885110550f3633388510d290f2e61c800118750f1e38d871d12dd0f163d282e3058d059e0b3895a875b25642be89d50af50e5654e8a9f071311d44b0436d96460bac592436996822d0c09bc557026e256a1b2cb3113422cca1b1cb4f05fe2d421afc4a912bd03865878b0d15c2266c57140d995ee036457c400b80162c2457b8af90656002c1d283a71612038455b8ac715b2002c1d3836b161203845858aef15e22b845718ad5158a0f1455a432b9596266456640e195f22bdc5568991155d002e1e380e1074e2b241d28abb072a2aac1c68a9b06c60d7c1b2836906da0cac0058de31bc228aa005c00b14710cae1958a4686db0db4528436986d2297a1b2c36514dd0d7e1af8a7e86c70e2454640e1874e0e941b5838d07222b7456f8acb159a2b1c55b8ab9155a2abc5538a95150e03841b3836314ce29a45318a5701922952070ca7714e229cc07083ac878f0e9c1d2836b15e62bd45708ae307862b645638ab9078b2a9454e898d153d0f0e5718ae11596265456643bf877e294c1738a54877f0d8c52b43ad89da255a1d3cabd05fa2afa1d2c36b072a2aa21b5c3a5074e0dac1b3836314f229ec5398a6714d2298c52b80c714a90e9e1c88a88874b0e3454b4395872a0e441c48a8a872b0e3454c43919502000c541438d951e0ba4548438986be0dac53e435f86ca0d7c536436586d20d9452e436986da0da4527436d86da0e246f08ddf14510e260058a3686db0cac522436b86be0d9c535435f86ca0d7c52d436586d20d94526436986d20dac6ef8ddd144d0dae0058a3486d30cac521436786be0d8c52c435f86ca0d7c525436586ca0d9c6ee8ddb14490d9e0058a3286cb0cac520436386be29241b183651bb2375c5104365801628ba1b1c32b14790d7e1af83631bb637645114363801628c21afca3f0657254451d400b929a28b2004c00913a6002a191c00913a2002a184c009139e002a181c009139a002a180c009138e002a003c009136e002a002c00512fe001a17fc00512fa001a17ec00512f6001a001c00512f2001a000c00112ee000a175c00112ea000a174c00112e6000a173c00112e2000a172c953129e25aa16cc951129a25a216bc94f12a6259a16ac94d12a22592167c00b1296002215ac00b12920022159c00b128e0022158c00b128a0022157c00b12820022156c00b127e0022155c00b127a0022154c93700150a9e497800a854b24b400542a3921a002a150c90b00150a7e464800a853b231c005429b918a002a149c7f700150a463498006851f1a44003428d8d1e001a145c68d000d0a26345800685071a1c00342818d0a001a13bc683000d092632b8002848f192c00542458c8e002a121c56f000d09062b68006846f15ac00342338ad2001a118c567000d088e2b280068443158c003421b8abe001a10cc5350005085e2998002842b14c400142138a5a000a105c52b0005081e248800683f7123c00341ef891a001a0f3c48b000d072e2448006838f121c00341c5890a001a0dfc483000d06f624080068377116c001419f88b2000a0b8c457000505a622a800282ab11440014153889e000a0a7c44b000d04f622480068277111c0034139888a001a096c443000d04ae2208006822710fc0034111887a001a085c43b000d03e621c800681d70fd400140e987e6000a073c3f1000503261f78002818f0fb400140b5800e0fac002409d800e0fa4002409b800e0f9c0024099800e0f940024097800e0f8c0024095800e0f84002409380060f74000409180060f6c000408f80060f64000408d80060f5c000408580060f54000408380060f4c00040818786002203ec3bf001101ee1d2800880ef0db4004407586020022038c249000901b6123800480d7090c002406984820012033c21b0001019610c800080c708540004061827a001202fc13b0009017609c800480a3044c000404d82220002017c09d000900b604c80048057025c0024029812a0012013c093000900960488004804701ac000402180d2000200fc027000100760028021000d006e002801f000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x25545718ae7014e0e42195cae115ce0cac1c840a79596029c566479f8c06257a2d6c95f0c3a16b20acc15912b1097612e826305a91e6e05880af05a91e664aa861708e212023cbc2e30f760b12246c67b09191e564ad814b025e059a3c9cb910b4e2e4a07ac0f512ad0fde173869d08520fda1eac95b0b3e0f523c8c79d0f3e25ba3c7c8af0f1b21ec50588728e671ccc53a43e787ce2c02378c6f11b511da63788da68ecf0f9c5814395872a2a82367c6cf15611d4e4b0866b0fa61d4a3adc96105c619ac3ad47659b1a22c46c7428599520a14655476399f21e3467d476181121f944ab475f8b62061c1728751800a0b6239dcc1f041e307239ccbf3179e2f5a39bcca90e1e32aa39ac2c113260b2a216c6350c0101462578600809b0144026816680b7016c21689568e5311bc3e986b1890e1ac4172416f82de256a31ec2c713720b0231cc8b30c4a21ca271c7890f0a25ba25ac7230e4e11ce23989628943076c0eb43ed86ba051419d43e98d520f8e20186d6841f257c1f1820f0c72256a1f1c63d12ad0f0e2508962874f256c4578490874b257408f859486db256408f81f102b10dae0c9895c86d304ac09e86d486cb0b9c1fb411f823e15344ac43638d36222436f40d992ba17944f985e081af150c2ee40b38e5a1ca416b400b86ca1cd41b18369071a2cfc1b683e907c6002c1b583a5074e2c7c5868b2115960f0c06b8acd15962c3c5868a9d153e02cc25a895481af2a9455c80d9159a2b2c5878b0d155a2abc06b84e312ad03665638ab5158a2b6c57780d916090f8e1f18ad507da038457543e987da03841f48aef160e002c590473596ba2d9a1b2cb7b16f21cd45b4836516d51cd61c68b3b086e10fc1facb5d16c90e361fa873507ce2c1c1c683e915e11cd658e83e716022bdc57c8b1b161e267458643e7871a2bb457583c307230d9c568438d86ce0f8c56b436787ce1cd439b838d07221ccc1b34737872a2a8a39ac6cf15651cce399895714e210b4539473394e2016c53947319856001c616471798ca0014633471198e61a7c63a47018e02255c69382f91a511c0669387f11a511bd66c3889f1b091bc66d283931b451bb66e283231b8d0fae6e680091b9d0fa61f18adb07d61b3c1d28ab687c70fa4376839507c51bb63678ab4872b2a743768a9d072a255403f8a9e8ddb257454f84768dcb315c33e8c588da3152c2ee46cf955a022c557451f961a2c3c292851f05c91aee6518cb7197232a46558c9d137e325235cc3ff09ad1ade334875a8d6b101c2bf46b18cca1b7a355c7cf0f9225ba350c7030dfa0a0c21082e48d271c4434945898bc6257216fc95505be162424046938e2e0b92348c88b10f11a3e24b83ff07ed1a3627384808d1704dc04581d08d131a6c44488788d0f124416b468592b6165c2f8814f05c91a0e4158a0110591a064ab81c7040e13e233fc5ed0bd613b232ec75112c1176e2ed895c831306244b645f192b614a410d85968bdb17b42f8848687030e044b146598c6a13da32bc805100e0b5a2bcc57912b10e4e47c88e712ba0e4c4b1465592ae13ec2f386538a0e0b92328c18f03220b52326c8e30ffa237a325c33d068225b2324c67b0f01191e16e82df09bb13744aa464592b205144ac811d02ea057a314c19100dd189635686b305ad186e052895680b710bc02d895a8c0f0c4c18882d48c0b1fc44ab45e992c21d5c50087588bcf255c27d81bf09ed17463a9896089ab1e0426a87768b9f077c16c4521917614a228ec5210a4625ba28dc853109e213442882e50a3614744b745c99ad621546b645bf92c20b94231845f0eb116564ae81b3131606da294c59512b507a65f181e917c9149e293852912dd16f623384d68b7316e42db896e8b5b257c2e586028b3b1a8416b45938a8e20c20b6c9a302d91646408880f05ad162623689608b0f2e5c5d6458597c6078c5f245838f02279c3bd40f781ee255a2bac60b12bd15be3ad89608adb055410982d68ad719ec45d84cc8ad3155442045679b2a0c0c6cb45658a820b5a26ac1c709a9158e30e895e88ff0b94332875a81e7255c4c780f28117022c23f89568ac33334670455f9a660c0469a455d916621fa29acdaf0a69155e22f877a8a731ccc39e82c086130c246dc4535861236da26dc84f109a25ba25bc6a50dad12861c289b106f500e627e89db09fd00de4ac8579044615da01ac54705c900ce2508035006e00cc01c895912aa0b9c44884db096e257a25cc5c10a6d12de4ac861d096e119c4b044b792b212e425b45338af214c62d085a512dd14be36b8a090da90c266d983091b6914ae4ab842b0a5514b62e685cb05ad14ae4ab8635093213da28bc9550c3a126426b451583f608c417244ed8e121c2c4b7423b8cfe08ea272c57712b1137e33a86f889b71f444b044d585220b920f2cbe303ca2f92266c6fb14121be225dc66b11c6209a250c03512b200dc019895500720b9c4af861d0942135c24f84bb0066255401a84a8897727c425c42898512258225cc54105ae1a5c33086d6896f15dc4ac44a992b2187412844a586fe258a250c7d112c109464ac840d112215da125c25104960b5223bc47712c1126e4ad813506ae059a24ac9590816168c2bf449192b615542ca448f8efe281c3be448d920a1c8c3bb416b82d6256a245c5e9090d122637e8a050e01) (ReplayFast.packedGroup 6 0xb5a442c6750cb51f5e4b087bb0ba11f0e6a68d608f8335346ae44439a86347c22147bd99fa343a3ceccd519dd1d7e66a8ce88e7732bc6624733990a3262398cc85193d1c4639887108e2f2fa45fe46f597d2300a25cc4b917a51bc65df8bd28ddb2efc5ec443988722eb2125c24b17111b965b78b888d9f092c5c146b596de2e0a347c64d0f8633fa326c6490f8233aa324c6490f7a335a324c4410f3a331a220c4310e7632c2218c3e10e2e326a1f0c64907c210c42208c4e8c931b9464343e18c920f843998c148c93181437a8bfe8c0b156c3768bea8ab712e43678bd4897312e435a8bc0897310e43478bae88730fbc3268b9887df092c21c8b84849710541f78b708063003c00682e700aa092c01844358b56060c3af43bd90020bac2aa854309710eee460855a842324ac21a41238422048a11fc3bd047d06361de818c84570eec115436786ce1f5a1dfc36715fa0efc3248b14882b0d9c20a860515fd159e2b386f08f8f1f1c37848839ad235e243ecd691aed21866b38d7690bf35246ac485d9a92355a42ccd17088d20de67b8d0a906b33d4685483399ee342240eccf51a11206e6668ce2902f329465d4815994e32ea3fccca719791fde21e8c90879730241e547f598160f2a3f9cbdf17e91fc65f08bf68fcf2ed45e547e3976e2f32005c00b17491f6e0058ba28faf2bf420a43678fae0d9c56947d7959e2ba21f5cdbd07d510fe6dd83ea886f36f46e043f59b763702053c0a717190f7e0538b8a8017029c0058b8e871b0f7c5b940a78fae0fd421f8437014e0e3459e47d787be2dda3e6c3df16e90fae6df83ea861336c418446f19b421bc23b4cd9f0ed1159e6c185668f8f36042b3454f9afe153a380cd7d0a9d111e6928446888b348c222455f9a42157c3808d2c8abf157c69c47c399ce1f0666987bd99861e76656873b992e1c5e3728c82887b315421e443b98a610ea219cc5108651c4662684308dcb1104388871718961b9462d47178e2e31a2388c71118ed0f2e60d83ca87e330641f843e5982e0f92398cc1307c1110639984410e62304439d8c208e631cc4617473397f61bd65f386ed97a21b3e5de86b597561a3e5ca864d970210e61f78b6c882b2c4c1df43ef8c92193421c8415166a2c441f7464d96ba2d7a324cafb0c0b2b3c572439594c60e52224ca6107290fae22483eb0dda372a1f5c3eb1ba5112622486050dda3722302c3eb1ba1159e2b38d930dea362a2b3c5671b35153e2a78d910dea36222a7c5671b31111e22387011a61111e2af8d3c888b11143808d2e888b157c69d444388861c0469544438abe34da21ec43d08861b9463144438e2e31c221ec71118fd10ee21d843d0dca318221ec71718dd10ee3888c7c886710cc21d86e518bd10ee38b8c6c88671c4463d4431886210cc3728c5c88671c5c63544318e2231e21e5c3cb08621cec61444318e6230da1f8c44707e21cec61343f18e6230d21f2c44507ca1cec61243e58e6230ca1f0c44307c21cec61143e18e6230c21efc3df087a029c59c843287bf2d745b143bf877e10ec21883f1166d0efe5ae8b60872b0f94367839507c20efc1ef8732823f153c08f895c881f103c02389548afb0e84324411585d6052c097811480df0ba4039806e80a3257c31a805085f315f417c86048afb1e84163454d92b2168c35a40a185d20284044806e8a432564445854d0af910be029895b085e1482320c2e70d1d18a617486288a3b19344b1451b909a213c28e851a8bcb0c043ce87f88bc71f843f687eb0c360b222dec955093e16f21e9c3d312b11366107864086f724144b18909033a0dea1e6c005079911d623a8962870716ac0c18b0f161a144c286875f021a25521bfc95509b2278c22d415d92ba17944f285e282b725640ad899f02b903de4b18383138a0dfa079c0f301ed027e17e809e8b2f165c4ad46958706258a327c37b12c50e161c289628bc317844ae45df8bbe2572003c0070c9d16662cc895a8b37166c4ad457f8afe256232dc0010cb50c0e18188ca8783001434a432386460f02067c0cf12a9135e26b89548f7313644aa46038c06257a249c2fd09251d663ac89608eab1d544b04559826e254c2ac421d800208723abc75712c11136001844c8f630c043fc41b3836625722b8c2eb022906c60d8895c860b0c0418242ff85fe15c23d7c2e900dd034e06989548197032c4aa40cd819a2552068c0d112a91e961738030827f0bfc09f436f86060dba0b0c16112b1055e0ab89588f4705744ac415f82be256229bc2eb0a6d06be0d7895c837306e44ae41b7836e25720dac1b512b915ee2bd89588ecf15f44ac45778aee2562305c3231261182646c89628c0323744b14009801224ea2eec60912bd14062ee895c89ff235c4b140f181e2255a1bec37d12c513f627e895688bb0ba422e44fb8a02255a27bc4f712ad13e627f8956882713e44ab43f38c16257a1f3c4fb12ad0f26300895e864300241e4431f863e0c844b64391913a0e4c4134047808e104c4ac40a787e6029c58b8b19161e2c3407083e7014e2c5c0708b0d161e2c642868af915fa2b9c1c88acb06be2b321f3c95502062bdc57e8ae707220cae56580ad1599029e3b383e715f22bdc19583e715ee1e8c3b380a707222ba456783e50d9e0e541f083bf0e660f7c530898514c51e8e1f38af70ece))) (q (ReplayFast.packedGroup 6 0x49c2b84a3192b2152c4458576938f038420a89df15ed2366256842711b12686052895506be0fca454c8a90e161bf24bbc961138e1d5249fc49907e50e362248b7f12b625645b5817d071a2e1c5cd47658eca24fa42cc97710b1110e4d089770885157e4bb855e8f9b11243e6471192f21c421f0c44912f20e541f08c9e886725e4219460588920e543028c02887725e421d47f792f21fda1efc44907bd28be224838c84970e54224824a814f11240534649872a25e4224864919d110c62248979072a10c225cc449072a12e22adc449072a156a326c39512f211243264441872a11244bc844119891b3e1ca84490d9d28b61ca84490c0a2ff221cc449072a10e21f7c449072a0fba20ac449072a1052070c449072a03823f3c00b0fcd1f8e00587e28f8f1d943e345678eca159a2a7c7650a9d1c063b2870090bf268442f485d93422172222c9770889111e4bb8d19088d28ae4d08d44945326846a343b3893e128c16b43a387460d4c17b820907660c82069c95501fa01040694a25826615c2216c42d12bd221e09a81d6892f125c476488197e21ce42c28bb917851956440888712dd17ce4ab8099083e19522a6c9590a9a101c2d18a248bdf17cc2f782e493fb0b941c48671108d25fe33b897e8eaf1d544fe87568c13238c3044a2792b215fc512c9f10af11436436860288ef10ac45d86f880ff11dc03f895c84a7094c12b82d4893b2c3c2868b0c86572b2c566832b093a2552511c11f0a9606e2510c7fd071220b250fc5c91ae5287633482e494370e5422483ef0b0e10e43c98b7e941f07c4065498b8fc21eda068c07f0ba103364aa80cd131603421fdc41907f60d920efc95d00f2077c0dc4a0d850a32746408c8894130c243b4853513e528163f682f9059602a440549ef876e0f223edc6970d3a0b5a005c4490fb628145be89fb13de002a502c3df001527ee0be8b68934334fc4098d4088932cc408f8b32872b0e544d08955082211224fcc7d912a927ce6e183ea93df0e340534917922e25824f4c355067527863c98b6a8097012c01987a493bf2c3c0818b0c85070a0c42449db851a09dc3bc49d380aa274601d87a4939f044409d8412939b13f408584f6918b0b944628667051e1b7a285c5090a1625ba4e3c9e30add270e4ab82e5084219524e0c95b116610ac46d49bb86ae0cea4dcc959113a152c27249b7916610ac37c42318a0208c42f049b5807e1e92141c28310811446288850f12dd18263fe860892e325c436f49ab920a26621e9c9590b3e15141e989d90afd26a62cf82e492931ddc4a48781038e0b924d3c1cb037a104a4d2cd5f1add06065c8818117250efe3c98b7f0d690d9e5cd8b9d02fa2da435a40e186ce03841df429d853a25ba4d1c8890db6275c1b149a18892011c1ca499d991232722dacb910b6a2e4a0becb9102fa2e4a4cdc13b0af124ce38689329333117c2c1848f0ce611ec17249958f1611ec3be49939a9e357a4c8c3f5087d26365c885b1172526263868936903320644bf49878ade07bc2e849859006260e3358889124925fe32f865a92fb098412d82d48dfb1bf450186fe92f72e442d58b9292f3311c3368c4892ef346c4478d1c92eb1e040e3877692e719ac418497193b21b724b5c54910a620924b4c66b06c5043e23482d6821b2c3c586810d021e0b624b3c53705ad2596119858892a711a43aa495199e234124a7c099012a044c342494b80ae22d211cc239043925263378781051a1c0a4a3c48705ca19bc38149458aee04b43b3494385ea1cd24a0c67b115a1c0a49fc7c70e020c243b483f50a6a10fa49ec113027a104a330c6750cc2201432d493b858e26ec161493997862f5a499c933140624e249bc40b126d24e621188b30dfd24de44889358db227f436d4933884622cc37e445d88d21172498c42b0ad524be0e3857c925b121c172866706c51d76237875c9257100c16b492988be0b943378780924b209c119882e87fb0ff41b2492189f6279c1f3491d9112246e33581398dae04e436f447f92c20a2422f846f08fd245e22f82e50cca1d6247dc8890ff623ea48ac9570a0a11ec27e491192c219ac47b85d0921f103444e86d6921b11f422e434f869e0cea311c9550fa21034311490b8a0e1452311c95508e2188c26b49038cd6152c1c84901827a04e43dc48fd8a02079c2c448fb87122312225c96111ee1d4a16fc44b05ba141416f48f9815202ac16a48bd917a0d7437c48f386ca0b5a477c19d0336202a1b5c8e312c60e4c47b836b070123b6200836491d3051c16a48e792aa146c1c4840706fd22564b784db112a20aa46fc6310c76136a46ec5e707ce04f41c448db8df21bf413b868491b3100c1b248d7823604c6098857091ab046c466c1410ae1232e47b866b10511f5e4b0866b0fad23264aa846d0a0a1202463c4af12aa1efc23685050c3a1202462c82f105a199c2a482e4851720b4145882691871ffc40082d69183198432d465185aa194408a438990a2214c172416d87122552021c95902f2010c0ad416b92b605b40b548bf911621fa45cc255015600f2102c1ff040a25b245ac03b0156050c3d248b1833a066c16a48a5833604bc2b8430d861e0c3416a48a382ea05e416c48a192b207c408d8158807b00f40a687a4912f12ac22e488f8fa62582405c26504ce0b52404c8091016) (q (ReplayFast.packedGroup 6 0x2aaa576c2dd15a92bae3cd895695d329246b14ae790a220ba474c14911d12b0e3398ac295cb1c5c3884adf842a0b5a56ec85113e109de13b828f10892b6e4ae8bbb0b0a2f0c4e34ad985020a4442241df92ba07c40ef49bd859226f41634ad785ea02941624ad585ea02941644ad38c4a1bf2566c29905811056565895715ee12741f741e9959610540f44acb959602b45664a9f978a2f5c54f417b82f6257a568c42b0fd61c12567c1fd19412b264b087d108e21972563c63712dd2b163398845013a02641c44a33946603ca561c1bb02e21dea560c6a30d520b5a55fc889105d2af62e085c305ad2aee4b0865d14261d5220ac41501c2127457c4ab992c21eec2b749cf80fe1d52424c847140e21221d3c95712b6107c1d3845505ae11f44e74ab7823e209a55ac14b029a1182177c2ef05a60b12559c149028e1182558c963060e293a557c95f0c2e1e7a556c3e517da3002555c02d1a9d2aa608f815887cb18ac1f247118c561c421f8c62b07e11fd631587f4879718ac1e544318c5610c2220c62b08812a9e31a85969107257c48f85ac8ecb356c21e8d6311061d942e48d72954b02c402987a495470e841eb474b92c61acc45987eb08e6193c1d0867b005211f431285910aaa21023a4c1ef0e961d240c34a99884a2a1a52fc95b0846297a2f7c5ef03c625722d4c95b0aa616a42cd474d8e9a285c54c4aa192b610ac31a85f08e3332a438c8caa953f2fb45f7858517721bc2083c945020e1d9a54ec78b037a1dfa191c38f06451d363a6874b10492a6e21486f895331d343a588269087210450b8842952f1e2c0de877c952b17246b74a9391c628da548c57f13b327643b349178132027448b4929932a24a2547c6110c3e25ba546ca8d12c113de23e84f685132584144846d14b12a36522828894cb25843c38a6495170e24339884a951307840ed896c93ab1d1c5334017802e004423041d7826e075a46fc95511be2754464462b981e07d460640a78c56029c4d78b86814f029c5cf49af97222e4c5bf89af16f92a1e25188ec950b152c3358a83904a285c413451990a625841c4846d0511144e289851905c90c2e0c7830b14492a064ac804703e20582518c9590c2a28c24bfc6a50ff620a6457888910fd171e0a4897e832b20a44ff882c82f706542e3895c82ef12ac25682d6813f05ec0bb896c8057200c29688e080531ddc5088778804b00a40158025013d29fe5cd879314fb2dac372895917362e740be8b7d0d6929ee19f834e94f300b43b18d00945325642038a2894ef25642cf85470ecd2996334897694b3117c17286730f0128a60888a2694430fec1c44a1d88221b5a46fc95508da141426e485f91c60e245108a410a8e28723f8c7f1179e2f6a395c7bb0e561eda3dcc7b90396135a151c827054620aa42ec39311c623dc527895c8657255c57b832b01c118b609e811309f1189e4ab88df11b9111e22386268867111c42e43e587ca10ca1efc3df173d18ae0538ba08c4f28a442f443d9452355221dc43b12f210f464944458876323a0fec43b191907e668a844483eb07e40fa895d0c5607f44aa41f992b2189c4ae81f90c5a2552507c09714c9274e0488a58927f257c31a893e8be7025c2f9497f8146274a202c40112aa100c2028a0f12b11a5e34b897e90331a8c40c46618d461982284c4990c6214241f34a1f8b8611a444b48d78282235a01ec2590079125e3548496929b014c50f4641884a1902098c30b02611d5e3ab8960919f0edc1c988cf0701089e3368226844b19b44a682248dcb1f34372408792ae021c07a4a758cd6222436b4a738fd6255a538c9630c0e0df2537c4090db918264b18723120a1822536cd13088929ae215852894d3256c45785f094cf1c9423e848e94cb0e242a4882894c725641ff8a30892f109424b4a61884a23b252cc08d0e4219e452c43d9901a22b41ec4a5f8b46166247ac8f50c150fe61fc836494bb0bd4166435f881e15da056c0ad06be2552515c66b121d216642c885c943f028c0a189d093e70fbc21c858702fa2df2013c76312c100960128027036908a633682288abf1fec45688be805f3404016ca2b1a22157a015c02b005e06d2014c029005a06d24d4c9550902275426e410d8b4626a2083c24105c9006e00e801b161e2c34086810712aa12744ab47c78ca6140a380cd4b1a9e359444187c7061227cc29a8769143e1c0252dc8f10c15296632b86630cb5295e08882e4937f32a44df8caa8f7b1ef4221459d8d4e16721b3c7cd16fe2e1c1b3895a890b19ec2424a5592be0f244f585dc87af22b41eb4a538a96222c41349c797ae2fb20f4c95515c6271a0f2c1e903ca25b22e7c1dd0b9d29462a38826949f258c1cf819301ed00e601c89568a3b241428e4a4d88520ffc1b241638236058a525cbe30bde2f92524ca291aa5291e1ae8166948b11b41724a43896612c416b4131829604c24fac1370ae1211642589f51089013e02780f29483238c3fe89f0947f187430b8959023625720b6c61708e2135a03fc07f02d927c641489f1105d263e33c865a83a7075c4c781d2947b257408d81f1036128ee448887e9473080c0b34a378ffa2414470428d8e6e32ca0c3c6df02720a34172418397222e4c0c1818705b1194e282865280c306c403081b4946b10ac1f34a3381fe04044b641278232) (ReplayFast.packedGroup 6 0xf5c512884b026e34345e788510326161428f89e3015e02940588997199e2fe457087d903d21f340538b870e722cac53f87f316520f2c5e48881180a0fc421d8a9505aa087413d8c950e962be4367858b1232244c28d879917762b6c60083e5088a32843fc8561103a2164430858f0fc5162e42685550cf61e7c52a86210c2618dc2c584db09c61f742be86f90d6611422c7c7110e2e1bc42c6c58713c2110a25cc7ef00110d9e1b3832f065a0f0c18a89630ff6049405688ad074219ec1eb884b0b1e16342d8895712be26841e486210c2621c448c84db0fba22f21b3c5b115f203841b38b2912ae2fe4197895f014a2dfc1ae832d07860c546ad89630b921fec0568d4b115a33943b183a10cf6212c42888530a3e2894686817d07be1ce45958bc90fe20f2c5708b01178a175460283f1087632546ce8bcf0b0a2a7c6008ccf07ca111465087f90ac2207442c88610fc61c4438b86f109722eec3118b6a944b1c7c58449e78fa2121c4b440b7816e05623f1cc9519161aec64e8b27051a33743f145b186ba0cbc19683c3062a258c3fd88ad074219ec3f5884b00522144429847b05ca108426641258b62257a08bc125022d0e9e4ad8957083e279c1d349f38cd617423b6c66915cd196e33186770cb51dae58c841b94ca2a321fcc41b07f116c63b585cb0b9a189459245ab8b5616c4172430b82360c2a3b5c95f115a0ccc196817b12c60cbc3b583930d2a23dc4ae837d052a0e7c3fd83a11082256c58c867b07ae212c09b88510eda278e4ab8635138521063fd829505320cb4456867b07ae212c09b885110a623543cd895f0d3604123b6ca950f351dae4af8a2512b60cbc196896313c60a644f9817b12c60a643fd864f03760e841eb82150c4a11442148a868be706ec4ab86350ca617cc172847b122a13ec3b5842515be21022f9c9570be6107c3b684fa944b0cbc196896313c60a644f98a2502f60cb419789630532193c05688ad08da2b2a512c32f065a05ec4b189e3053227cc512864e95971fec0dd8721074219ec1eb884b042a0e242288625083928963fd81bb05320cc4197871f14220e8433d83d7042a11443128b1b12ae265c3ec866b0cb927ce0bd847293c72894238895d14ca22b40aa846d13e62b2c3fd895b1632278c54680ad165d2cc632985f3083e279e4f384fa965f22243358b071582274c1fc841b05ad2b2e4b1817b065a0ccc19788ad06aa257c239829511b6255c058879b023625e246dc95b085618d43f5852911b6085431249f3865e0cb4512847112ba278c0aa8963015a0c941988333115a26ec5658297052a27cc3fd82e7111219ac34b8b0705ad27ce230811b13e52bc614a829708c2046c3284acb92c605ec32785198ff614641d083d7042a18944e982d7083b10741fcc3f905ad1f8e6788b2d1a0a33643f1474b8cf61d2c5894a95823615c240cc963062a20641e1811b08c120664b18317062a15c440c4a258fa219ac2e849f3865a194226ec99109ba03e409685969323042c09d859692f3258c23a8a2508c1206623083c28a3319ec1d0851910951da649a84090d611c5617e82e48cf31c8c33c8818809300cc02443038b5e0c0a140c281108d1bfe37f89dd0e050a7638a82e485270a4c14e45358a9e159c3b483090a6a26424b2cd5b1abe2a523f1cced14da3404524802d1ac6353c6b98d5f0ace35bc184854f13221d963b485348d1f203448288e08c5707d4301444992ca1d92221caf1159627ca1cac7e315962bc4315844312f20e54224868f1a1d1c064b2870094372bc45658a1a8e771f8c39d43e195e22b2c31583e08c0b2b2c578860490371f8c40d45618fc61582125cacb049519263f18acb15e218ac32444b995962bc425c455b95962bc42ad464d8fc62bc4565862b0c991b3e56586ce945b2b2c5788a2c88732b2c578843887df2b2c1f740e1959603822c3caf10b0d1f9e57887e680172bc40058bb517990c264b283088a6b259429a4b2d8fc63322595caf117652ca65788bb0964f1f8c6654b25923e22b4401888910fd1576444891f10061a6c2ae4b23923e172c2e6862510fd24463e8891096131abc5844b21924e129c30149b38fd6109c37c4283881210041728591050519fe33d884a891719fc24584ec809301243d2438592c60e144d9837c963f2424014449792ae0bd416041038c2e170455e83b3092e100447684e112ae135c02d810305ea02940794b1d872614024cbc2c3132e0b2a58dc4270fd622f258cc55310a6212258bc03108c12c560bd879e806300fc0588030840300fc552410592ae1fac45e84211386117c277848e810f0804082808696271fac4db4b11824a15c2585c79b05812c263df8927094e262a306c927094e18324e1c95709321fac48a89c28883185c3df84a70a2910c657887e3159610c439d89bf088128264b2856714112c1e1098219104d2c1626886d69607238c4b04b0195e22b2c367858713f610e257fc95b085622cc2cb4afd88320ff237ac6f507c92bee02d816695eb0e4c335882e957319ac55c4117822e15c24dfc9bf192925966d589091b591f8e4b08cbf0e4e330239ccaf117661f8a2eacbdd0e71116e24089d708b5090e12189648a2b17543cc84d702561452579c5010a2a1782578cba702f62ea2440cbcf17b62202577c3e709860d92555cd5f1a02)))) (q (q (ReplayFast.packedGroup 6 0x256c3fd8b190cf60a640bd83f90726280434a83a11546212c09b821510a22a5423082e70fa21a6c3308933074d0fe614c895b115a13ba1d3c5bf05ad05564b184d905320cbc196817b0666217414182e70fa222243358661160e17440aa82d68507258c230811b12f1084e2f988ad12c61364199832f065a0cc419289e90522256c3fd8b190532257c1d082130bf618d4317863712ae1f44444866b09de20a447886a90d460c0c2f4815508da15b456083cf0d060bac10a82e509b61184141871b00621b52109c96309b20e844568333065e0cb4198832513d20a444ad87fb16320a6428c8a010fa222241d3815508da15644e983f9042613722f9c333065e0cb4198832513d2258c26c829902f60a444ad88ad01ee0e4c27745b18fb21efc16243038f0a117c27184db0e3a0c0a1fcc2d707f2100417282770dc115660aa88890ff61aa43518ac10ada137610a8491079e295c2cd43a791121f442f4845f129e13744c884090dc21b5432386a50d521a8c56b83a68a3322b44ad829909df1fec3e8866b0ed617440aa8b2e89b30a444ad801f065e258c4af817b065a0cc4456864f09b213bc196832f02f6193c4ad8963064a0cc419988ad13d21fec22044ef89de0cbc0bd847489df1fec0dd44d9803e0cbc4af832d066222b410e832f02f611d20ddc1bb0cf61c7c1d083d7058208543f6862515361142220c71f07422c6439082c1158a0bd42f943bb8cc6201444242a98cc62212148c291055225744af85c1094611440cf87fb0b82189432d83b285230aa44b1829112ba0a6415b42918552257447b8325065a0cc4199832f137605ec4b1801f115a193c4af821d05210ade238891085530aa44af88ad0ff617fc2c742a9865e0cb40bd801f12c6257c154829906fa193c1c9829085530cbc196801f12c6257c1928331066626ec45682a9064a0cb41988333065e26ec00f896312be22b43f582b715e2007c33d81eb0ff622b42c742b792c61fac33d8a2502f60b0c1be864f0fb20e4c1d080b70a310aa64ab821d15e2080455284110fa20912148c299064a0cb41988333065e26ec4568a2515962844161846d0fb219ac32e4245911219ac34d86d6843b19ec512817b12c60b04161837d0c9e1fb43ec8393074214640b8802883d70cc4199887110ca22f402d8125936a1e94082c41101731f4433586d6816f11f4014401f824a02e44af801f1006238c39e891f120a238200fc01f12ae257c05880a501720494056832d066622b44b1829908c202dc15480ad024a007c4ab80a5016e256c45687fb06660cb405880b912c611840cb8a95026e0cbc40c884903d62eec57c80e10f9a2df45c38a7f16522f0c5708b1910a2147c367858d0dda2fe4053873916562f243f883cb0baa30141f8843b1ab617243b18ccf19ca367415f8d0d1a96161414880ad024a007c4ab80a5016e256c45687fb06660cb405880b912c611840cb8a95026e0cbc40c884903d62c6408d895f05320adc082839311e2087434a81f50c56070448c824503650a465f68c9518020f942228bcf19421bc43fc87170ac20a42154c95d08e223dc30b845b14ca1404579811f0276042c2cc819b13e90a46388827b903a1f8c42c8860848b146c03f845a83d7257c2388617155e116c48c89130a3504161ac832d06660cbc1988a7b109e21344af895b064a22b408281f503d607cc31583f31232244c317851b12de116c180807f151225b41c581b2820b213c426885112be256c19181051232244c28d82450bea18bc22d896f00fe0c0454481b8848b257c1f985290b36184c088896f0f962a32082c95f0f3e0f2431086130c6e25bc27183010f962a242f4807f037102de05c8963003e255c058846112be04941968333016e007c4ab80b10172258c230895f032e041205bc95d08e223dc30b8501023e229200fc0b9024a007c39e88e312be247c347401f81720494192833312c60a6400f895d11ee299405b861712bd02de4ae88f708e202b406c85011216047c2a580b708b508761c988f70d2a07040db401f8172258c14c8125015a0c94199895f043a007c4b181930209007e4ad842d127e21c443681f50c3a29844e982d705d61554230801f0a6d0876233847d112d007e00f8aa8820b02e44b18299065a0c941988333065e26ec42083a1140e1fec07b839315e22994058866b0d362afc429810481730494056827b12ba02e44af891f0c2e180a05cc27b024a0a44092827b12b613bc192832d06620ccc19789bb0ff6258c4ae88f708e202b4456819b12be185c1f980d90462140408f854b016e116c05c89570f36087433e824510962144154429192ba23dc23880ad06620cbc4af8aaf0c2e249c432886d127e03642808957014a265c3ec85150cd21974148882e855311042d842458a86091430b82a909b2190c1dd85591092214428d87d50a2902e64ae85070a0a23ea05bc0b9016d13be196832f12c6193c192832d06620ccc19789bb115a1fec1d0867b109621444ae88f708e202b44af8617144a0364280862307e619ec1d087eb0c0600a443884ef1179188e4ab80a50b63265c3ec851484f7257c13d8125123e0c522c7c8890d3621fa1b3c19715290c563918a9284f7257c1b38b7d12b60cbc19683c3062a356c6ce89630b921fec09280ad1a960cc419988ad19ca1d8c58c83a10cf6) (q (ReplayFast.packedGroup 6 0x1a6c51d442f8842240437d412b90c21584095403792b21034448803687f325644458a76875b1fac494435b811600a2195c7ed0fca1cd2181c91f040a238c35686b30055079600f895903ca18744af42d19aea14d2128c6730b0507960f2895d003e25642a5825083cb258c0c981e4843b194c1bf42138cd619720f2c32f065a079425a87d1115a007c39089590e4a258c197832d05320e1444587fb04360e4c3b6821d08da1d0c172882704261504560421d92c60cbc1968299070a0e4c508866b0cb907960f2801f043a25644ad8ab10726222c53b854d14ca1f4454641e5803e08744ad832f065a22b41ad801f043a256c197832d12b21034456888b14ee15343fd8a270aee16842d28541065619ec0f2845f0faa1f2c18184790fd20b42195c62513a60caa1adc35b08da0d421adc01f043a256c456828286a325644458a770a9a1fec172867303c90cae52682d685a31dec47f896e85072564445854d0505087616887d104390c0e22f81e508f2123a168c35d064a0cb41988333065e26ec00f88ad08ce11b4148c67b12b2222c3fd821b03ca28a420389450af215040a78ad283cb258c172838914ca0794425421d803e0c94196833106660cbc4dd88ad05220c94196833106660cbc4dd88ad10de219c10e82228523256444589d30ff6084c11142838ff6088e2f4821b08bd087610e89588437256442985471092086c1d6421d880e266c270421392b228a4203894506ca289c2a0813b05ae119c27042058ff622fa0f5c393083507961d083930d2904ae40e8858824b0b941c482230d05040e5be821312b502060958480803f007c4af407b85e20b4416240759512074a00fc01f123e200c456858e803f257c19688ad06660cc400f810300f6258c03a808112b61a6c251849f0cae01f41758461024a217414c8a6512b60d543e888890cd624cc55f882704662a32092c4a3093e195c24c89570aaa14dc424881f10fe04942fe842e81af23dc06b408186620ccc4af8499093e1fec4ab81e508c20bac04041e580a6222434d81248103189403ec4a3040a0eca03ac07b0206007c196832f03d60cbc196838507260cc44af84a7093e27ac3fd82c105861fb403a807d0102257423885010a8607920f5c95b12be0e141c989630946127c4f5865703d60f0c4ae84710a02150c1d98625040b114415441eb893e128c32b839f154615540f2c3b30c4a274a040c325065a0cc4199832f137619ec1ad838512c60f0c0c9838b07422a8c01481370116081203dc95f12c601ec14c8081056e2572040cd4b003e258c6ce810300f6079414c88ad01021fec58c81eb0c42184c3e888890cd61a6c2c78919060617a423684c9090e1b8210ac6930f6107ae45680811a96007c4b18d9d020601ec0f287fb16320a643cf88711232244c43289d303d618bc3e8866b060617a42b78467042a0b5c21488ec83d7040c1f94081803e258c03d8a251a96367408181e50102064c14c832d06620ccc19788ad06aa0a0c42e8a6503d6188430987d1111219ac34d8933024a25dc546805b0f0a1e242f888a9158d07ae19788ad0666007c4b1807b1a96367408181e505320cb442e8a6503260a0c1aa83310f3e0fcc28688711232244c432862f024a016c37e87d10cd624cc55f84ed10b62a32040c32d06620ccc19788ad15e202043fd867b03d6163a0f2cb7f12b605f41ef8b2b0e720c94196833106660cbc4dd867b0b920d7464a8d5b144a34343b18ccf19ca2f3c2c28af117f21fcc1e58081043a158c30b8b6b071a2eec5948bc711022b6c6028c0107e20f9421d844519421fe42b0881d10b221843f187110e2e1bc40f28586843b07ac30141e58d6a0cac0f4894d15c102063f687eb058a255c3ec8201154a2224335869b143901ee0f2808112ba11c4081861701b201ec00f821d06620cbc58a83f307f221c448c89130c5e0b043f689410bda13b44a041e581022ee43f3895d08e2040c47b86170a02152c5b58a2f014e2cac5e387f1071a2ca45e185d50fea2f3c5eb8bf907e630141f8843b17f20cbc1968385064a0cc4199895b137617246ad817d06b60d445bf801f043a32546ce8d4b115a1d8c512867b1a1a0b0416187ed00ea01f466781e517da30041f2844519421fe42b08441065603841488af888831ad42c386f10e2e1c4464586bb164e3374419885910c233943f143f98c2e2c82148c4f30999020603d819312c501ee196832f06fa193c03d8393003e040c10e8963066222b423a87fb0cf628941d082c10586212c3f687d900ea01f4428885300520a443fd8aa30cf60e84014808b115a212c09b8081040a256c2aa858b10e21be4211842908a21daa148c95d08e2185c06c85010a2a071440f88230d360b74358870d134508161a8820504fb2a240ec421d86620cbc13e8a25058108563fd85551092208429b42138d9e16320ddc45f08da17a20cfc499094e125a081c103033e22b44af84a30bfe195c2c74155833e128c2e08657157a1894154410392c605544ae810305320ada081c21302aa2574148895b02f6258c00f832d06620cbc456864f0376257c3fd88ad065e0cc4238801f0b82170c22087d10cd62b044c78102837705ec32787fb12c606ec10e895e842705544ae896304260a6415b421382f60cbc23a4155915a258c26c8333065a0a44197821302aa) (ReplayFast.packedGroup 6 0x28ee331898e945b06a40ac467f8726238c1be443f920a19fa1fac3f5087d262e3cd8031131528a623385d0943f26441724513961e144c5864a1d88d21d4a4e4c9c906f928661268a5c941f20141544a0b81c21ad23e3cca10ed332dc4bc45c188c211ca21acb91172625ec0c18af9086a001421587eb08f6126431a87c68a2b1da466c4397814a1454161432f872e0cba291c6930a45035e4ae85c101ad281e64087b093eb1e7453c49f399e634124f2c6fd01f224d20c2cb91030a2e4a3d8c7310e6e18aa2adcbbb0ab625742c28ae48a47148c3d849e393ca1d624d1c78b0efd268604d80951519190e3218b90933f2aac6b7499b972216ac5c9464d99b219324c5c2f50feb118431e44a385ca117c249441d8946020c20e44f390221704279443b8fea10ea1e5c3cb08751fde3fa87f6886f0f2c3fb4309861210da1fac30907e9206e593881a93032c9c66f4979964e33721efc3df1655029e0538b2a87e3301c1f84965973a2ca222dc45b12a900ae48f802a833f02b40cf42c78f761fb43e987d1058e25540528a728adb15b44b0448189022552051c0a312b10aa639082a886670ccc4b1493f913e2bd248bc0b5122d24a61cf8aa292232a9c4ad490b868a227c335852e868f026c50742db868e0b6a15bc2b712c1236634e88d88a1314244ab4121823e0482476c08f010a1642470c5910dd922fe4ad89570fd610ac5688aa10bce121a07ec7bb1315013e4ab80fd009d16a64ad862f0b5122f60558460915301cc05048a58d3e0b1244bc3930ea505b64aa87d102da100455e48858e361ec2441c84904161a0a2a8c55105ca0e241e7820b1091154642985511091050e12b814281af035c4ae414192b20504450435b86b6076237dc96f0fd21bea43bc7d514b521ce424884b12121a2a224cd9d08911c46516871083b307540ec8137154519366828ced0c991dd612682dd15da08064e28ad68287050c10044eb8c42184c26d44e789d618ec27384e3091d1dce3b9877488bb11e422e486797da1bd2043c08712ad21065e78a9e889333cc22447758eea212a224cd0514da111c2248829805a34046728cec8783117c1c483c105c914b629683149047255c04c8b3090430b94302c0050b9d0f9630283e482db05b44aa481f911219ac41348198dba282c36a47a38712212a03ec67b00f913863f284e08f3f213426d84e30f9617a211cc23900511bb6560830305ad19a63c587588b0f161c376465591fe19521e0c6730cd20f020afc15f13021e8a1c6c38d1651014649380508f3329f4594476b996a2cb23b4cc890da110c64ad8b7f02fa10c2084cb0f02122c32074c2d701d214a238bc7170e2105860b0811f104d1d2e428867110951cee05a8099013a27f238cc43d1ac50f7602d83dc8e2f167c38b429d995232ac38c829c8103020426b473992b62dfc0be855a8e032dac4ac895b16fe05f4311428d851a2cb2368cc9d0c551a3e1c980f683ff07fc250467d980a0fc21d5cd6b10aa35b216dc3ab05b607ca330cb9b1651196e43b8a1910e519365368d01149200b43804643886a2e4a315ccb31659188e35a85868bfb065c0cc82d48be7011c02286d68a7f1f4429f41b38366267c0da45f18b0e2f122f6c46d0925167e2c386f08b1b1bc4572458b99662cb466c456d91c627ca2b1c66b157d1566676802e864730041f241f383e60c8a29fc4870ed114ee20486d88a6b1fec45686888a6735ac42a8d6c8147167c2a3857a807b014c051803c8a3305dc16b842706c90cb63358889065914564a6846089e714ec2a88536891717b4245441791ee23ea108c211082d13be23d848e85db23fc42541f783ee0bb419144e58c2a2572270c7bb0d4a1eda26cc46105810a0e141846089930b7444488f708961d6c2348ac10e9112f616b849f88fa287a1a8c66b111223dc413433387320cbe1c58694865b152441843258e661cea181c65f131d0a463c587568507015407980bf0f49088e352887e82ab03ec079407d8c4a26ca00fc01f12b2158c03e815502f6257423881e592ba23dc3684155865e0794181896312be128c03e895d08e2007c4ac8563065a055414c872108a20df455e853f163905560f2895f003e25642b1807d12ba11c447b854b02aa140203ec30312c60cb4197807d05320f0c1cf830312c60cbc0f2895f065a01f414c83c30742128c228849f003e16441eb820b095101f61818963032607944af84a3093e0c94196833106660cbc03e895b137616441ae80ad0606258c00f89590ac622b4445829106a20254236878b0726088c34a82830b610d46251849f0b222564445829114ca086c04a846d0f162a343aa84bd0cc613742bb42838fda15f203ec30312c6064c03e832d10ba0c0c197833103ca257c196807d003e25642b188ad12c602b41c9869507422564445835111d623c423682830b6213243f689190c6e002203ec1e512be127c00f89590946158c445865707f2153426c841b10e212f403e854109c913762a083b289b3007c4ac88ad03ca128c24f8657111621fc2b1854d07f2106c25e84e50a821892264c9590f9612f4299427b99ca1d8c13d4303915a007c4ac895f0e462414181411982322c4224bc64d0ec61ef2168cd5b1aa225946af82d083cb007c4ac81e512be220c48f861d0c061734312855e8903101c283837e8883))) (q (ReplayFast.packedGroup 6 0x5ba0aaca11113a209c4f8865d0a8201fc22882e708060b5436b86d50f5e03ac04584f90c5a072c1c440c58e42227441389f10a8211440bb84030dae1b5407588dc81830e4c1b583a1132a0cdc0308a9305aa0e9403983cf105606cc0aa81b480c3015c45a87a5018203140304091840a064c001889d0cda024410786310c6a18ec1398297052a0a6455a87fb043e0e4c47b88eb11e203dc1d0816710562254429884d0f921f7c3c2899909ce2212139c89d03260ed433f87fb157e207c4498079109e150422886ab07d102463f583b501220a5c14a8ab5053208140c980030cda09cc1c980f7074226540b5847d0cf61dda139c25f0ff62274336881f14a2047c2a081150ca223e417380570f4a1bb42078a67095611f422f89cd05ea1e5c297416786ba047c1d286510382015c0b3421f8ff6227455f8a511126213c355856f15561e142718871151e182a03cc89313e2213c355889d14a215bc555878509c62a3c438860a804b01e4012416b84be1fec55a8299113a0d7410f82e70156015c45a87a50dda103c2a0857b079e04340b58124843f1fec14c8295052e2274230865105d6047c4708ac1105612b4510416b8b7605aa048c7fb113a226c1da81930cfe081412f873505ea1fb41e183a10cda209c52885410122236422841f781ce0e22048c99901ce024404686ec81cf05dc4e6847d05ae2b041fd40039136097c257827301ce18ec318820f06ba0ed444581f7032608143368003052e0a5414c8ab508c2194419d812f023e1fec19e82a3112a209c18087df0f0a0e4c24780f701160e7413e40039136097c1da84af04e6039c10782050326222c16e866d07861cd423a893b0cfe0e843f680a90ff6209c4f8811f0ca2087c1f381930006173c33d835a87cf0e2423d867b005109ce1da806706262c12073c3b504be0d740738ab504e60cea073c89b04be0ed44458775068208140c984af05ba19b41e18735127619fc1d087ed015a02a43fd89f10832209c50887210e4a047c2a082d70ca2087c2c980eb01ce179c1f383890276000c2bc85cf03ea288c03f86bf0cb9164e1fd8389084e179a20cc995015a19b42c988270006273408f854108fa1944000821f05ae173c1fd80e708320f9c09d857903ea288c35f80d091371c7c3a64895912a226c44a88f1104d284e3c28a66938f1abc2af43e394261cb4059859d07c526ae30882a3112906c62898a1a80c3018409081b0930b23dc52648c7873e04d40e848878a8e2092301c39f110d17365e189c706450d061a283ec83ef0d040fb43bf8dca19841df896489771504413415583ea041a035c95702aa01a6034806b04fd08161028955144a12ea2e5c955094e18744638481071112ee10289550c3a0ed412f866d0976019c1bb8313033e290442985ad12ae12041c488df0fb20b2c3f68723135516b617a8b0a89770ed412f866d06ba247c25d8297052a2ad419d889f11c6200c413811f0ca20b9c33c852c897708144aa83b50976097c0cf891f0c3a19b41ae82f5132e016416087d9016202bc2d686030b9a172c134827f04de018c395833a8977255c102895504be0ed40cf861d0cda1204471888b1006294425d474992ee294422f472b82960b522e5c40d11222b0436b44bb8cda1c8c22f8976895f015c45c427180b20bd4387827e840b08141da8723113a1d24409806706ee0c4c25d88f90a82238c491866d0b9628dc1388a190b9a1f844ab859d095e1caa3a4c89d11c6081412f83b50e460d7452a8ab50fae2ae419d82730d4a26143a44a55840a097c1da889d11c61eec39186a5130a21ac554874d12ad172e44e88e30f76248c51b85cd0b96167436b8a55080614b2435c66d04e22aaa102c20506ee247c4488295052e19b44718803104e047c32882e70cf214b2102c91f04be0ed439a82f50e46255c3f68905132a19b447187fd062a22742e685cb0b2608143fe89570e4621ac5804b0591f2119252cc40b0e361b82102cac10409164e52c83890b252c0633c86ed02ee0fea57ac69b15e722243fd887e91db23b44944af1876e247c4b145dd8c0627b42ee4aed97da0fc256fc7d116091f1e0fe87c690f3222434d887895a704b41bf4ac994222b22565ccb710352b1644f8345151b19ac36b4a038cd61b82373c6990dce1b7a192cc950e6e0c9241ac2dd132d1a2640986888ceb1f44200852e8c9b352c4bc8cf1106a216432646658cea2c4a1f5c3eb151916be22f85af09c50fae332897686130c241f5477d8efa280c3bd460d8c2e18323a6c927095e138201ec03d08c9176647b844b0eb617643a64a7d8326099c53e880a92631fac4984aaf91ee0a42543c67b0fd611da1f2cbcf07c9269e2148a86852311bc14846818d02269c3ab4aab930e061c2b744638f16118c3ab43a78e0e0e9a411c097104507e668081f89127224c426882e9553029452e4aa78fda1caa551c44519412a7e020815a9537143c1724a9391f2064c16a846100de070c1c04a7f83260c4c3038a7d88c222a2050c19d01411d763c5875c94f7121c4a384230df929e61de82d694e7136c4b78893105529860a38a9485030e240ca83890aaa0a0252dc79b14b9295e44f8345105e209c11981868cd311b433441b383662572293cb0f0a4e2c3252ac7ff06050c2e0a3830a850314f414082e4949b0b5c4618543104d) (q (ReplayFast.packedGroup 6 0x224410280c10e6a0f0c3f683a1132a0e141c9887110da24644e98827006a087c2a0863101cd08a64ae84710c2a07945318abc806b0e24416876d00690816114825f15e2222c14c820506820e141c9822b10da0a6410287250e42089a115c9550c3a12640e7886d043908a64ae854b11ee222c335886d104d08763b6821d0a8e214c416421d92aa126410e82e507fe237c228873f0975089e578825f05ba0b0c05684af070a0f0c1c981930742000c335839113e2047c2a0811505ae089423d838910e20fea112c73508ca1fb411c88f8840b21b4335829915e21c94390825f11160e141c9839113e229442a08add112605dc16b8403043a0304427866b15e2222c39a87ed10e20fa448c83fb0d5608141c4421d92aa187410e42058c6211ec28784fc83db227454240258b9e009416c41c9915a2c8a0e0c1c1039206da0ccc4f913da104a080c7d1081a14ba001c199000604020bfc17f05b107363c585050bd90666001891f12c5049e101845682471e1422f840b039904064b187230a3903ee44588f70a962a0a078c5c506290246101849a80d311fc22f89e280cb0a6447082e708c2066c08a406388a212f2001c00312ba19b444588f70a96209450b882680c30534395400384be0ed40488a2500c601941ae800312ae01640788069044e08b411f8061052e2ad40808063156a01940018957040a0c1c4f4826f058a1e6c0cb8131149e080c07d4101847609fc136826b154a181c19d40fb8346180a078c00305ea255a048c0610006255c4aa81b10ee901e6183832e80c3227433680610fa210342974061876a0182035c203118d01864aa806300ca0894116823f113a000c4ab80590cda0d7403087bb00d6255403082bb00c501ae034819904760c1c4aa8ab5057e0ae435286d7081e2a94066846101f6065c093406180c60194112822f024608b411f889d0006255c02c866d06ba2b5c55a82f5014a0b8c0348061012201e411d8197024e01aa030cab5052e0a64189837506e2181c2ec8060818b065c46b4063876a018a033c1010609018e12f800312ae018c0338313018a0c1c02c835d01e1073e203837f0276289a090c8e70a3611b44d440f185ea296c0348269044e048413f40c58006255c0318067062616b4409866d113a05540628063060e000c4ab80c10f76019c44e80590cda0d7417a8069045208b411f823b04e21a6436f40c592aa18743e8840d0daa16f425380c50f7224042a083cf05c9018e12f80f10006255c031888b01e219b43e8840d0a5d07362dc857880c7289402c835d132e0bd41378269058209fc19d80b1015e018c39540f181e225520d8c927138d066613f86990e1e1b7a037c19900dd03c60018957018208141e180590cda097c17a8aa911161f1416e86e707421f844ab80a50052022c10180f08183097c4a1400381820a6400189550932187424082050cda0a5c44581b11026181c3f5816e8363064c445866d0ff61d241c980f7074205541d6416f82aa117c173848f14ce11ec1c483c10d06150416b86e3131d05562a388531055048611d822b047903061da80c0818b167448740c18006255406087bf0932187424082050cda1c7c3f281930b96031440989f106d60e844cc8547111620aa062c66d11160f0c33f83a1110e0a22060c0030182097c1da831300ce16b4409888b12aa126430e84810cda1fac06286310c7604844aa88df0f1611ec3ea87cb091e136c3a089f082430e244f8882b06d6151c1d082e5078226644ed87450e821a32062c955093218742408915071227c4415836b0a82151c1d0899908a21d143a083ff0a2d03061da825f0006255424c861d09020814336888b0786064c33f83a101820b2c3f68121142e214c42888271332194c2a080c508a1048633687fb13e103161ff837e818312044aa866d0fb223241c487fb13e101e614a846111f2015c3d2840f00f10246138896880f31e5c29740039a96226c12f83b50ec6339468682051b3a19b45e7858503262fe40018c81113a02444098067060e0c4c6ad88f90b92333c112822f024601e41b88299156a11841738057116a1e945b4840f145e029c00587f3086e030447b8bbb00c22f1c56b82c517b62bdc3f68bf101c219f41df81fd15b60c8c64486bb194625e43fc8cf10ac220dc682885914da21845248d631ae6159c1fa87650a9e35bc6af8d4f005a34046768cd90f622b9437881b10a82238453387470a5d0306173889d0cda209c4f885410d3623842418463071101e6001809100ce226c1da831311f20894117812304be204c0c982050cda0d7439a85ad12761fb417180c5041e27b431886350c7601e40aa839311ee0dac19b806105aa2a4c03987af0b2a06cc0e7816f024101e618988f9102622740c983b504be17640608078818b226c12f83b501220c4c03385ad11f224ec17182e10e6a0bcc3f68003044a08bc09182ef102622740c982050cda0d7413980c5072623dc1b58399066e0c9c1f4806108a20b54549854100e61ebc2ca81b3036a20ac0e681cf024207b442a805f12da05cc13c836e84e7226c12f83b501220c4c03385ad11f224ec17187350fda000c112822f0246204c44e8193040a19b42ec80c1113a19b44138add14a221ac4c3854105ca102c36a893d08fa2b020d8cb69113a0f3c41584a910a62b8c0d8416f80be) (ReplayFast.packedGroup 6 0x150c087423f904e20bc11986b0847b1c34537423b979e1c4211cc7eb08f61e0a0afc15f12b1027e17b82f1013d08de16a880b154908d64aa87d10b7908be6408324845b159c504876515e20fd202fc9590a62017c54789d880bf2564298805e83070b8c4fc41818cee23020bfcb911726060c4ac879312b606040bf42278d3622b4113422b8c6225ba114c67b163d089e33d87eb0df10896571895512ae2be44ef855a843f2eec4ae8bcf0b0a163210ec40b144d08364748345067503f634c80fc840b0ed406041fb88a223820fbcd6305a107b611a831c83cb11842d641e191161fec09141d58ac220720ccc8ff0a1506362a08801104d062e0c9839903c207520b9c2dd08c22aa20b7c20d0641000e001869b0abd05ae2e382d482ab23e4161415188d20792098ca9d0f1617a2091c54710a61a0a07fc821074903ce1f18aaa817f1c7c4758789157102de1ce82fb064101de3ff8a3a80cb168c2bd40038006247c4b1405f951e15fa001c9270005015e3c48122809b02dc16b4003923e000c4ab82f504be2bc4026831106261e6c2d68acd058a2ad4230888b05ce2a94207816f12aa18742d885bd00ae262c43883bb0aca15da02bc66b0a5d0136001895704be2bc44328057052a2ad414b8871122621b44348919009a015c12f8af106ba2ad419d88650006255c17a80590eea029456b82e10406013c07980ff017e2a94230812f03361e540b9811502a2169c03b805f031606341a58348809b2554026835d04be2ad419d82f5015a0b142d889d314560ecc13a82eb00c901360aa80b10f36255430e835d00b2274c0b38341045217f40988203022a0484427804d02d614820aac95504be2bc4001895705ea0b142d889550c3a097c578891910da244c438835d067621945158121068209d434181fb154a05520b7c40f12ae1dd4171866b0a5d05ae3e5853082cf1f445154155823e1942032caa508c1015e432886d0006255c57880c112aa187412f82f5058202b44cb87d900ca2bc400189570182255412f89970fb20bd416080ad00ae0e4c1c240578c3a103402b406580ca0e141c98a65134200d2032c955039e101c1f688711589015e4aa837f09ae1ee43a18035039e0d041b44003923e000c02b831300ca0a64230881312aa187424c84811116059c206837e80cb000c409830700ae01944aa861d09321204183881315e221c4489886910ca24644e9816b0a0a146c0aa416b86fe116c1ff84cb08ce048444182d682cf141401a8a010fd605ba0aac0350d060dac2a383a10279019603289550c3a1264240891310d2219448c8883043a1d04090413d88be0944172406592aa187424c848108a20ffc1bf8505071201944f887430e7e145a032c7450e82145a02bc00306260c4457888f900ca015c00140fb91ee07b2032c25f095e119202bc66b113a0c4418988f91026097c5788871066e244c48c89d300ca0a6423082e700ae22d43d2840f126a1b5c3e987c90f2e2b5c3f6816f027a053c0898a27033217e42fa85f708fa0b5c1f9854113550196183887113a62464434891310262274335815506220c4c47c825f15e2030439a893b0fda0b8c48e83e90dbe117c0b584510aa21504441847b103e0a8c1b583a1005220ec29b85fb0bfe13f428782928007000c4aa825f15e201941a0820510e2244c4368869123207dc12f888b12aa187424c84810682064c07d8295156a0a5c10f825f1116255430e849909020d0417381670436274c22f87eb02d5087e230865105d604c408f85210aee09041ff845f13a60b5c23e84670bd2130c428879f048e128a07dc193078619fc23a83a114ca086c17280fb133107de4ae822911ee07da0fdc9d3045107de3318a5282d7123c533847b05ae0e24441416792aa187424c848110ba19ac3a440fb85be1fb416540038006257430a80650eea097c57883411116152c436857712ba23dc34188270516198c083847b11fa11bc2fd85ff157a176c06381fb09f5000e03284af04be2bc41a0820500060a5455a829708c217f41758871122621b44348865123204c4328811f01f6047c48c886510da244c438861102d503ee0b385210aee2514120845f0cd603ec1c8816b08061b4c07b863105ae0e841f98ac30b7d05ae3358391054603dc1d08853109a136c35587df14b22662098c683023e04c42b881371091059e17589d302ed000e12f8af111161cd43f6820507860e844ca806505ba0b0c05684af0682000c438886d032619fc4e9803507f6059c12f8af100ca1dd4436820511161cd43f683c305ba0b0c0568871032619fc1d08995006a274c2fa89cd08fa089a0b3c945023e150408a82d708fa089207dc65f131d039e4ae85450ece08dc0ae40658cd608e4335889104761fac12f8af101ce2ad448c886d122621c414b82950cd6224410280650326039c48c886d10e219ac44882050c2217e42fb8155043e0e4c07b83a1132a26640b5822d1239019607d89d302aa08ac032866b02aa064c10786310c6a087c1c988eb01ee059c1d08a7313321f2452c406587e608bc55f882715562c1c08f87d300ca2b5c23181f68477257447b854b10da209a11cc9550fa221c4487422f832619ac1c980f7074226544cc816b13aa2472115c0ad045605da116c74f121908ae175854108c2015c45a835f0f49039e335825f15e2))))) (q (q (q (ReplayFast.packedGroup 6 0x1e44140405185ea0294028863d058217744b0460191122a344b045ed915e1fec3c645dd8d3e29d20e8c17312fa074439a45db8c3a257a2ecc5d90bb60e32281c42b0a05176e2ae895e8bb318744af424d85ba093456b45cb8d4e2a622e3c5fd147917064ad8b7d0f2615a22ddc8810cf904164e887a5020a255211cc78b047116e638f89608b63060c49d44a58702272c25245a9828a291a2d3c34d06a625b2081c1030de108d64aa840d0c3a059c11a8ac08b3b22bc43f44c9924e25fa062c30f018907363f581cd099116563fc8815137e32822c9ca3512ad136617a80a509b1163633d82728aff07a435a45038fd6140a076c2dd014a119416280ed13a115e60a187f489b325f41ce84d88aeb1a6c4a344a382f61834251457392b604d451c449f8b5a24c211ec23d0e1a102424f456d90161cd22b4cb870cc10f1657883c48047130c072802289bf1fac26f80628acb257c31a85748ab7258438f856e8aa32f6c5f8454d90ae216c4b74545992a1cdc368453d9166130a1a0c607068114ee3528af28447222411144fd8ff60e241728667157d13be22f84ef05c9081e4ab847b09fa081c3bc41eb92c60e7c4b08695096a1f440f542778ce62b6413b83cc8a6f2bf447d452192c211b433587d107d21974393867e8a3b0e243b941c1952a046c0e045199226188443b44b7896e256228bc91f12c5144e08987028a1f027404c88fa8a17047c08d857689ff17044b144fb825e2352273c9570eda20bc49284db0c62273454d84fc89cb1dbc42243058c2613ac182887a89c318d441144d79242255a25cc9070c7622ac25c43a18742258a265c8af1631132617286530842140a261ca6b12b512f61058450897724244828694896f10342bb4401880229d2231c30708c512ce4ac8615137105464ae861502a112be5508a1e894f0b5c3ed89a68947064c4ae449f93fe1b6224dc54b0aed02464ad814d00a6024212cc14904b226d2249c95b083e168c22a41b7836e2572246c7eb0cf625d43bb848708fa1f6c139448988de124a181c80f060511fe4ae81930b290e564af817b032613941ca43a190060e82238c8ad0e9504ae64a8ca10ff204ac3f14463868a093c4f4445d91661172024c26700910e8647283a088bb195c2c7445b84aa083222bc2671299097612e83ec889f0c4c230443f915a10fa221c0030682256221cc4290ad510763568a0e87ab258c4e4838086f31f44206889d1405003e008800f00b610ac57589b4832b23ac427819486ef256c21588bb09210afe15f86de820707a408142cd9436110c4ac423f87aa16a4563418192c2025404d845f0e461d52041c09d0136277c289895680432414010872312be19e4471802a80431c8c0108083010a1f6a010c3350cd6204c4af80210302247c4af4181931e14b2010c37706f20c4c18888f9047e0ed44af8181111e15b403f87af0042248c25987610f6d008601087ed06ee0de4189831111f21ebc045848c83030b0c16684b3030108fe189831111f20ddc1da82d505ce1c8c22782dd111e19ac22b888f0cd6238c4c38439111e19ac471898706260c4416a82e710262564474823f12b6223c33588e3130e204c3ad895914ae257c023856d083a0ef4234830305ad115e44486d6889f257c0c0c2c3124606042964439913a102c42f423f91d20b5447c89d100b6011c16e888f0cd601841ce89570fd608fc3648488883b25741b6881e859b0b0c1668923154d106616b842511e50f7e1ef8b91014e28bc5b58b69135a2e4a1edc955008e0f6a11fc139047d03ce079896080af015c4ac44138992258202ec05d12b909a6042826882e709340b943eb92c21f441f541cf839e2562034c06912c1076622781d8881f1144376423785ea1fb433d84cc82f310e40bc406180c208da073c0e712b1072640681c887ff1c7c270432d91ee0cb21fdc08d083905d63f0817480fb020c03e40918122256a0c0c7ff030103f638f80fc80f301e44b143f3860e1a221a0c24f06810fa6334896087cf118c4b04291852225821f1caaf12c10efe392845c80a301444af43038e420c0a1ddcab912c10e864b18601142a13fa05fc0bf12c10e76130894a872b17744af4191832222a2131c2630b8d0dfe392849e85f3060c17c4375877e1e621b7c8ad0b1d0d7e4568af486b70e24172867310890d2e0bd839311a20df21a4c53d03290cf64ae8abd04fa1402197c17b0742234c327432191d623c44b742798cd60e42081c10304f104860908954863b222c01a43058caa212a180c47b0d0905d63f687eb0c3626f209fc1dd02ea04fa17dc09d013222bc54542e392ae1094256865885bf05144ac42d1890e1a6c29d892c857f275c36d42bb885222cc266407d915a01f215cc71f0e9906de0c98a89036d0a4e37e80c712690a2e4ac861d0a990a26578895e82a305444ae427d872623941c2427996fa256c4ac8b690f26188a13ac811115e15a2139c8bb15a109c632487bd072a1d8c668405d8b9e0b642ca805d03a509be45d884284db2a7c16c416b84ba05aa020c89f008109ae317863709c509a62aa8966804b07c42e78025023a16520e8c66b111212da011c13703a100860108023058109463128518848f047c0fa80470ae605620bcc1e90f9a2e1c330884082c320e46ad404192b205e40208160838f06f40e38756821f) (q (ReplayFast.packedGroup 6 0x11bc234887110ca0ee4087896310da21a40ab832d0271035e438825510ca19ac15f895512be257447b886d10d2035c095895d11ee047c40f412b81b2256c06a823104aa097c14984511266117c3aa40d590e20954432825f10d2283c14980d4821f247c4af40d981b2247c4af40d990da04144ae825f04aa219443488710a9203642378487141e0a4c08740d984aa21c4434886510da257c09587d304be062c4ae85430a92244c48c896304be0ce4198833504ce21b41dc848b090e03640bd85fb0bfe170c08a84ff101611841bd8175081e19ec1eb82bb040e121409b820315f5062e49a818b01f21bf20c5c25f04aa25742a1854911ee19ac149845f08a21d520abc95d08de11a44b188f7048604e612a866b0dbe24d412f8267141e1bf414980f905ae15d41758461058d04ae12a866b02721b7c383810512ba23dc335854905ca11bc3c5865c820b257447b881e81df25742ef85010c32122a076c73d12c5039655e815081c718ac3b589bf0e6500ce01982d481bf1fec34840d5957a257a003c2cf056a0acc15685a1151e001a062c1830fa228144aa40c390a60d22059c255076a0cea02cc3131529014e2a188ca80a3227409140238ee2139200bc959113a100c2bb4015816a17ba008c95f00222bc400a88ad0d36196a00ac3b512c5004600a80110fd6030c0598ae103d21f34053800b00a22f243f88881179e257c30b8adb07e210ec4ae858517761884309861d1b3a22b425c801712b61c0410186f10dea11142ca853517f2087c64586bb103625843fd8ccf12b6356c6a585c904f601642d481371092214c28d84db00a61f2c38485e4802f25844b1895f002e008c1758011002a12e4456867b0fd61fec31c8a130609008e31a861712ba064c189818b14c204dc29e401792be004400a89eb085a12e433d87eb0c42184c4b1802312c22894062801705322acc06f886310de03544db40df8d3612e433d859d04e60a6c27184ed11fe160a062c7fb115a19ec3f58963018a258c1888335093d0316197802907ae212c274847b0aa6014e42684db09c61f2c10a40238ff61e3a00acbf912be185c4ae8963073e064c0088ce501862f3c0288adb13d618740598ae103d21f340538bc91102002c3f888ad002a18d401184c3154204dc0e981e300a60bac185830f0cb6193c07b842d0c4a258414c839302e229940e6401592c625740c983f108760c8c222859512b61c04062806b043e022464586bb103600540488d7b004e36740a18ccf19021ec4326405392c60e7c4af861712ba064c45686350046130c09b81d3154200444f58053001a022422c846101ca037c1ea405392c6064c00a82e712c611741f9847d03d6141c281402392be18d430b895d12c6064c4f580c500d6022c0448503002a13042628143048a258200ac96308c20c3423940118a6a257c49385f512c6185c4ae819310e22194434886d01da004423a830b12c20a5423080d5150e0242008c95f0c2e25742fa892710e22194434886d01da246402880b315c207a43e680a7179222045e78adb07e22fe419184450186002c3f8843b12c6064c31086130c3a258466780230316004414b829508c21e6c405814300a60412008c12b05ea097c06a82cb002a004418887d914e2110c12e893f109e0682011c67b0fd6258c4ad8aff154211dc13985af05ea097c4a7829f00460a641d6848f11fe11ec0ab402395fe1fac16080e300462424114847101dd0686276896882571d8c33d8d5b19ca36745898701043e352c2e4812a8317185c4ae8193147e0c4c08a40d5931603520abc69312dd03be23d812481db1fac4b18193028a0cdc559895b06fa193c2158961072608a433d82730eda0c0206fc1a50c51035612f879b0b5a079455980550209030e6868961144a257a059c0b312ba185c4af40b392be187426884bf098e134c0fa80b312c60ed429a40b392c625840618a25049a02cc4ad8535008a242c12a8145028203b2061c69b14e901460288b6b0c3a257a028c0c300a2185c4af40518bb60e3402889308187257430b895e816702944ac82dd018622cc16d80450c6a140c045847b08fa06440c98961016628941758253059220d406f80ef076a2bc44f780d50316236c10c809f10f6076444f81a102ad030e31a850308fa02cc17584610286155429e40b384a21894332405186ea07a457085d912c6134c25f895f01c22bdc0288299138a02cc12687e5124e1a943db40b38bb2258c0288961138a0a641ba80e115ee0bd451781e915c2134c26885db12b20e344af80a5099e0ae405981d101860b1434f8a7483a30a540f48ae103a20a6448b896103d22b841ce8b7d170e19844cd866b07d107462e384608167225c452860080a317642ed895f00a22bc41c68963076a1fec3c7405186ea038457b82f503d22b842ec89630bb60e344af863500a20dd40708af705ea07a457084bf04c21cd44b0892707fd014602885fd04b6128c39a405186ea038457b8a2f03d22b8426984c7097e13442ec89630bb625641c6895f0c42184c26780510bee0644059898d0cc22e1c5be85ed04be081430386af07da2b144b040b385ea258c2f686070166193c18c896114c20742059c63512c6029412f82050c0e29c452e832f115e0d2c4b086470cd6172c44b8abb0f5a1ea439680b3151a1b7400488c30536) (ReplayFast.packedGroup 6 0x107455e82d70a86057215ec909073e212a15dc95715ee127436742b78cc227ec07042b58b3e27ec12642b388f6268a157c89d12e5078e4ac889d03c50ab61d9861d0d710aae4b1864f12c20a642ab42a987262a0a036c2531101019e18f806d00cd0a962bf859e83c7100c0f142a18cd61eec36f40cb8fc2032a00ac01505fd0a7e5e7858517ae2bb2070c0e10cc225944d78a0a853706b45c389650b822dac505429192c20a0633588f715920ada0ecc7e703b109ee3548536825704ac4b0424b835a092a139ccb912f109c665b898084d311142ca4265888a328a0fec1fd0b2909765f7832284b70f7c5e3425787be2f22005c3df0015029e0538bc684a7029c5e44251814e002a126c2cd0de109261668bc483d307a4372424783d21f32070c0e10dc9024e4ad80850126023c4578686847f08fc4ad41eb913a07aa062c7a101890916493853a84870abc15582b509da1a644b8400f84ae003a120c177083105e60bc83e4839f024c1344147839e255206cc0d912c1030e40080c280b3051c02c42338ff60dba118c08507f5087e25289628433063c27d4215923212e2024c0b10091084e351830280fb021403e40778e4201da103c69d134d005604b801483ef179c25741eb8a960e2433588f7106100f612a83b50079078e4ac8615093507663f885bb079507465e785850fe5073629e895a835b03843e641ab979e16142a841a992ae2be44ef824a834f000c16f41a592b618d41bb41a1841e11520c5ca9112b1060612f8ad682db13b44b788a70e05057e54b875882b325742e7847e800f18bc003415785ba09541624139819a2522084c91f021104ae39182e508be06040de877a82131ff4456869b111221fa083c95d032e28f2074c0e912b5041612a846481d322bc24840dd9502242c0af40db803604243a8851e81b323dc10940d792ae109431a84d681ab1ffc15482490d2d033e08d895d11ee047c33588891505033628986f881971a6453d40bb92aa10343dc4057924a2aaa01bc95f00ae035412a866b04be0ca419c833504ce0994436886510d221c41dc891f1232244c4b185fd01760e4c475867f01ee118414c8a0f05d6032c066870709da00dc05d825f04aa21c4434886510da0cd448f896301aa099413385fd07720e4c07b867f0532283c23082eb019a242419c86c50e8e1df40678479090e2174494857d04421dca067c2d7123e258c494857d026e1ba42b883650bf2142a01bc6d7006e19d420180cf12a900de16b85bf006e13b43858709008e228454785470b661d9c0f881c0806f2554309803706ce04dc49440cf808e2282066c0cb121219ac36f82930e8e0b5c3be847910ba14742be40cb8e1a279205dc91f01aa095412f832906720cd4133886d10ca21a443883b9017619ac4368865124a21b440f8255090e0ee413380d504ca0cd448f89630bfa1c3422f852112aa21c45078913123219ac19c886d10ca21a408f80cb023e0994133891f12c617f412f8339066a21b44348871125204dc105867b0ae2202c53e82e912ae26cc16b40cb8c9e118414c829705d615c40e383e7155620bc09b877d0d8a0a84276865105ae256c1fb862f01d102ee49a866b057e255402389630176118414c82eb1142283c149848305ae0f9c49284fc817724d433582bf12aa011c36f89630786209c49280bb06da120c2a0890908be0b1c228877d125e251a05dc04708060db205cc9090ef9015e06a82550cd60ca419c833504ce0994436886510e20ee447b80570e0e257c48f89630bfa02ec4b188f70cd6059c05c82b708220a6455b8a2d06f902ee4aa80bb12c623dc33581f503e206a44ac837d0a960a6441883e3020d02ee05d88f70cd6294a05dc959156e056402385f30fa602ec47b866b05320f8c492848681770df44138925034e06b42a184870522283c392825112ae02941e280cf01ba036c0ec405792be219412a8871126a19ac15f8955008e1b7c3e787d311ee03541948339066a099c132886d0772247c48c89630bfa015c4b185fd057a23e41be89031141015e06680cb017607d40f881a9080a25641be854b08c20a644188767141e0bac12082d700ae254a065c26504ce258c2fe8255126a19ac15f8955008e1b7c3e98339066a032c03981ad0356202c07b8571026e24a206ac2550cd60ca419c886d10ca21c44ae88f701aa036406a895d020a035412a866b04be32041948339066221b4432887107722b7c57180d6820b255430b895e81b324d415f8955048e207a06bc709054a257447b866b12be246430780d908de175c06b848681b3283c3b18ce517721f9c0f487cd014e2f1c3f8895d0e1a1c1c52588f70e6e325448f8927123227dc30a85f91b3a34345fc80ef12b22dac3cc84370a92150c1238881102e121c33e853301060efc0fe82d704a232841fb836512ae2be465b895b0e02016c39c881b02fa210437a8ae5103a32243d883251302336c6788ced1a0a3404536802d088e10f443e8b7f19ca2f3c2b982711ab607da06bc54d106103564ae88f70cd621c4082812b12be17fc06b811f0a920354507870d02da2af422f80d912b60fdc362865c825704144ae88f70bc203544af810f9232244c245410592ba23dc436846f020a257c48c891301aa122c243858904660cb2082c95d0ba6035e436810481ab257406a895d01ae))) (q (ReplayFast.packedGroup 6 0x1fac11440e79226186444688f481bf1a6c06f82e480131fa448c86370011037e2438936819f016c11b40c18496198205ec20115a900b601685348143158441940899902043a016c02d076a037a016c02d12ae258447b837f0cd622244b587fb0426039c10a8a4d095a1aa41fe827b08be11bc23d83e301b21c9c3e487cf058e139a016c0df014a080c4b08165005a115c227812b0c0e02240508813017a033c0ae869b018222241e540cf8cf622b4266402d82ca00b407a845712c2033c4568461046e091439a40e78502039a07ac16512c2115c10180a504be00b4067880b08c202240508485017b1fb43f58175017a03d20b2c95901f625820b1c78b08de0f8c06c87270b6105761878443062605ca016c2810059033e0cd80ce82a32c3c293851b05d904ae14080e6824f19c438383cc822b002c3f881d11772096a089cc81192a1cdc3e3410f99121512085cb0f0a4a2c3207cc8b30cb503ae64a8aa301d503be6458c9d051903ae39b876881cf00b406fc9630b8a0e8201ec80900ad00b60758959005a00f40018960807b00b407589590de61bdc06f402d81d625644458615005a05ec0c98535007a0e544ee8913123221c4434886d01de258201ec535005a064c0cd819d12aa03ac4ac8a31008e031c44586150a9625140bd89570d3606c44778061014a0a540008311007a265c19e896101ce1ca2077c9590a9623dc073815d055e23f424586a081d700b44aa805b01d606740cd853501de03ac29a802d033606743fd895500b60e7412483410d5e0e3444f83cb12c103be26c839d08c209244ab88b104fa0e3444f8961000219ac1bf8427149903ae016805b01d6109c4ee89610336255429a82ff08c20674124827d0d36064c0bd821505be25042a184f3090e11bc07740eb821600b40c9819b033a05ec4aa805b12ae03ac44485350d36202c17f824912c20e5c182827d083a19ac0c183630a5e031c07c810f022608441de83b908a2287207cc8890cd614bc063869b115a1fec07c41138c2a054415f410b924e08ca07cc4410b3a0842078c11301f21b52075c2dd05920e5a062c16502c5030e1ab83070165014e34f8796805b14d4093895512c2014c085811302222c3c5c980c308422b8c123895503522be415b8957192a2fe401687e107a500b6667876301f62dac016891f01e100b66ce8d4b12aa02946868097012a0a74571802d0d360ddc0ab8c8080a72584075812712aa25841ed80c517f2014a075c0fb12b1030e07c81130cd623dc061830f01d60c44189844f11f20c8c2d8881881d7110c4448a83064a1b54109854301d5030e33587bb0301014e0be8c951a9603ec5b5812b01aa19ec33588f7084e0dfc1bd88c3149a150c0618053112622640ca845f071211bc23d865d0d7a1b0c37f88b70a220454355412b92ae2be420b895513be2b8c0f48ccf0cf61d8c39b8d0d0cd623dc04d809d07c604ac3938d9d0606320401641158bd61222062c66b11ee0c3c12f80c50cd623dc40983110626113c1a38abf0632117c1c487d308de0362062c88907ba097c33588f711122a0c4b587fb11f6084c10a811f0a86117c23783e308f605dc08a81cf0cba1c9c3e787c9018a139a1eec96b11f6255c22f846f039d0f6e4b087bb0cd623dc38f875d082d0f4e34c89408303044c07c88890d4a1b82075c0eb111e018c0c08956878b1eec2ad432582260c92093c7fb12c219ac47b888912aa207c5298925023e150c4ac8127060e0f6a093c135073e12d420988cd083a0f141e98957024e0e5c456880b10f10f6e456887887a7249c52180fc879723dc33589250f761c7c48d875d11890f1620e837a8167051405942ff84ce22d2108c91b0dae0f7410883da82ab0b240aa425392b22da42da82fe8493181c40588b480a7200402940e381c63362116cb87056d00b66ad85c919ca06b412882530fe210dc40b8561103a216443083ef0492175433e8acf0ed233c46828a6d1492358c6b9822d0a9e35bc6af8d4f005a34046768cd90c56327412e8c888743247c1d0425d979e09721dfc48f0afa1a2a110c67b115a212c11083d6819f033c08a43b9885229e218ec7fb06390e6e4b18307076a13fa140c28112c10e3612f83ec870719ac4c2416f87360bdc0b74273954609ca156cc8905590dee213806286ef1fb417a894084bb17c412e43758be2161a1b7c9750f450b7e20e8062855b099416f408d810a023415642cf85362df44ad8af712aa2b8424e86cf059d0d9e5e785850e2d09ce3b48a0d04e50d962c285cc84bb2f5c10ec25d0b0a2ab20bfc959113a29dc086821d05c9006e00d817e839f0bd40528ad7159a060c2f4408f811e021446181ce8697256408682e5081615ea004c8ab120e00221a4c9590c2a0f4a19cc183058904ae482812a865f322c398432581f21b6a191c25505ba0c661da8154861f000c1ce8958861b09342cf801b0c850c16230860883ef255c21581f70b250c0e12a8834859f17c45c98b9112ae2bdc1c182ce808725640a28345008502ce1a280b2860307a42e08b6a85ff282c2cf429b96fa0a6a16fc76904e626fc64e404f92ae0bd402742db92c21cbc51442cf8be22784124407192b2227425b406780e2019a0f4c1e90cc225944d7857e859b1fb42f189c5058909765dc825d179e167a164c2550ff622b443c42bf92ba) (q (ReplayFast.packedGroup 6 0x62638f8acc830b35cc10840ef81de25820aec7850fba1f2c291415b97222e4c0c2818881830304122400f92aa0a44007413f92b62dfc09f401b8492001400d413f82fa0a92007c00f12ba064c09f895e825322242ce401182520042007c00f12be04fe4b1891f06bd0476243858c801f255400782908113190416b403d90a60cb2007c00f076e0ed4444869b0ff621d2008c11d027d003e4aa89610fa219ac007808912aa25844ae800f0d361f443358889007a2584444866b0cea1a6c3e888e305b6004201ec03d0532015c1c98ab10a69022640982af10ba12d4514403d92c219ac44483d50726249414785628023258433587230079003e11a895f0022003c0be8737192a22242e48d5b19022b841238bbb032a029c4ae89550b0a2584667876304e228945b58d0d03d22f3c0d58bc317ae1fdc14f881702261584419815b01121a6c4b087d1123a222433586750ff6132c2ce853f08be0fa4236829908a219742aa88ed119d02265bf857f0b3e219c0448cd913e629b422388611a1a05f42e48d5b17f233941b38ced045e00bc3af87190f7a35cc6a8828c82b7247c0e48314802332045708247177606544ae80a703561fdc2c28bcf0b92356c4af823512aa0ac44b08ccf0ec600444ab8af702ba127415c829f17ae34340fe856102b600444af896112ae25543e887fb099607420adc95b16fe05f45fc815b155a0d9c64482ad140e20cc66c844913e635ec5368003088e352c5b5886115d210c46b9879d05390746444825105a1004629a89610ec6255466782b119022b841238bbb032a257405381ab0fee16145e785c91ab6257c11a8bf90cfa07f42b0820702fa000c6a58b6b03d22f0c5eb8aad19120ab4419823d19022b841238bbb032a257405381ab0fee19f40fe85610ec616145e781e917862f5c55682ad106632244aa87d10ff617246ad84c90996343442c8ce510c225445368ae91ae6074413e8d4f005e33b466c87b115ca0ad424c80111192279a15ac9550fa22eec5708af9049a25a4383851e847b2dfc2bf8367140e33644f9843310c208f45128960847b17246ad8d0d14da33945748ced1ae60842103c9550ff6257c4ad84cb12b622bc4b082130fa219ac444869b040e00244b4823d05a21c2c38486ef08be0fa423687250cba1a1c31783208563257c48f87fb115a163a14ec02f053a0742147c9610fa219ac444891d0dbe117c1478a450cb90abe3e88805100e0b5c560840082bb25544ab849d15ee2b845e180c102b90a766a7827c846b25544ac895f0952150411a8960851b074413ecd5b0b922692139c27312c1094e23e80f48497255424c861d090109265b48ae112aa094c12441f992ea135424384210e0907de57c824c832b029c0ca41bb96fa0a344ad415b95c20aec4aa415180b61a1a07cc00f12bd03be0dd82e4801f09f44b1895b001e2bc41da803e801f003c4b089550cd61f444ad820704fa258c4ae819301de14d418384b510ba15bc2e8888908ce14bc204845f0cae2492077c00f0e6e2b841238bbb014e0914440819519021fdc64a881712ba2f0c14f8acf15962f3c5eb827d12c21d8c5be895504e22dac2bf895912b624c40a88af9011207dc5fc8833049608bc66d80ef144a3432077cd5b0b921d8c4f98ce519da07e42238861005e1c646b981d11ade357c6a58d4e807f1a6c07c400f92ba03bc13e895512c2258c29a83b50326256c00789590c3a0a2c18384b5073e1a541c983f904e5003e4aa896101de09f44b1895d032614d41da8307096a0e7c34a839314ca0c2c1a28963076a0e7c0c983070d2a0e3c1c984b500f211d44ad88b3144a095414a829715660e6c22d800f007e007c1a683530cda25dc3c5829d021a16ac0ad429d9222165c2cc8957041e04dc3cd84a100f625b2077c27d12c603bc1da853482a325742c28bf9155903be4b08955144a03ba081c93115f103be14e8d0d0a6a33942e4867b12b622ec6ad8ae1048e2eec0538245110206544ae8bc3053e10ec0e78bcf17ae16144b0876304fa32544aa8ccf17f21584556881d01d6254453680090ff6111c4308233122621c45438d4b15f22ba46b981d11ade357c6a7802f19da3364077837915ca1c2c0a88102853b2df45708b6b0afe2564686853519ca17244ad8d5b048e2eec0538245110206544ae8bc3053e10ec0e78bcf17ae09f42c289610ec632546678bf90ac22ab440e80eb12a229b42238861046621c45438af9049603bc66c8ced005e1c646b981d11ade357c6a58d4e8103119c040428d92b22da43c982a4850303bc66c427d92be15744ad427388be0faa138c66b113a0402108c21103a1094624c863508f61414281424b92ba16145e78bbb15c225541b38ae512f60934186809d0a3d06a66a881a8833b17240ce42498a3e0932122c2470601090e12b888084630f4417241d18a9e074200dc59f00360ad2108c533004e267a100c69b131107460c081d083ef1cdc138404f92ae029402741d182f60fd2060c0e113f603020e7cc950e6e205a0e0c7c11ae106c621e887c835310f46b2419d949221f20cac2510fe1002e00587f0831f1f9c3f841819b3a159a0bdcd9d0ec9058e0b1896082eb07dc4ad417392ba063c0e0416f876205ba0b2c2b104850236046895482bb0b3c4ab4059832e0162095c6b30461043e13980ea81eb) (ReplayFast.packedGroup 6 0xae4af801b0992256a011c0090ffa006c4ad8955120a132c1ad89610e46238c22f846d0ead007e3e880ee80131fec00d895b12be0a4407c895d0056008c00f8423012e255404a896102ba22ec33d853500ee00bc1758059083a002409b83b3108e1664275813a80ef257c00d895b052203e44ae802b0046007c04b8955012a25840ae88bb0cf614d40078255033e107451280090256093c4cb83c30306242415e827509d6020416b401f92c20a444ae81930a6a003c12a89550ff62894265824f08be01dc14c8295052e00bc1068059003e04dc33683d712ee0e4c25d407792c22554512824f05221fec265895d0326107400785350cf609544cb83c30cfe060c484841b04ea1c94253402f8a6a003c5598b168047256c4b0895512ae0b3c24c87eb04a210ac31a852b0712142423e87fb0012132c146820f00462bbc03e402b8522006c4ad88bb0cf603e44af895512b20a2c4b0802b0ff6289400484cb11161464017829900ee02743e880ee80ef117c148895d12b6064c45d80f913fa0d6c1e088ff0dde1bac349853103420efa017c2f512aa187429a800f04aa0a444ae819f132e0b040c180b1015e048430382bd078500ae4ad895f12aa187445d829101f2255c24c87eb04a215940d28aa10a560f040b886e300ee022200dc95f021200ac00d802f0522257429a800f0286113c021402f92c210744af895512b21874445803300362584015895912aa1fec456888b043619ec14b8295053200bc04e87d101dd010e10c84608067051c26e8944805f080c148895d032614d44aa819907120b9401982bd14ca0c4c347401b9a96257c0158ccf17f22b8412382911776029c4ae81ab0cfa080c2c28bcf0ff625843b18d5b0a6a003c12a85c9031e255433d88ad144a34344cb818319ca006c1168c95039e075442c886100861074456867b0ff6257c4aa861d1116078428c802f012a057409584070b7a0b5c2a088830b022134427814f0b6e044437d402f92be05e457c81e10522222c4aa861d0b92356c6a58a251a1a1d8c6678ae1048e2eec053818f12ba06ac5fc867d039e075442c8861192a05f4456867b0b0a2f3c3fd80eb013a11b428f80ef011a030422889390a822ab4087895114da2ba415d8993005e33b414083670d9e2dfc1af80bb0bfe023a021cb6b008607a449c8aad021e25445368ae90576264c0178ced05022b9409f84cb03ee066408581030499006e29a829112ba064c4af8955144a339468688ad0cf6352c5fc8ae1048e2eec05381ab0cfa080c2c28bcf0ff61d8c6ad85c9031e25645b4888b000607840f48519192a073c49c81d5155a2164087886112a229b457482bb132600bc676828115ca05e457c824d00362c3c06d80090a3607740eb41f785222eec5708955013a094428f81f683330a444ae819307120b9430281d681d700d41c480ea82f3255444585190c3a22b433d87fb09321fac10a842f11be048418e80eb857a0daa03ec9550782106c17286930e260c82015c96112be255c03e872311c624143fd89550cf6107421f8239005604ac1c4407d85222fe457082471776029c4aa8957093a2bdc06088810cfa07644b087631ab6257c2e4895d144a2f3c686858512722ab41348ccf02f203ac050819912be25544b0888b0a32255c125861d02f201f420e88ad0fd608543fd849903c2117c53382d711062144426884f0242270c3e5822a833325645b5817d082a0d9c140812914da111c11d88610576356c6a58993005e3394676417992be25846678ae1048e0a445dd80a717f225544ab849d15ee03040ec88810cfa25742c28bcf12722ab41348193144a34343b18d5b0a6a003c2e48285000625645b5817d082a352c1b38235058e028442c8861053e0a445dd895d17f2257c57089550b0a255c24e8af7179e085424c858b02f2222434d8b7f0a3209440cc429f825229b457482bb132600bc6728cec83af212415e81d685232554148424f8a6a0ed41888313006108b617a8535076a003c2218143053e181a0f2cae9045904ee09d8ad28063003c29a824f0b5a07945598030859f25544ab849909c10b264ac840b09650b1e08789bf0ed109964af802d0992256a05bc3af06b202da116c265132608b215fc95712b6107c4c884d685770994116c22d02f60ade1fa828906110986130815192b622bc173815113a10ad64b083e3082d055e3f687e102ad0ac61388ae281cb25641de81e301c900e601c82318a2208c2072c0e505ad06ee57181ba830b14cc0c242af8816280a152ca0b043901960328958807b1fec01e406588160192094c76313e501865608128806700cc030401180220b62005c25b0015095e12b800a835b06b412b421d86ea087214fc013015e15e214ec9570fd605d2147c1a500c5083e0d2862480372dfc5708b690afe006c4ad4139844204e20ccc7fb0996163434988af12aa083c32984710e260662071c32f01c50a0664a8280841f19ec21587eb0b2613e4107863f0c66136c439428d915e10ac20e8686847734344148718845b35bc13e417982f208ec64583e0835b0a6c0d6822c830335d40c0427d9aea153a132cd73030109266a88d5e847b353c3e1423599160992108cacb1039081e565883283a317c42ea415585ba0552094c7fb025105be1b0816e839f10ec0e741c983b2073a0cac8e908c5)))) (q (q (ReplayFast.packedGroup 6 0x2406e8d0d1902006c4af8003192a2b3c672876317f22eec12380a7031e10dc40b821110b22184667811312a229b40a0812b0b16037c4ce8083155a24e40f480c116d2115c57b41438fda04842df88bd02e902e6006801705d6052c18989610cd6035422882d703c208043fd812f08be15c4093811f05ca0e4423c80b9015d01de03b896080df02a4037400d801203741da800d003625744af8961032600a4001844312b20e74303401782f2255c06e817d0d3a0b9c00d895d12be002455a844f02be11844b0866b111222b41af87fb025e244c48c88d50ae2256408f8003002e0a8c0a1817b052505f600483b506be2584063c8ad11120c0c34e80370e6a265c11b888f018e2a320bdc61109d905e600d895d12be2364173895900a61a7425684270012037433d87eb0326010c1c989610cd6089c456835f0ff62afc102870512261c243134053889e0444230404181560e74130400f80a6003a00cc95900320102072c0e512b9051e209829081cf1f3c07341398272051a0bac7bb067101d617b8074816302c44b0402385ba008a0b8c01b051d05be53f800882db062429c8962805300a4004410b82160022064c3a90191036e13380da816f082405b4109832604241994009801214d2076c29901d9047634e811c82d3050428a812a828f051c15b415f832e11820aec29901d9055e095814082a71fb43d582c4828f04240bd4029821200a20a1c1090051010e084804281df042407741418212079209fc109057504ee0848184827304240c0413582120e6a082c109055503de084821e80f3042403c40cd82122ac2065c109070903162ae89628187042452740b382120f0a057c10901ed028e0848380809b04243274045821211d2018c313022100a64b18031076a04c401489610532256434d89410d8e1a6c33d81e101c203ca018c02912b2258c1da80dd001a095416e830305860b2c055860712c229c43278393113a19ac484895f12ae23643f6818d0cf60354026402992c600c44ad8345028a22b400d895d03e201141da80dd001a04c433d84cd00b622e4303896101661a6c3358941019a1b2c051802908c2031446a40a3803625740a28045068a0ed40a0836d08c219fc541402986060df432789570726242418e847b005100c64b183b5015e04c409a8393117624c433d856b12ae016c21180cb006224c44ab80a5076a04c42b5842300b610e44af80c304b20c0c082896105320bac0fd83e7063900c601886990e061b3436086cb12c2028c1e24031876a04c421c893112ae15ac02d842301960e4c1818961053219ac06a8889150600c40c685470d8e0e9a065c0a5076a257c4ac80c3068a011412c8303020a0a6455988a1056a2572057c0af12c60c44189837301ba0c8a057c963060e22ec188831311f2204c1da895f026201f433d856b00b6108c0578299089e0dbc4b0825911fe241c22f8959024e123c17281c7037e071407088f1000e1afc3e4816c815f258c1918381019616e4057413592c60ed407b837d026222cc4b18299073e1a6c4b0890912be19ec4a08439045204e43c086c10d8e1c2c2c8816902a605c4436850d07921744153826a82631fac30d815680db091c03681ab048a029c00d8bba811b11ec046407585e201d2095cce50ec61562090c7ed0fc21cd2088c01b04322572084c10912bd043e4ad89570c6a05d2051c0a308bd042e14b81908207099414840ff84c6118207ec17709ee0b5a009c1910ad90036004800d002602a408240f98ff6048a079c89d090e0abc1e040ef92ae0ccc51940eb92c21e1c35b40e18262258206ec0c312bd0096012895c8177249c05d40db829202ac4e840c9868607ca020c8a3003625740f881450082006c4ae81f1028a191413640bb817603f2061c9270465010e00d895d03e2258c1da80c314e2181c02140c392c625740398297015201bc0da81c3043d00261da80088177257c45687b30f4e29d406487b50962195c11140b188be057c17240af87261f5c0f783ba812f2eec4ae8367046902460c682d680a724d402986d4811f2b044958240811b1e143ef848e80430e2c1cc838700420e02044c88b024502061c4895d024603fc341407d90260c1c45d8b1880f7273c1c98b030d2901de34f80370abd019e06e8958802b0e2408682e50aa6005202bc7bb0b6100ce4ad85a301e21152018c66b113a2a0c0c6854705ae11441f383c0805f2274541818d0a8e03ca016c31f05e2019a00dc01b052100ae070895b16fa1e4c1524023830625843358056803700b44af4009801204244af40098a6a0024183800f12be0a44011896100560a6414a8297003603e40ca896112b225544af861d07f20a2c42e8272805714d40048307052225741cf83c280370a5c14a8299001e14d412a8307052225744aa80c3156a256414589bb144a006c4ab839f156204d40c9833302de07fc0e9864b034601ec0588650804714d4004800f12be25544ad80c312b21874445802b05320a5414b8961083a00cc011402b852214d4004830712ba0e7c1e14023801e14d44ad80c312b20c1c00d89570a6a256c148895d060e0e7c55881350326024432881a303a5006e33d87eb0566217418e400992be006c4ad8023059e00ac148800912aa258448f80f9051600bc000812b0a5900be29a829112ba00c402c813707b1) (q (ReplayFast.packedGroup 6 0x1a200ec03f0052064c4ae4017999e258400e83ab001a2df406e8d0d004e1cdc0028bf912be32040178257086e090c33e81fd00ee2224006895b01ba00141da8037060e02a400b806712b900de006895f12c203741da800904be00dc444895b000a0354033895d032601a405282f502da19ec12f83b50012081405e826308c2113c02c813704de12ec1c9869b0ff6008a03bcc95007e044c567895d1776081c018899d0b1604a4536844701aa01a400b8d5b10c204ac6a5814080d3256c45d89570c6a06940bb829c80cf258406a895b1176097c33583b512be002447b83bd00ce097c4b083b512be01a4004406787c601d405282f5017a05d4033875b0fb600f40c3407592b622ec03b895680d3057422882050242255c256810e806f25844ac803701f62eea01bcccf19022fe44af801d001a25840178b7d048619f44ad89590f262da41388ae30afe09741568257086e07f4013809f179e0eac06e8d0d0e6e0ed40348ccf19022fe44af801d001a25840178b7d048619f44ad89590f262da41388ae30afe09741568257086e07f4013809f0756037468683b519ca25445368447006e356c06a886101ca0d9c0718ced0476352c09d4069992a00fc4ce895d0b160d9c094822f14da27d422381b100d20c1c00b80a880d300fc4ae8585192a256c3c98ccf12c22df46868bf912be00246ad80d5126208ec0298af9014e277c24b403784be00344ad895f12c219ac06e83b500120c1c05480a5002e081417a895d01da05d4164834900d100be12282b116d628bc4ac8b7d12b609142b4829b086a2b8a016c66b113a1eec4ad871f12be1f8433d88bb005e1a640b280bf01c223c407982a10e1208fa00bc3ab0e6e0ed44b08763199e352c0c98ce517f2257c006895b16fa00b408a803706aa005c64a803f00522eec640825b086e06ac40b867d03aa044c4a8843310c201e405d8af91a1a0a6c536803102d100de1da800d12b6042c016813310160c1c03c8193026a0e7c05980ed019a0e3c1c983a30012029418d803705ea0154077828704fd00b61d18009014a25840c9804501da03341c7830710ba0e7c0e981db00ea01e401b804f0b9e00b40f640378ff619ec4b0800911121a6c49982331306158c011803702a620e426a402d805a0b4c18f407992c20c1c42e895f0c6a00340e687fb107a158a03ac39f0326074c0ed8009014a03341c7807912c2257c1aa834d0662169c014807505a602ec16240a9873e257c4ab80a9095a12ac05c895d018602cc1c980ed12ae18d432b89611166255c3f5842b0d021a6c4c184870cf62b4205cc8b312ae257c05484ad12be18d400d842b0a522a844b0801b034a20fc228848c8153255c215895f0c6a0e7c4b085351176003429481a5107e02a44af89571542258405980ed057e0eb2054c95d01520dfc3ed40a9853a19bc45f40a381322564032817f03ea288a050c95d035e26c40dc406f88c201bc16a409f855a0282029c9570c6a10ac0d287eb11b2014a03bcaa1023a05c2039caa10b1a03d423d848680db25740c9807301520a5c3d781b30386028a033c469089500be34c866b005d00fe033803f076a257c00d80c512b500fe00d8067051200fc4ad40678d36006c4ad895f00ce255c31a842b12c21fac4e0847b1166073417184df0416085c1a840678036019c4ad809b0d3624cc20b896080d729b42c5886102ad019e00d895b0d3624cc033842900d9019e4b0801b12b60a44052869b1266019c035846f08be15ac17c80d880db25844af801b12b60ad41de845080d7057415a40678036256c4b0869b1266105a029c0fd12ad011e06e8d0c80632f3c1b24017862e356a006c00900d625640068457003605144ae801702be1184227812f1529005e00b8961006e0d7a00bc00d076a002406e8961014a0b0c39a888f001201ac4ac800d08ae19ac00d895d010605141da819302de008433f809f11121fec55b8066801b01ac4ac801b12ba255c006826700a6005c4b0895d076a022c3f58229066a02ca00bc06f0062202a006c06b12b2002403b8047076a03744ab806d00a61cd43f6800d12c200c434d801714ea0c440c18318814f092409c8d4b038209f2041c00905c2032203bc06b12b2002400d895d028a01dc1b6806d0ff6064c02189610726207a03bc06b12b200241da80dd12ae01b402987350fda0c9c00bc3b500d62564029801b12ba02cc48487fb0d3622b400b80090326011402189290726258433d8221103e158c25e81f880db01ac4ab895900120e7445a805b044d01ae00d895d032600345fc801b12ba2584138806b15c601b433e406b8172020c6ad81351ab60c1c3fd889d01f201dc33d800d003625741da814d1376080422f812701be01ac066839f127e058408240839a961cdc006801b12ba09c4571866b017201dc44e85c9002e029c04580c103c2080422f81270b0a2f3c04140c18cf60ed40048461024201bc303867f01660634541890908a2151c3c089750f0e037a053c5c90012352c39b800d003625741388ae301aa19ac05c8077113a005c1da80a70cd619ec1da80090e4a03042a3820108be049c0a1877e81830ed4392866b113a19ec00481e104021fec22f83cf0efe050a053c2d71186150409183cf07222f3c2c2808308c2048411480f680d7022c23d806b12ad01be03780088107) (ReplayFast.packedGroup 6 0x18d400f401b876a00240718c81026215f200ac003156625644b0811f04f1004e1da80090006258408f866b002623a40368393103d004e00183b512b20e4419b80ca8023000c4af81a712c1001e05a85470029000e4b083b512be00240018313062223e400d800d12b625846678003060e001c4ac801100260c4c1da8311001203740aa8c8100c6255c12f87350fda2bdc14d8b6b16fa282c0c98021010623e417782f302b62fe412b8437035a074433e82131ab617246a580470ec633940fe81d510b221844af8635102609741568951099600bc536845f0282299c095815101c601bc1b3808b17760b8c00e401b92ba00fc08180fb02c6256403188f7003600bc47d400792c2084c4b0800301f60c4c00883b50622002400380dd0026018c4ab825f0e6a1fb4409805112be18d4249845f14ce2274335804105aa01bc036808b07260b8c048401386260ed400480dd126222ec4ab816f0026033c06d400796fa000c4b080fb1776096c0c985850b920c1c6ad8d4b0ec6333c6728bf916d228bc2e088810cfa0094001896112be0044188831310260ed4004825f011200b4001881312c20ed4044825f0022064c1898009062223e400282e70096173c003839312c219ac44e8057031a11440114007800a000c1898009062223e412f804b0b9e204c4b083b5011203ec4af801103260c1c07b83a5121219ac44e805704ee2a0c34182a300ca0204478884d000e1c7c390820500a5001e4b0845f016217a43f681e703961cd4003846a805b05bc0378957011618d4195849308be123c3908052804b00a40e48113005a07544a88bcf00623434335889d0e6e10cc033806a804715bc06889870146117a008c00d0022256a00fc959002e02343f7805e8023000c189829710160dc41b9844f02ba064c004831111f2204c4b0800512be003403e86970022012c2e7801f001a25841da895f0012040c07d816312b2098c03a401f804a0e944ac8053113a01741e780650e29004645d803f1262255c024805d0b9e009417e81d312b204dc52f889d0101000e4b0876319ca000c01f895d032600a46678bf9177600345be825b12b624c457c829b110219f40898951192a002c64084370e6e205c0ea800912ae277c06e869b1a1a29b422380110f2600c44ce858b025600643de875f045e0d9c367816715c50046001803f12ba00344ad893112ae1a6c499800f12b2007c1948003001a256c01f895d03261a6c499800901ba24c44ab80a51176001444f87fb001e0574008804901b6009402d83930ad6008c166401f800600fc4ae819312c22564335800d12b61a6c499893112ae22ec00280090ff622240088049007600941b682a8803306a46a585c9033a01da008c15d12c219ac004895d03e202940c98005076a11840088ab308c2113c0cd811680230c2c02c811b099604dc0ef845f125227f439d82d900f6007c069400f801a256c119800912c203740c9867b076a19fc0598045018e01e4484827503f5000e4b08005076a257c004825f0ff600f44ae8193001e0d74001833b12b2227c3358111073a1184021867f127e2adc00c885503be0042007c03712be256c31a825f076a22bc01e895d03262584109866b1112003c4ad803d0ff600dc4b0895f001202b405580a5005e0154392806112c225740c9839304a602ba007c00f010a021c04784910d0e05dc1738054811f10ac4ad4087876a25843358889001e257c15c895b0c6a1fec12f800905ea081405e816d02ea021c21284f509e207ec24785550f161e1c092859a810f2584335821312be256c31a800914d21244343845f011e0b9c3ad875912b211841c9807f020d003e4af82b912b60024017841f05ea1dd40078910810b2584392866b0ff60ed403c839310ba02bc2658909027a265413b87ed02ea16fa03cc9610e4a1fec030c98307ce13f202ac961042600f44ae8193006e097c1da895f001200e41c9867f015e1184175808f12b207c40b94039911219ac3fd895f042a00244c1856315ce224c27e884f08f600e410a808501ae01844898510807307ec1758b07085a1184489832b007100f63fd895f006e08544b083b50012006c08180e706fe23dc01e850f12b6084c33588890706158c44984ad04f6213c0b18231014a035a01bc00904be255c06e80bd05c2081414a82970eea0ed405282ef12c20bd40b680b7006e1fec4ab8009009e257c06e877511122584335825f017a060c1da80a505ea05b403c834f067e256400180fb03c200cc22f875b0eb20e4c0578081121206f43be403780aa257400d816311ee00f4287803680ab0ed40848957016e0bd400480a500f2013c0028054806719ac0c18095013203c4019407992ae0bd400480a504be064c0cd895d0206081414180bc80ab25b4077808700aa0b6408c846080ef08f409f4067990225641978ae5020206ea031c00901fe0812007c14f001d00de172800905c20ed417a825f014a05d4335895f111203c4019816b05d6051c4ae81f102362a240db80a100fe225a019c66b06d2256c4ac817f021a102c019861f0c22113431b871b078e1c7419087890eb5003e096800e805f255c4ad841f0c6a22bc109809302ee0afa00fc0950136007c4b0402792b218540bf401d877a018a00bc49309dd001600b801d001a002400b896101ba00144af877501aa))) (q (q (ReplayFast.packedGroup 4 0xe4c00a800112be255c31a8177057e01e406e801112b6257c0048003156608144ab8635076a097c4578015000205dc15f80cb072625840a48038802b0ed4001800901ba2584559895f002208144ab895b115e0524458804d11d20ba44ad8073034a1f6a009c01312ba047c4b088f70cd622245414013823e258400988f70cd6222454140138ff6007400989090006064c00a801e8027004c4b08003023e257c55989590c3e187400d811f04f2033200dc0151ab6172406e819312c21d8c6678ce517f22eec0088b7d04b6000c5598b69145e256c4ac87930ad2220433e81d915c615fc10e826903aa025c16389511a1a29b4223886102ba257c6a5814111120cdc17d84cb0cd604ac151882b00ca02bc1a5884d08be006a009c19312c2000c08f83b5002601140668ab304f22562009c0dd0022064c4b0811f076a257c004801300020c4414a867f040a114c034401380262fe45dd80dd00222df412d800315662da4517895b12b21e4c2b488810cfa07640ae8d5b0b92064c4b08763199e047c6868ce512be352c00a82770cd61254038818b113a01440bf8ae30b4a2a0c151845f0afe23c410e809704d20b1c0ea833712a221640578a6d10c2050400d812a803b047c00983110039007e19b80ae803b0ed40c989610cfe207a00dc01b044a) (ReplayFast.packedGroup 3 0x19ac0c1895912be00243ad80eb130e1d4c22f802702fe01fc00381f501410056000801112b625644af801b02ba18d44b08015013602743f58016802b257c00089590022256c31a849312c200541c9831c802b0004008895b12b2257c00d815d000618d4249801512ba064c4b08013001211fc003813d1212007a00ac96106fe0f8c00a401b92c20374008800112b62564004820512ae000c4af863509260ed407d895d03260cdc44587fb0cfe02cc01a847b01e900564ac81e3118607aa000c003066e000c06e801100122acc102895b12be255c31a8001011e03a2000c3b5000603740088009156608144ad88af0196)) (q (ReplayFast.packedGroup 2 0x96c4ad893115f20a6c440867d0226254464a87371902002c21b881703aa255c0018a6d088e1a6c499800f156625645b487930056282c4ce83670b1608bc095875f0f7a0062000c01b12c20574000895900260374008895b04be00144af8009002a255c02780bd0eea22740198007072623dc0ac400792c2) (ReplayFast.packedGroup 1 0xd7c4af85170a6a000c19b8047000225843b18ce5007e25740c98029199e2fe45dd800d16fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8a00080a000004004000000000000000010085000000480000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8a00080a000004004000000000000000010085000000480000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8a00080a000004004000000000000000010085000000480000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [55, 58, 84, 86, 91, 100, 170, 182, 205, 207, 215, 229, 231, 235] 0x8a00080a000004004000000000000000010085000000480000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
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
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

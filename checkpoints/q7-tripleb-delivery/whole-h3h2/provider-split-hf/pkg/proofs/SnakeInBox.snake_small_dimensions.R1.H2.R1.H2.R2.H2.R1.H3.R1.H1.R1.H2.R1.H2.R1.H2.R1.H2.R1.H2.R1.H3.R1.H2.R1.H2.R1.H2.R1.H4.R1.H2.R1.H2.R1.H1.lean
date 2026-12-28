import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e2344678c9)) (.fork (leaf 0x1e61cc31833) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x20230440841)) (.fork (leaf 0x15a2ac4682d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd45a1246)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x15226444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb4d62234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0xed5d3254)) (leaf 0x1ae33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfe1dc33837) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613425843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2544681d) (leaf 0x144681286))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba24c)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x11f80e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x15222414809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfbdf03de)) (leaf 0x1ba344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 17 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e635469893)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xea1cc32863)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63cc69873)) (.fork (leaf 0x13e2744d893) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c718c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x125643274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x6a054)) (.fork (leaf 0x16629451883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xf4de2258)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1f63cc5d8b3)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1be2844f897) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xe65c5388)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x1aa2644a893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x121892)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1422741081d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260)) (leaf 0x1be33c658c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 19 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 15 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1c234466891)) (.fork (leaf 0xf21d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107145) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x13a2444688b) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb8d6a236)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x5)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xf0dda256)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee35c69857)) (.fork (leaf 0x1021e43b859) (leaf 0x11462126a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x146685508))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xe3dc024e)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x120810)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722a453889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xff5f725e)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 2 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21dc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15e2ac5382f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e27c4888f) (leaf 0x13b846))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x11e80c)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xf8dea25a)) (leaf 0x19e3346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1c23646a859)) (.fork (leaf 0x14622c41803) (leaf 0x13783e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xb0d5a2b2)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x10ea1b)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1de39c6786f)) (.fork (leaf 0x16a2744a815) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0d9a244)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xca15426845) (leaf 0xba16c2684b)) (.fork (leaf 0x1da2c45682d) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1f63d479873)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xd5da4346)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13623445883) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xb6d66234)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844f89d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0xeedd63aa)) (leaf 0x1ae33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c63857)) (.fork (leaf 0x1ee1dc33837) (leaf 0x1358ba))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x16224446889) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xc758723e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xba1540e815)) (.fork (leaf 0x16e2bc53827) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12f82e)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1b235469895)) (.fork (leaf 0xf21dc39867) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023e440879)) (.fork (leaf 0x17e2c45782f) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1e634c59873)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xdcdb224a)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1de39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x126645274))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xbfd782ee)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x2102202402803004)) (.fork (leaf 0x1c629c51883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x12d8aa)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b235c64859)) (.fork (leaf 0x2022043f879) (leaf 0x117e2844e))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1a233c668cb)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1be27c4d897) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e23bc678af)) (.fork (leaf 0x16a2744c895) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xced96242)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x7e0dc17827)) (.fork (leaf 0x15e2b45582b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa)) (leaf 0x3b86f0d019e3184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1ea1d439865) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xbe16c2b853)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1722844c889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xd9dac248)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19a2b44688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbbd702de)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x5602c)) (.fork (leaf 0x1822844e891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x12c828)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae31c4b857)) (.fork (leaf 0x102a03) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x17e2ec578ab)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f89b) (leaf 0x148689510))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x128820)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1d239c54869)) (.fork (leaf 0x1a62cc49883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xcad8e240)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1005f925e)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 3 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xee1cc33857) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdfdb824c)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14b866))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfadee25c)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23646a859)) (.fork (leaf 0x18628c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xb2d5e2ba)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023f47d8ed)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xeb5cf252)) (leaf 0x3883906a0c818a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x114a27)) (.fork (leaf 0x1ae2644b893) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd259d338)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2ac5288d) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x105e04262)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 16 7 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x132834))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1942a845)) (.fork (leaf 0x1622b45282d) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246)) (leaf 0x1f62ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1922a444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xb5d64234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e891) (leaf 0x1478de))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xee5d5254)) (leaf 0x19e32463847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3646b857)) (.fork (leaf 0xee19c2b837) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12781e)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1a224447889) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc658523e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xfcdf225c)) (leaf 0x1a23346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 17 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e635c698c3)) (.fork (leaf 0x102175) (leaf 0x10d613266))) (.fork (.fork (leaf 0x104147) (leaf 0xee1cc33863)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e638c69873)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xdc5b124a)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19a2744680d) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d88a)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x73066)) (.fork (leaf 0x15629c51883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xf5de4258)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021fc3783f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1be35c678c7)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023e4748b9)) (.fork (leaf 0x1be2844f81f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea19422825) (leaf 0xe75c7250)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2744a893) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xcdd94242)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xda19416825)) (.fork (leaf 0x1762bc568ab) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8)) (leaf 0x1de33c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 15 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d439865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xba16c2a853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1722644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1fe37c6789f)) (.fork (leaf 0x15a2744688b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xb9d6c236)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7)) (.fork (leaf 0x1822844e899) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf1ddc256)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1be35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1622bc568ab)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1448d8))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xe45c124e)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23a473869)) (.fork (leaf 0x16626c49883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc9d8c240)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1622a452889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 2 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 18 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1dc39867) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdf5b724c)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x128649276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xc2d7e23c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11620c05803)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12e82c)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1b235464859)) (.fork (leaf 0x14624c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xb1d5c2b6)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x110a1f)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea5cd252)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3bc678af)) (.fork (leaf 0x13e2644b893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd1d9c244)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x10416f) (leaf 0x1318b2)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e2344668c9)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10960b414))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xbe16c2784b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x124818)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15626c45883) (leaf 0x139842))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb7d68236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x2023c460881)) (.fork (leaf 0x1822844f899) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12b8a6)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be35c69897)) (.fork (leaf 0x106a0b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd219431845) (leaf 0xe35bf24e)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a228448889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc7d8830e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x15229c52889) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xfedf625e)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ba35469855)) (.fork (leaf 0xf21dc39837) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc4087f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d81b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdd5b324a)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ce38c638a7)) (.fork (leaf 0x19e2444788b) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xc0d7a2f2)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2402803004003004)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xf7de825a)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c23646a8c9)) (.fork (leaf 0x20220438841) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1aa2d44c895) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x122814)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee19c1b827)) (.fork (leaf 0x1762b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc)) (leaf 0x3b8680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x20238440861)) (.fork (leaf 0x1622bc5588f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc718d3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744888d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbcd722e2)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x5b036)) (.fork (leaf 0x14e29451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf3de0258)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021f43a86d) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x14227c4d81f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd219422825) (leaf 0xe5dc4250)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13a2644a893) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xcbd9031e)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1d22c454889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x130830)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 19 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1ee1dc39867) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe05b924c)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x19e27c4780f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef3dc)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11a804)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12a8a4)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ae27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x123816)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x1da2f4568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x106605262)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc29833) (leaf 0x10760740c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xba15426845)) (.fork (leaf 0x1622b45288d) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xb5563234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e899) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xeddd4254)) (leaf 0x1ce33c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1be3646b897)) (.fork (leaf 0xfe1dc2b837) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17a2744a81d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe0dba372)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x16224447889) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xfc5f13e0)) (leaf 0x1da344668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1e635469853)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x101147) (leaf 0xde1ac33863)) (.fork (leaf 0x1622bc5388f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc59873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xdbdb035e)) (leaf 0x17a2ec5a83d)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x15a2744680d) (leaf 0x125643484))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11d80a)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x72064)) (.fork (leaf 0x1c629451883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf55e3258)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235c6a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ba354668c5)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x14227c4b81f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe6dc6250)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1131ed)) (.fork (leaf 0x16a2744a893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcd593242)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14227c1081f)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260)) (leaf 0x1de37c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e234466891)) (.fork (leaf 0xf21d439855) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb215c2a853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422644a889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xd85a9248)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be35c6789f)) (.fork (leaf 0x19a2444688b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb956b236)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x85)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xf15db256)) (leaf 0x38c3986b0c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e434859) (leaf 0x114621440))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe3dc037e)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a625c49883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x120890)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xee15c1b817)) (.fork (leaf 0x1d22a453889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0xff5f73ec)) (leaf 0x19a3144684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 2 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 14 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ba3544a855)) (.fork (leaf 0xf21dc2b837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xdedb624c)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x11e88c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xf95eb25a)) (leaf 0x1ba334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xb155b2b4)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x10f1fb)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe9dcc252)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1aa2d44a815) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd159b244)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x131832)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 16 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1c2344668c9)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xda1ac2684b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x13225c4a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd65a5348)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x15623445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11b806)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x2023e460881)) (.fork (leaf 0x14227c4e821) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x12b826)) (leaf 0x1ce33c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c4b857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xe2dbe37a)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x16228448889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc758730c)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x13a2540e815)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xfe5f525e)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 14 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1b235469855)) (.fork (leaf 0xf21dc39857) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc4782f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb2362)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x15e2444788b) (leaf 0x126645488))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xc05792f0)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x610a212422843084)) (.fork (leaf 0x1662ac51883) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2022043f841) (leaf 0x11862926c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcf597242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x1762b4558a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260)) (leaf 0x3b86f0d019e3284704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ae35469893)) (.fork (leaf 0xf21d432855) (leaf 0x133836))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xee1cc2b853)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b22844c889) (leaf 0x1418d2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x12581a)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e639c718c3)) (.fork (leaf 0x15a2744888d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbc5712e0)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x5a034)) (.fork (leaf 0x1c22844e891) (leaf 0x149862))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12c8a8)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x104a07) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x1722dc5a8b3)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2844f89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1288a0)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xcb58f240)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1005f93f0)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 22 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xee1cc33837) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744a81d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdfdb836e)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce31c53867)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xc3d802fe)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfb5ef25c)) (leaf 0x1da374668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b23544c859)) (.fork (leaf 0x13224444809) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb355f2bc)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x2023f4768dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12a824)) (leaf 0x10e1c5)))) (.fork (.fork (.fork (.fork (leaf 0x105127) (leaf 0x2023c4778b1)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd2d9e33a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2b4558a5) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436869) (leaf 0x105e04406)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 21 4 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e234467891)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c2b847)) (.fork (leaf 0x1622b44682d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1fa3746689d)) (.fork (leaf 0x11e23445883) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xb6565234)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023e478881)) (.fork (leaf 0x1822844f89d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xee5d53a8)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ee1dc33857) (leaf 0x13583a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x14224446889) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc6d8623e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf23e2)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1e635c69893)) (.fork (leaf 0x108175) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e638c59873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdc5b1360)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1de39c718a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x125e44486))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbf57723a)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x79072)) (.fork (leaf 0x16629c51883) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12d82a)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23646b8c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1de39c678c7)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1458da))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xce595242)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x15a29416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260)) (leaf 0x3b86f0cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 4 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ae354698c3)) (.fork (leaf 0xea1cc32855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b22644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1be33c4f85f)) (.fork (leaf 0x19a2744688b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xba56d236)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x87)) (.fork (leaf 0x1c22844e899) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf25dd256)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ee35c63857)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x114e22442))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x17a2ec568ab)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227c4d897) (leaf 0x148689288))) (.fork (.fork (leaf 0xda1a432825) (leaf 0xe45c1380)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1d239c64869)) (.fork (leaf 0x1a626c49883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xca58d240)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xba16c0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xffdf83ee)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(prev h 14 7 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0x110619268))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1de2bc5382f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a26c4a88d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b736c)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xc357f23c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x12620c09803)) (.fork (leaf 0x16a2b452825) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12e8ac)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1f23646a899)) (.fork (leaf 0x18624c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xb255d2b8)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1141fb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14685c))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xeadce252)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622b41882d)) (.fork (leaf 0x1622b45582d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x108a0f) (leaf 0x105603262)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 16 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1a233464851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x103145) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1722644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124898)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c237c6789f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xb8569236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x20238460881)) (.fork (leaf 0x1c22844f899) (leaf 0x148860))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf05d9256)) (leaf 0x1ce35c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ae34c63857)) (.fork (leaf 0x1021e43b869) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622bc56891) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x146685286))) (.fork (.fork (leaf 0xd219431825) (leaf 0xe35bf37c)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23a473869)) (.fork (leaf 0x1a22c448889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc8589310)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xbe15c0f817)) (.fork (leaf 0x1622a453889) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xfedf63ea)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa34c62895)) (.fork (leaf 0xf21dc33857) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb214424809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2ac5388f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b3364)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xc157b2f4)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0xf85e925a)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1c23646a899)) (.fork (leaf 0x12622c41803) (leaf 0x118e2a452))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee3cc738e3)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x106131) (leaf 0x10d1fb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1de39c678af)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x122894)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762b45582b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x103e00260)) (leaf 0x378680cf1943184704e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 2 (by decide)),(bitC h 60 1 0 (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xda1ac32863)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f63cc71873)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13de74282))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbd5732e4)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xf45e1258)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021f43a85d) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xe65c5250)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da3345686d)) (.fork (leaf 0x16a2644a893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x121812)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 19 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 15 4 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xee1cc2b837) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ea3545a895)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe05b9370)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x12223c46889) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfbdf025c)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x19224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb4561234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xecdd2254)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x106e06262)) (leaf 0x1c2344678c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa453487e685370a6c4d0432b934a0b940f643298722281c1c94327933a1a1c4ab86b6864b0cd419d81ed134d0c863d687730fad091e0cb82cf0f021fba120c24704810c561f183e50c790c3e4cc849f0c9e186a186c99d12b21ada184c1a70cfe16cc2d6430581ea0e32180c5c30c790be617c875c85f70b5c169819085f31b5c175c6d5059d0ba63f58a670fdd0b9644d889d03150b3e3fd87f5032d0b0624f87fb0fb50af6197840e85730d0415ac43b08090a6642f8298855f0c1c17782ad84fa09fc0c0429b828620ec14cc863032d090612081808527170c44e85ac8523267421f8077031d0a1e21f8404850b205c40d818a84f309ec13c818084df0cec4d14143934220dc0a1883a84d309bc135818083cf090c0f342619c8239420ecc1d91931097e0ec8c9684af076464a424f83b2324a0dcc1b9174909160dc8ba2847b06e45d0423783722e7a11ac1b9173906fe0df8b96846706fc5ca4231837e2e4a117c1bf172108b60df8b8e8387070c5bc422b83862dda114c1c316e9089e0e18b728443070c5b8420980162da2100c1cd162d07f60e68b1483f7073458941f9839a2c420fbc09d15e9071e0e38ae483eb071c57141c983922b5a0e7c1c915a906f656381cf037a2ae20f9c1cf156907c64ca822083df24fc27786a683db26944aa878f117907a6411831d05d9079e17f82ee83cb191c51c864483c709d40c041e187c20fb44d285bd0c89077e32585b50c3107762c885931365076e6588791196507666468001191d075e5bd85b716f9072e5768aef038b13c44cd407b8a1201ec4ce41c396da069c5b741bf97162e3407bc5c90b96267407b89a483772dec4f38b7c83732e640d58b9a836f14b44cf40bd96b62d644f08b30813f02f45a2400b80162d545a281b5001607040e68b55013e2c1c58b8b290016073404e8b55013e2d5c59e8b3f16622c9458a81d7160906d658d89df1639027e5a28afd13a22bfa005c1d9013e073458c81c11616072c57d81c715d606e40db81bb037e070c0da800b1c9e393453d400b80162a220dac1b5152d070e0e18aa0837f06fc55741bb83762afa0dbc1b7159d06e60e28adc813f07340e0809d038e07245968b2f163a2c5c5838b0915fe2bdc5728ad703b606f40dc8ab715722acc553809f1549076e5638567158507660e681c1013a2d045a18b3103aa2ca458b8b0903af2bd457689cb15dd07565988b1b13b22c720e7c1cf1546066455241cf83722a9a0e6cb0d03522c3a0e0c09d03962be204ec1cd039e07040de81b915922b2c5618ab715722acc553809d1549073e0e48ad8839b071c57341cb839607240e28ada8397071c57441c995a2000c56941c795be069457041c5836e070456641b7837606dc55e41bb837e06ec55641bf838606fc54f41c3838607147268e4b14f107160058a86838706d454a41c1836e06f455d41b7837606dc55541bb837e06ec54e41bf837e07047258e4914ed07060058a84837f06d454941bd836e06e455441b7837606dc54d41bb837606f47248e4714e906f60058a82837706d454841b9836e2a640dc81bb1c8a390c53841bb801629fa0dcc1b5151906de0db81b91c8e391453941b980162a020dbca8f036b2654545400b932229f2004c009145a002a0d9c0091456002a0d8c0091452002a0d7c009144e002a0d6c009143a002a003c0091402002a002c0051386001a0d5c0051382001a0d4c005137e001a001c005137a001a000c0011376000a0d3c0011372000a0d2c001136e000a0ccc001136a000a0cbc997132626ba0c8c995132226b20c5c993132e26aa0c0c991132a26a20bfc00b131e00220bec00b131a00220bbc00b131600220bac00b130a00220b9c979001505c647e800a82df1ea400341498f4e001a0a1c7a1000d04fe3ce8006825f1e6c003412d8f32001a095c797000d04963b5800282431d9c001411b8eca000a08cc7610005045e3ad800a8227177c003410d8bba001a083c5db000d04162ec80068207175c00341018baa001a07fc5d3000d03f62e8800681f7173c00340f98b9a001a076c5a50005039e2d1800281c3167400140dd8a3a001a06bc51b000d035628c800681a7145c00340d18a2a001a067c513000d033628880068197143c00340c98a1a001a063c50b000d031626b80028187134c00140b7899e001a05ac4cd000d02be26580068157132400340a5898e001a051c4c3000d02862608006813f1224001409d890e000a04cc007090a001204ac00709060012049c00709020012047c00708fe0012045c00708fa0012042c00708f60012040c00308f2000203fc00308ee000203ec00308ea0002039c00308e60002036c00308e20002034c00308de0002033c00908d6002a031c45f0011017e22a800880b30fe400440578652002202ac3250011014e119800480a308b4002404f84520012026c2270009012e0fe8000808f07cc004404582020012021c0d7000100fe06a8000807303440004035819e0002019c0cd000100c60408004805f01fc002402b80b20002014c0570001009e02a8000804b014c0004023809e0012010c0290001007e0028021000d0076002801f000d006e002801d000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x6d40e440899636022458e44bf9aa612fc6aa4603933e1c2c52c870e826704cc4cc424b849609440c0452d934e255c343852c8377269422289a501ea06ea300c09b012e06022ffc71f09de153a2fecbdd0ca62f7a2fdc339030117e64378877136517262e48ac483f707ec5a64413882638522fbc4131c2517be0fd8b4e8397072c578459f8b3e2c022f4c115023a078a2f0c99d00f207ac0c745df933613b42eec99b0d921a8212ecd0304ba34122edcc310d9a30ca2ecc3c907ca0cb41dc45d79aa621946aa45d5897623a431e45d38cc205a40cb85d1800a06420e6cc73039a31c22e7cc3f188230c46198c2513fe30722e6cd030ffa34122e5c8711365164635b899c8a6b0bb44eb82f48a3b1d2438443e591e20f944d2439381ea0e4a247c3e305690fbe1678591032d0f9e49e893913650e3e13182f2861b0bcc50482ec856b0ee450583b08413218442e89b283fb0ad44d341f7933a141c18641d587d604441de41cd8e9e267a0e1c5070ae907062e3863c837f0e3c4d241bb87de1472025c199091d010e021804b030106e64ce85bf0d8e1aea04fc3e71339027616a82d11361002e0dd85cb037206fc0e38b89038607f40fb800b013a07040e68b6916b22dac58d81d5013e2c745ad853515dd027e57a8b09013e2c745ad855715fd027e58b8b05162a2cac59e809f16a107de0fb8b25041202f459c41fd841202f40fe8b3d16a6002c5b545cb823e2eca0ddcbc7178a172c5da81bb176d172e0e38b8504660914115c11f1761071e11585cb03f62d4c0e381fd167d172e5b381fb169a2d145b28b5b13c62d620fdc1c716762ce40ea81c9837a2c820e3c1bd03ee2c9a0dec1fb0b9617340e381c90b9206f22e6c1cb15e5172e2cf8b028b932b0425e8ac28b6331fc0038c808b5732fc0028cc08b5333343d88cce8b4f360c44b8d848b4b268c6f283cb1bcd104e4d184131c22106470744138826269a2d1ce31036638ca100ce39001238ea0fec1f7165608042cf81c1160d07de0fe85a3039607da2d1c59f1609047e5d3811f174e267c2f78ba8823f266408f8ba883b732cc0ed89a5043e32c20c7c18f133916864ce85c70e861afa2cfcafd00f62bfa193c99d0b8e1d0c193459d835206422c9c217049607fa2c8c7750fbd163e440887d1365163620c8903081908fe36486c7059d080e000823f040515c625881968407080c0ff456d8d46266a2b5c82109ca136a2afc99d09f615dc06a86bc89d713ac0d2882109ea10b2095c12f0256157a2b3c64101f602dc0cb455f9342151c535883c8abb033406b85768ab7150c36b83808a8f20d44d045458d36266a07dc63d01f619022a1c6db0dbe0b3a2a0c7510b8218f229ecd531aaa11c443c89a08a7305a4098452d934e24ac535893283c709c40f144198832268a204c409134d013e161804f0591147610e838c8a3718544cc45198bde267a28bc0f9020218fa28ac5790a12144e2c281968a230f4408a83b28a1f268c1e4833706d10e761ce839f032114361a483470301142e4078815032d14262bc80c90ae913e641b89a089e7105c19a840e89e3165c4d944dd90ea21ec0cb44d990ea21c443d819709af196c4d944d581c60d42269c9a3073e038c1b644cf8772283c1d944cd93460e7c071836e84df09bc1d941a39862068c61944cb89ca152a264c6690cce26ca263c9a5133a11ec2e3895705ca22f2262ce1708963862256c99f0e4a12b2209ce0f1c22104c4a089a08987171c4d244c1933e1d14343870e897f21ac4348196895b267c2f285250e920f3a251c9a50f0610c424dc8cb11a226ca24ac2cf0fb112465f18bf88893161c2c48448891b13ec35e448b946e15fa244c99b09de2682243c99f0bca1c4a242c34107c20ec2241c83f134112063c788ef0695110e197844288ff0d0423ec3e3076111ee4ce87510a021a2c1ec43ab9182299c46240ed81da0eaa23cc3b1143e0ed20f0c3eb03c106be6fc81af1bf511de4b58982869b03341a644758f1a22f2239c335081911c66a982d91aa911be6e48dcb11ae23640cb446d832e11ae3ba883e88d325344a9838088cb24bc530893488c30bc450a82ec88bf349c69d445d9b1e06b46c8444f9c36113a22bc27305d911561a0840488a7285c20544518d822672214c335080d0f7621483dd08810fe61fc8e24889f0fe471142a185422682226c5e30b860c22224c951129626ca221c4170819110646189a486af04941ab443d8af628d42be420b8416268a21bc6c70d8110d64b589510e9a260a219c9990c2a0404309442988522662218c9a5117e29bc46143dd87ba2662217c89709760f321ecc3d9133910b629084da88530434082861087ab28144d142a392be0f52150c2a1140a0a8a20ec64d0ca226ca20dcdc90742372a209ce0f083e38421fdc7f114721fba1fcce1f036238821f6c5c711790f9e3a883d887bb03e407d8610878712ec1e143d992ae0f562e386b6874b209c1d243cf8e1a298438943cd8aea291c2bb43c38e9214942ba43c194320bba1d5c0e10c250e96412818a874726743608a5f0d710e2e46f89a3066a0eca1c2c0d50206065a1c1c63d14aa18fa1c0c7f70ff226ca1bfc54b148e15221bcc79113490d8e44482f086af039c0c5435186da28141b7434f910622244d0826d05dd0d360b78196833b30c40ce8c328697) (ReplayFast.packedGroup 6 0x16023b3c8ef03811d9624b804a8ec717cc2f8818a8ec317d41d9475f822a06022b3c31d010e0bda1d5c3ab134904b63f387eb025a159a24cc5ed0bd6062a1f8c499009506ee4d280f5088a06ec3f787eb043e0fc41c64437933a16fc21b475d832e0b3c3c187f08eb72684276869901ba184a3acc11113321c7428c82288eaf0f1c3a0475589f61b243a9c45114a619d226dc4f509b51d3e19689a28e830ecc4fa83ba8bf70cdc2fd410f806e0244087802c8e7f086c0ff44438886269a01ac0350066101239ac9a7087e1014399c17b02f20602397c20503fd1cae39e87170c491ca60a8815505f51c4e07786108e2305440aa81908e1f105c207441f883e268a137c26f078e268a386c52f07450c46188888513411c2e129825503011c1e6af8d6108e2351c6948d328e0b267c2f2871d0c0d1c0e6978d428dff342468f45d399be33ca0faccdf19f107660fa81d88b4b30dc62645a3986e314a2cfcc0b1841164e6058c26846b08d45fc411f823e2f4a2b5cbbb17a5116e08f8bcc88b32eec5e6442d884a169461c44258826168c61144138826167c6064413846a164c5fd4235845a08d45f2422d823e08b45e7411f8442047c5de43f78cb205842e943f5904e138c0d286810a0610b2108c3f70421098622d83f4844b116c112416d88b605b2122c459084906f60de8244839f06f45a481cf0ad62d82110c1bd044209845a541af835e104a2d3c5a7082516c60d785b08df7169c2d846f99b8e375a37bcdc51bad1bce6e38dd48ddb37146ea46eb9b4a36da373cda51b691b8e6b9823c8dbf35446b246db9a9e359236ccd511ac51b566a78d628da7349c69e46d199fe3452367cd011a291b066808d168d7f076c67541cd98b2073235ecc5b03991aee6178c428d7330b462146b7985e31122fbcc01182d002e0058bf08b97002c5f74245969208820dec245037a2c8a122cb1f166d080671482008467389c100422b9c4e38b2044c08917ad07ce0448bd4801702240058bda838f07cc5df40898b9608ac12282330112071c5c345cb83e62f0a2e4c1f317810806715820087f338741fc44139c1a104a2d8ce0b082516ae70485f68b53381c2fb41af9bc606ba2d3cde1035d095e6ee8256849f376c127423d9b0208f211bcd7f046d11766be845d0b4e362222ec45d1b29076e65681da846332a4118422f994a08ba0eccca103b1073663681cc844f31ac11341f998ce07e20facc6303e9169660f85a39812167e5fb859397c208d65e5822d823e2ee2110cb5f039d047e2b5811f046a08b45bf8b5d0441047e08f8baa8ad72d1c130cb1f1665072e55981ca84bf2ac40e5420184be08042d18e368403080471f425f84c2097c2d18e3484bf080471e41af835e37dc2d28dec835f06bc700425784ae37d42d28dea84af06bc6ff424f849e37cc2d28de8849f06bc6fe423d847a169c6c6423d88ba366211bc2370b4e362a11bc45d1b2d076e11b823d03b632f211ec5ab199508de2d48cd8846308c411b81db197508de2d58cc8846316a466b422f845e08c40ed8cb8846316ac663422f8b5233520ecc1d9045e076c65b422f8b5633120ecc5a919a507360ec822f039a31f2117c5b11915089e12f8227039a31ea113c5b1191107e612b81f9039a31e20fcc5b1190d07d612781f5039a31da0fac5b1190907ce0f9823d01122e0c11841f3823e2eba0e7c1cf046e08bc1138b80839f047c5d641cb83f2167c0e581f5039e07cc2e4433b8676268a26ccdef07ca37c217cc87909b1001e003871705f113866a98d550a7a172a26dc1a509c2136a29cc89705e51486000859281b3069c19980df01b113560d285210ad511ce4d3841708e500f64cc803d0a71016e0d2807700b511de4d1839f09a900260048476899714a426546b1912e115a355c1a508590c961968324886b002421a41df83be2662149c1a705250ae615c89a68d532d6c2c58b588d4b0b2450382ca8d470b344e782c68d43153451e85528d3f266c3528a3f0d45147e27681a90dbe21dc28f40ed81da26621a8c3511345113644e844c879f0f3c4cf440b8816269a202c405134d103620689a6871b0e344d2469d8d7e267234dc6bb13391a66350899a8d231a7c4cd468f8d4a266a33ac6bd1339199635c899c8ca7001c3ae461b8c36266214ec29d134118ee000876c8c6f22fc4d2462d918e2692315c8c1134906c60d889668c5300143d54627917a2692231c8c5134906ce0d984628c4b1c3c4cf46198e16267a30bc83d1341185641c89a083ff00040ff461390762682268c00309a106b60d6889886d30da44d14611834e036214fc29f13410a9615289a0872b069402d402d833200b21b8c37113450d9e1b389a286db0db44d1436b86d6268a1b7c36f13450e461ca89a483570e444d241098356042209dc13b133104d609a8998826304c44cc4137826e266209cc139133116b60d385ac8327064c4ce4195832a2672307c6191331183630989988c1706cc4be4609925e269a303c711133d17be34e899a894f24c44d34467925a269a203c407134d0e8e0d284da84531c4c4cf41fb8e12267a0e4c00908cd06d64ce86c70745010602084a713310226114808916c62d642c58b5a811317bc0fd8b45036a07ec5a285ef0112072459b8b1f03f2167c0e581f5039e17240f98ab1138e2aca0dacb31166a))) (q (ReplayFast.packedGroup 6 0x8a212fc4d9130a097c6898d251a1a2032371c4d91095172626c88008b4f13642d3445d930a1b8a127c4d9049d10b64c2845c83af075c2e441d987360762117c39b045d072e0eb81cb085a314a118c39b04611afe1cd86be83e7075c0f941c783ae071a08fc1cb03ae047a044c1d7011110960eb81cb0849116e0e581d708b526e60e581d7085a313211ac1d7039608d2116c1d7039608b2110c1d70396088205ec1d7039602f2209c1d70396104c61345f7801617da37dc4d90df506be26c81ae8b6313642d8425789b2095a375c25f0dd51b9e12f86e6846f261411b423d930a35d411e49b784be36824dac25f1b451dde294852b0315082e3bb820b134126be10d82c2935b04cc01181388a3b14744cf49ab865a26924d4c9a10316265c3b984f891e3173c6028c0e8a2b023c25785148dbb1b8436e819686f323c41d8421f843e0de230ac78b10d1184e30a8a630c25265e40f8821031526561f581270761264e25d88ef0fcd0e3e181838e932326744ab85c70d39162e5ad858b16b1263e58d8527163926364d08d2b08e22312384c99f0d0e267c260874514ae1c22306c7310c19262e0e581d7045a17f424849898766288c1da498784ba33dc37cccdb19c5080626c8dc311be1be42d8825707f216a422782008ccb199452d8590837b1d1434281bc93071eb43d7818a8783090c18382f187820bc22e5c89708c1002e0eb85cb130e2f2442389830015261e0f9800a908f23045da425f9b360cec6ce41d793462dec5be825f03ae266a12fc0e51331072e0e584a504bd0e6e1cd8847134126166bc88891aed080671782009307071c04447bf8f7e26824c0c5fd176d249649289190c4d031606280c30ae925fe4d384390885015e4cd899d0d92015c246497d9336267436485dd00af031c33a405580ae0154164477980ca1de40c8497b8fda03ec167497980f6141c1634215842a0b4c351413f827e118a4bbc30305ed1f463e8899c92eb01244b9496392b2258c2064973806e00b24b8c5b30c1925be2c2849d0f8625b651d854c8faf267427d87d692cf161c2c489b292cb26843bb84ef09f1256e0e284ef054125460cb84b10a2925262c184fb0af520fe18c8897059e20fc3ae494387c60ef24a0c7dd0fbe129449e81328d571404355493d8796268a10cc2050431040e2f781030d31086610c81fe879b141c1e649378f16062a325c64b0b7a18fa49ac0fd0c7d01ae1ce832880bb01ac02e413f827e189a499c3c9076524c6126892f863214d2496c4e70bdd24ae01c870a9247192c2dd81e4907b0b3c41e480d9a4634e46a5880c921726744ab8790920303dc0f2483b90761f7a47ec3e50fd521663fd885891f7141c36148f98876103a0efc9990c9616d40ef8a330c3523b61df89b091cb032c06a85769153269422288a891c7192c0cb48e19b861be440088df9ba2374c20d8db91b7d1dc63b8863a9153087c45448d3819e031c2bb48cd9b7e3732463c99b0d9213b424648c59a66351c6ad448d93361a445268698839f2674167823f091906f62808590817b06f405e81ce837712c40dd48c399c633da032c9a100ca0b5c15048c197ba05645ef48bf9aa60b846aa48bd9332064438888b9807604ea322c5bd08c6043432248b19b5a36fa454c399037d08364d0877713220832051c1c10b8e028a453cbdd0cc22f7a452cc07181d06d60da899c913f037422844dd9aa613746aa40dd819a031c30940d181ba034430948998cea03f42c8486b933a16ec22881070c7d034e24180d309f106d62dd81b490d31dcc31d486790b226641e489a290cb1fac53287ec90bf12c43f54859893e237c3ed484f97ba19645ef484b934a36ec20d86ed1b82374440048479936082c64e439b99361ddc64e439987360e622d7c5af0b5921064ac850703ee03f433a40a38146191241fc89709620ba2406c6df0e0e1b8c6b786e7046e2032411c6c5104520f60cb83ef0eea20ee51987dc9073225c25d87ea88d721d423548378eea04bc2414791933a1b1c3c848358b5a062a082c1050ad920ce0cb829910631e0442d482f8a322662411c6cb136520766a58d5e80bb01741ca481587c20eea409c2cf032e1e043f8481186060bba407c60d0156183a406c6ed1b462004405cdb1100f37046e84805863e14d2400c6fb04ae0fe42d4822b089e08ca1ccc39913611ffe36481968ffb03dc1c645e78bc6179c0c547f3981e30923edc7d914c61f6a3f2c4e70745120625d84808faf1b2433a47d58f02065a3e8c6c909fe19d23e7c8930a0e12ec2ba47cd89c60e8a249c49300951f2e4ce85bb0d8e1a723e3c11301fe1a72236c57f148615e214dc9a105360a64276846c8f8712742c285508f7f0a640cb87750c2d1eee1e484ce83ab0f240ea47b58a060e8a3d4c88309421ea23d5c58507091ea627787310a951e9e4ce85c70a0e257c2c8477f8e4a1dfa20fc949083e26823d2c5ef01a215b23d1c58309d2153a0ddc2e903751d563aa899c8f431c74243479f880a10fc4ce479d811a02440c0479b87ca0ed23ccc3e507d61f9a3cbc18b0ec6012a3cac17b02f21c2a3c9c99d0d3a19d42dd84fb059d1e462df869c8f0b087c42b82c28eff179438a477b87ca0ed209dc999026a279409d47799342081c16982a488fb044423e476d87ca0f843f3476b86761d823b4c4fb0b06) (q (ReplayFast.packedGroup 6 0x2b5e1e883b48f671ecc3db854a95ab048c09382ac9597047408a82ac8f4f26743a887a680df01bc56549bb888a26ea569c99f0e3e180a568c0e514052b3e4cf867b0c052b360fc8c3b18a12b2e17086a4930b00bc4c24ac9885a36b252dc2c314260b124c2c39d1309085617d8215059201bc0c846eb8bba296a152c0df06d100c614e80310549089e4d084ef157d036607980d883f31bac0fc41cd8dd6117461581cd187e1afc62a86d1044e117c4ba86d519f6286c68886ed1a4a299c2e441d98dd60762563c6eb044d1af637586bc958b1bac0e64ac39346105c1978370958308741fd4abf934224fc27c4071888a01c416343a3838a0e8c340899a91fb0f8447e4abd8d3217bc2a480a107092aee16482c7112e087c3f84ab9846213646d48dac94d7266c2778a6a876f0cb41e483b6805f0b3401782c2956f220c250854a956b269c49f88190c112ace1268ab187d611e2557c5250e3e1c52556c5d71a7d229661f85cf0bb62292555c99b047e1a7a554c8bf09ba000c1ce4aa7934e1a1c4b58953094d2a9616783ef093e1f6a1e5c3cb06760da2551c4b514f51b7636e899a8cd72f743358bde81f712ec3a480fa9013340c4048d04954330f4602859e953f369c6d64a878bca2a1c3b047cf8ea21f3a54ecdb906f636ea54dc7510b8e1b0a54ccdc91b9623644e64a97902a27c42424a958c3628cc3074a9386d20396072899a9523023c04a87be8e331c6439389b2951f12cc3278640951b01141c84a8b8a0615d2544c7370bdd2a1e1e88998950b269407a89ea950719fc340818a8a17340c2858d04950317142d64a7f80f20c7416145998b3612742a445958b2a166423746eb98be1cdc62e40898dd602244fc8bd0811302245f549f997ba2f7c4fc8bc894fb346c13b8d18939b37244e68dca94f714ac3b24a79933619ec49f84ef01ca1c7c2f74a7784da204253ac761133d19f6336867b0cfa26744d3843b04da1152182c9a508760c1240ac3411029020e08e808294e719f44cd4a718a5e14c40c5415782ae054c4d84a6d89ca0e8a535c99b127e1cc433f8a2e94cf34dc6e88d4b1b82298e6af8a2b13dd2976131831904711aee5db856b13322f9c5f488c11792116211cc2390d75296e081819693ff258421c8626936b26744ab86730f221ffc34e497189761ada373cd5b1aba175c69f87028d770bfc17a46b78ea207021e6c8930799117635d86b7186230cc6148c1d13fe306a067c54d019e152a0ccc97313320664016818b008225c2011c9a306da04e4099802307390e6e22e839a847b08f41cd422f847a1b9a0fcc1f9045d07ce0f98bea8dd702245f6439b936a1baa118c9b51b65076e118839b03b633b2502c23119d125d61188ce6846f35c411b475b88e2268426e865f0cb6138239bc73713351cfe03e8a048c8b092c0c085fb0e7d09ae32289a484931d6c4cd4219849209ac10c4801933e1d24400451581161452041c08312e926ae47b88ef13560eea30ac7ad0c292106420899c906f20dc4d04839863220e252cc5250e7a161c2bc4785888e1e123d0c7a1133d1e7e33d89a70cfa19b43cf472b8e56267a386c67909ce1c3252bc33104361cba3abc2430ead29561f283ba8727269421d83928843107c2104423883e108a4e6c3a91399148619b8265040a1482309c6131341137e33884df09ee0e8a0dec1bd1339294619882710436080a27ac6770b6617ac2d644198cf213d426f870c87ab10644848408841b0f54106456b83ae15aa332c6651339293e1a183450301293633d8466947b07fc0c04a3b893a1f7251ac50d03fd28be2d985ee945b0f1c1d94a2b9ade08da514c4bb0c79289e3a1812c944b20644d34a1f827e065a323c0af0142191a50ec33d067e0602501c99b140617ba50dc45d0dcd28661168235092223045e449b79ab610b64db8d6b0859238e32788e28d071a14341818a942f144c2c04a15883611bc4d24a119a0628446824a0d934e101c50d840a941712ec3f54a09933e07ec52486068d3719d4527869a883f107c4cd4a078ce214143e64a05850a1f92501ca5b0a8928064ce8c1b0bb627ee6128c3a8c1b2664250860c9017095c4da880a8347374412b419d834606744d848ed8b7a23bc31f8a590c850a8e151899c878b0f1447645cf9882173c60d8c2489e7099c21f84f28e7f085c132872e8b6f0d0c39f416798621b74619416382c6059c4d840e581ca16dc4cc439580ea0e524e6c3a1074e26940c888d7139927ce6af8dd11ade370411b89ef936a36c24f5c9a507c60e324f3c3c91331278e4d082071391278610f86a29393268415289c9053d277e3a285908c5726943168a510c55276e03c82c893b31c7c277854a93ab000c16e819093a324fc2f749cf80f601e419349cd8006065a04ec16302ce02724e5c8ef03d9270e4e1899e938f13044ce49c38e861c124e0c0df134526fe4cc80e5026d1c8e38e872302690dce071839f06e5039607289a2937b17346864169910622244d0826305e905865ee8bdf02c205a40c849bb80f20b0a289c5830a25261607b85c7037d259625d857880a7014c0c84429934e105c21445ed84d220421f8c5310bda12dc1f8493791de0c0449b834a836f06dc114488790fe221c4d948e1934224fc4b2484b8416260c31d480d91d21fe443244d99346136447048018a4a) (ReplayFast.packedGroup 6 0x352c36f8a1b16ea31446e48dcb03f223641d48ce30d5633dc6af8d0d145623120d9c3d3082a0c2c0e981b2974f14043864b05883e105c5824a6d94da062a5d2c7550f22065a520c93f134d06e652081b8974717345ba4ba1934e09cc56d40a1815e028431f4b9f8bb630725cdccf71abe34345158b9a8b4b16940ec459d9b92372c23783a9074e16722a1cb31176e26645a2858b131d063e0858542828305040c74735863a276a021c9a704e62bf439a817b00852e6e11e88c5898a2ce4462842c95bf307461d8aa11736059a50cc31d15bd054e0a98a18944308c46e04a1d83b22ddc2d2ca430b490d9e1b68a2106cd080e50e8202973b1e2c4c94b9b914e1242052c0a50a952e6610f8a5a8e5b13bc2c3872d022526f64de8b38972f33dc5c54b85863a2e1216dcd531aaa0b6c16f89b084bf33bc2e6825e972b0ddc1ba839f00a52e4e3008b129723315456349498cda1c7c312448b9292144c24549af8872060413c89ae971f2f9c59a4add83c62b7213dc27b17092e361fb8bde9717343459c4b8988b212425c3c273125d058e6a98d5513aa0b7c16d8162970b01d41614b4791062d1a2f0c0ef0bc12db65b68dca872b18041ca4b8389223042027c04f058607c610f81f097032d142c5841296ff08f421684c496fb1d245144a438922167a2d5c4fb1485113e2d5844e96f7351c5bccd0d167234ca06ec58301ba15fa50fc0a3143d2dde5ee8bdf02c206a45a84b759a7e30a44528c55158e25d46128c3b0d9e33ec6288d1103f22ccc67186d304bf33dc12f4b739a8e26da5b8cc5103f1014e166802f00a5287e1358a1e96df1bb44f78807900e17225b6c3a7075206425a3c2cf168d299614c8813032e0b3c53287750c51248e3a1892296d7021c1e04b3f8966190254fcd351a8e1b9c54f8d5a9433074409a404b94e2062c25b804a8e271a643488737167d150e0bc871285d7150c1754947883e286420380df055925164a3894513652da60c585038a061c3226dc4db03152d9e538850896cb0c2c4d8489f8d92227a5b1c5d30dfd19be337867103152d864318612949b269c49f8a4c96bf269c1368ae2834330c40d08c3296ab26943c38b54849309240cb4b5d8efa1dc25adc273060e159a5acc68916af17042d64b1786e20db420f8b1696ab235c31b428784e60a1a586c685161902a65e480a8814b02942a74b538ce6266a586c50514d9254605d80b9026502a622d8950814f02a405349d5917e064416ecd5305ba35524a8c4911302263a4a4c94912a1029e05381328d57354c6aa88bf13aa1372272c4e50d5503a60748b0c8cb319644764b518cb219840cb4a43812a024c289857f146e2522257c5130a2a12bc521857e969f1e2c3f64b4d986230ea5a5c5130a9d2d2605080af0c812d1e3ed849d07dd2d0e49f899a83cf098c0f3412b82561fc249ac10712691516083854481a3050c0688196965b220c4d44681965a065a33fc67f0d0226a25a0c8cf11aa26ca59fc0e5027105be2808436825f05bc09784408fe31fb451b87f08ecb12dc3b24b038ce21aaa55cc8d7032d2a7e2388d2894fb02ac31f45a98b52113a208c411082a26c250cc41f06d11b8e1398930898b131455c44d9898a08c426c86e3153d263e581898f1431073653e84c503992cf626284d884031314100425f94fa131412f498b9606263c4c54b3b898a1b8a2e4c4c50b911bfe53e86fe8397263c58181ca8da729f4369445f94fa117a08fc98f023d10964c78b030849116e4c7845a9373263c58189b8846b263c5818234817b263c05e449196061242209cb03131e104a2fbcb030bed002e581800b180230621fcc4c507f1113e262844e967329f46914b3796062ffa59acb0317f92cce53e8d24965f220c252854a965b1e0c3ae8a370fd92cae3a285131653122c2bd4b27893a1552592c8930962204a3f3c893096e1f9a215c9a7082210ac2064b2386e20dd4206455b8f1e18b2175c55b05d60e0255ec49d157a2192590c9a7081a27f42034b1f8a4a144c2aa4b0582862c124eec2ef13ba0bd21c2c14307092c7653986028fff1b1c3ff461181be184258dc5270c492a4e34c869f083e2a4a58cc31d036e115a58bc0e50bdd2c5630082ec96270c7422b4b1195b21e82542c44515092c3e25d8509025912a625484928b47168c0fc4b0d81b61842508ca1119dd13162628b0d134a385c4b08e18898b13144ce4b0d9c2e111c70c45cf9856173a585c99b0fea1fec1678b0989d22c1e58281138a9e28c42a94105822604120d0c6cd034226721c2c6950bfe152c0528384960b17bc1c286988e27037c3894ae593421dd45724b0397e629cc5fa48f1933a307461488f09603269c20b826d080d2bfe19d8a7495fb269c139843f15b510a64d3826d08512b6e4d38adb08092bee2fd83b2829312ec0a44af993de370214fc2fb053d1d7e08e875e95ef16940ec4af589721fb2579c7830fd9274e16589d30599067e618819f18652bc60d08c051866303c4fd4149934a225c18c88ef0f0618ac0a487e895df0cd43ab4aed887e1782575c3390c0108b64c78b450b1608b2110c98f04412ba66088c25154129ce539899e95cf25d467d4ae59342220c277854695c7105c19a842913fa1032570c30315bf021c1794add830201dc1614adb9442102256cc6770cf2062a110c58b0441)))) (q (q (ReplayFast.packedGroup 6 0x15725f1c535112e2fb441f4b4f93360cd43cf89991ace2edc60283c907ca26745f487cf010e2eb458983af02652c8e20f893f16412c165a7876295171d2425d899b126a03ec32c85f50ec2123412982550086139c42b4a7b912e0b2242bc5f30ec60b9430a4133933602e40994837974e1fc43c58a7a8f9f26742ed81c70112304c60d8c29187e1d0c2e68cef17922f44005845d066a2d1425d8ba712e22f543aa8bf9017a1d843b182e508b2090c0908e050896336c3f68c0f0d7e1fec50a8b75188d16ee4ce87430cda16ea1cccb61059e2194259819705322b92096c7b10765017625d889315161f3c2a08a70804726644d183350792008c4cd82731646267c023c99b09de220c4d1879f0e3e14942f7896f0bfe03945828368804704b44cc8857133e1d2425d89a303660cd41e4827308720f7c1eb80471332268c19a83c910ae267c13983af04a609543ca804301b21e74385805d00b629e40588022808f16dc29a876106260c541cc80f70766047408a818102f601dc0238290825b266442b899f13460cd41e4899b04e62c8c1f083e517d22f8c3ca84f3106e2d84096483787ca268c19a89990792266c4cf827316462f8c1d78be9106d22e64cc89d502c622e242bc99f133a1d441f084bb04e6268c19a899b07ca2fa43cf8bfb10ca16ec4498857039d2fee1f2899913460cd41e4899b04e626745f48b2317c60ebc41b485790ae1db2455c99d0ea212ec5fc88ab115e1f2c0e787ec9647107c49f8b2297f326745d387430eaa185453d483784e626644d183350792266c3cf843907c20f94277871f0d3217bc0818b17047e03941bb87f11072029c41b419384e6064a5fbc70b0f3a016a5f9c83f071d2e7e15d84568b4714042ba4481912612020e5c5a3173e072a545c7490be21d8c5388a8a97b31c841c0412d912612ec096850317b20d2a096c749112612ec0964a7b8ec612ec3a4830117e512e625c8a7a9577139c55d4bf5843e1e3c53f4bf394e21d8c0c580fb09522fc6167868083270c744ed4047808e064a5f7c15d03212f8e1f283e104e62fa43a18535112e0c7425d8be317db2fac284853314ed2d862768b6097d71574469861297d31d0c3d88535112e0c7425d871b0a0214bc2ba471b89761eb438d4be78a66021c3e74be5811607e21cac253072a1c2a5f1ca270ec20f244d1471b93061d8c2a04567859e1d7425882e8846f356c11b454f8e36153a1d6c26d0606159c1d6843f04da0c0c18e856713b61e5414a840e97c3281467d4bdb89661fb25ecc7890ec52f0e277871f020516ee4ce85bb0d8e2f0a5ebc2cf102612cc4324bd58e8617cc25a81c0906b1d8c41a4a45948a1142024c0490059276e21f89da8bc3267421f81790bc12f4e33687ff0d3d2ce654f8b38979f13bc38f8a0295a3164c33f4133817613bc38f8ad102650a3e3b1828f03152f360bc82b8979705ec15c428f89721d0c0e0428385060a3c164455b8b8e04fa119c9a512aa156a115c22b04652f1e4df85ee978b16f431b4b4d933e19b43a1822886e30dc45a64b499692065a5e1c451148a1f2a5e0ca0116e1195e32a865713652efe441849713b12ef638f8800977702f422c4bb999f62e366888ac696ff09b459bc2ff13b92026139880895e312745834809887210122e9cb8b15e220242e9816715ed0f3625d875107992cd666d81f487330e644d14adf9a9a357a51fc58f035907d60fa85cd1715185e51f8616954329e41b44371983a267456f837115412c362948b0c96672e345ee4a1d943a174a581c4910ecb2f745a88bde8d7b0c6422b438593421a4c1c245238f5e148c3b241db8d7a076a562cac503b51afe35e86be87f32b1435f422b87f208aa369cb330da52bb65998d38958f2ccc69b41f383e62cda044c089166d227e62b8ac688972fa459a4447888e26944b0844b13391c4e44f899c891b12343894ae995d2267a1e9c3d3134125264a4899e95c72bb44ce4a85950a2692551cae3134d2a4604c8a9094af17cc55149e58792268a39fc0690e7d212e03f80811095250e19681110792250a19fc9e5133d063e19f818e8663138c581421986620862194c32913490fc63d783f084cb099452b4a9f953e26320eccb7f03b12b8638b83808d0b1424167436786ce268a282c26d15c10a8e4ce86850a0a1d0c15145c58b8a277a255c4ab09252d065a08dca9767220c4ec849715b1277e4ce850713bd26e64dc81d896db2db46e44bb1919e372a5d7cc4716e127164ce895f0e8627125d6c27314312ba63a1866d03f5299e61d85a289e337246e588d51b9611bc2ca88cf09e119fe33f8ae8895f1bb468885c91666299a0fcc08f095d072e0e581f89757126c31648078dda201a5d4c4910b252dfe60289b8847309b411c4b3994562dfa4e2c5c70cc920de16682f3071e2e5444283d3000620dc0cb435b93320d4c1ad81398272271409b46bb8d762cd228fc51f07012bc66878b3895771c3420c807b0ae30b3c3f88abb043e0a541618613112e21d42b887ea93cb14943a2894888231d0c50443998732104233fcb9f187509264cd81430cfe040c12448c580f610ba208c41106d50dc6248800515e205821b5c9a306e227941b543d389da21ec30941d38da2117c60d8c29133a176c61f8da9134636e44d28d3f181e280462b8ac712ea33ec6888b331a6e) (q (ReplayFast.packedGroup 6 0x13642e388b70b210d9e1b6802300960a04511836714e610e420243679336251c2e68cef19b6311c60d8bb7038e0224005899d1336176c35c83f90da230146098c29187e2e444ba8cfb1a221b4c1ef8a2306da3814011804b0502267c4cc85f30be217d46ec82851ace34fc21c840d083e268c6d4837507921054694876109a62b1c6a586df143611d421c838706f62e141b380350e1511d659d89ef1456357c6aa86ab02c620a4363848c862f205c02e42fd85fa0c5c179436d933a008c47b899f1042207c1b687630976150452b89968097267401188f7133e269c1b68821103e1d8c25d85410096125c4cb436d90421c6a0a5c14b1ab6026404784dc81cf21d4572403d981e2802011c03d01ce008c1b64399934a17cc3b182e508e90db64d3899d16a61e9c4d241f983f2065a073c023007a26744d38959144626644d183c91686267c34386090e860f8447b8b0d14f20db41d086cd007a23dc1f0899f133a008c4d3868716862564304899d17ce2c341e6899b0f9e13bc38f831d14060e3c073898307311b36441899d13361f3c3e884ef0e3e280c073898314ca023c36646ff8d0e1822373c80d04110dd64d1832f04da105c221837506d51ade18e808705e5118e3bb8ad2875b118c09f87c7032d0cde3ae84b305d100f61f28023007a267c4ce89a70d0e26944ab899b127e182444d889d08f60a3a18ac3c1048602340488afa858f094c19b83b2807b00f44cf414b9ab61b9c16e8a1d0dfd00f61f0899d0e860eb4511899913460f2401189a714f20da41b6837706ea0b1c6948b43154e36a45db81c717922f44598822108b2112c6ec8e0307ca34fc2e6803d133a1d0c511899913460f2453c836906da0ddc1ba82c71bb2288c42b8cdb0be217cc1f085cd1332268c1e48a7906da2d0c6d48cef133a306c5db81c70112305461488a50016117435f8a9d0836266c441899d09de22ac4d48143182214a426f8b02807b052c4cc83c90e860f8451183e504861adc52883b30e6e29243af85e9034a2e142d584bb0e36289c3208315112e00f44c2414b99b626743438743188e28244b48d6719de2edc0e38bc917a22cc411084590896267460d8089182a30a4452800b08ba2e440ed86d108be25d467d8d11158e352c36d8a1b02950b1e1318295059a1a8c46282c6915726742ed8c1b188e359c5ba46b78a4a0f3a1d6c99b004622ac4ce89a70d0e251a0a5c74309761adc1d6814a9157266451189a3079236a40118dd907c20f942fa8857025a336c5318c051155298e4ce8023134e2e9c3b18773044d22ae60d8bb7038e0224005899d0bb61ae46098c29187e1afc13183030836269c3438e0317922f446238a6308b2112c607899d0bb617346778c1b1ace2dd44558dba94f7268c20d8da9133a176c60d80df06da2a745ba8c05181d089e441822694c702f450c8b4490af090c54343ad897603ec3ad8640852325a4390860682d7000c330816a8297298c59d40479332008c0a58291133e268c0c783350792266c3a082550f2a0ab41d6804685230a444cf46cd93361c7c33686eb0ff62af2148c9990296008c4d1833507921d041f283eb07c626943d888831332268c19a83c9133613bc38f899d0cda2a4c36386c9047e066e1bf849d0d0105364ce866d0a0e1d143f8823f0ce9052e011814b07c626941f58480829709cc4cc802313460f2419a8741029a267c0a581450222266c3cf8857031e2c8c21f899b04a61e54385879d00ee0a4402d819b038a1b3242bc023028a26644d183c9066a0f8c3a08dd907d60f9442b46cd8d9a123242bc9991346266c4ce85db176e071c0448c051826306c6148c3f0f622304088800b08ba090c1298cdb0d7e283c2b58b8f133a1d0c4d1833513361e7c2e689a519de311c51e8991064e242c11f86c908f61fc42b3868110ae1e2c2b484a9169a062c3498292947b268c19a83c9180a303c6b3899b133a176c60d8db9134a36a470281d316ea34a46e48dcb082e11cc46c8369088e037c3eb879d17e5283e05e8b45175a02e405d813a93e71bb469985c91a9a27ca4a3cbbd133d20de539867b08091f3e5e1899a8ae3198431f455d859e2f6a011c023133d0eb649f8946804709cc4cc89a3066a0f244cd83ad0e3e13bc441802307ca1f3c41b8b230aba2a4427c87730a4a15c241bc71f134a26742dd89c50e8619b42e3895f09fe2c5c5aa83af032d1f3e4cc89a3066a0f244cd83ad0e3e008c6ec83e50f3e1f3c5078a7510011f3e4cc89a3066a0f244cd87cf1646011a3e7c99913460cd41e4899b0e3e13bc3cf8a93176e30146dc89a51ace36a44ce87430d9208fc3e78a3d0f6220da51ec76116311f3e4ce87cf174e1c6a2b8c9d917662bc22aec9a307920cd45af841715410ebe24e80a10a910eb613983ad141e2e1a1d6c023134a12044d18023134a0cd44cd83e50f3e0eb420f893f164210344ce844717d21684364823f106d0eb64cc89a3066a0f244cd879f004637646dc89a507ca36a45a7843f075e021c5fa83ad03262c4c1e987b10fe22a2c16743af93360cd43cf83c907ca12ec3a48a8b075e1ec409687610a6a047408a8301112e260c1a581a5043e28f21d7c74909760f945f18749097610fc19a83e5075e094c12a80430f2a13cc2078abb10ae18f407b86110f3a1c2c03b805b038a184c2b8887b14f6) (ReplayFast.packedGroup 6 0x3044209867f13350d0e1a283430f39054e0a98998941f269410d8343150926ee10d89ba88231d8c20848ab84ee021c18388aa8b63374412b85b0940304441e482c693ff26642f281de93f717d41d84841933a1d1442049f5838a0184309473d8e7a0f3a4e6c0c7019a184a0d4ccef140a06a24dcc7fb14752616047849d163d072e21281ca92c330744dc493b9682372242dc89309fa216a497c0e50f4904e609c89988c130cec19a8608840f081c38844cb9106132a47fc32d07c60ee214accdb052923de48288ff0c5916c62d885a9045505860b085fd133123ce3ce830304c60bba467c2fb139123364ab84fb0d8523163fc88e90fd922ae18e82f2914714cc1e748a1910612842a4477f8e921dfa440c88913b9102e4d2839308760d4c205486185ca2a0242ec45f0da91c9e04181808c171c9c30548518f3a0bba416c8230d3920ae4718648905320a44d18ab3024e048c0f14829905214943d4899a905309344974817927e0a6a264c8610991183e4cd85b50c1e041c34f457d8b6a2f4a23ac9a70cf624fc23a45778afa292c2bb460b9102182a264c85d0532127c264460b92d224ec305480d8e4a14941e74805934a36ec20d88cc8f8f146423c47a78cee28ba3a9c93d0775185e14d82990c2d1cb61428b688e3719b43a282288a57049c29546cd908e2e3a334cdd904ad1326264851a82b70934402410982b6042230ec11115ad16e660789fb16e1070e3a281c28b5f16e42d746158a320ec21f5c3eb132a14ac1d845c597623722296c31f162914ae091818085ef0c6417b4209866a0eea05bc669099202bc05b8209147d136633d871d0759133e6028c0f15a2266a246c89b0c2911d62538a6f08cd11063fd88a30fe10eb630c8a4b0c0d0e9e5e7899a86cf30ec44f42d78c5a294c220426f933a257c2e2425f92ea2ee20d4ccfb035101be037871083a712742c2854c835334fc12f414d8a562efa0a5c22106cd04ce3a9899c8047266401183c91345008e4d181a9004627d40998335025a376457782c719b6266c4ce85db18362edc0e38089180a304c6148c3f00161ae435f802307d617340a583e5133e19b40998047050233bc1f189a513ea26644608745188e053451e8145171e283c2b541a982660cd44cd899d07ca267c01183e307d627d409684ef134a19b438f8a930d92220c363823f03350536428878f0299052e4cc814b0792268a0a5c9a302660cd44cd8133008e008c1f589f5025a207c410891912420f944cf899d0cda0f8c4d2874507b21d8c0a5856915d104ce13783e5133e008c1f183eb13ea0e9c4d1899d1336311c4d3881f10421a1c4cc83c90e861d8c148899b133a269c4d28687127e09dc4ab88190266176c60d8bb7038e02246028c13185230fc00586b919b61afc67785cd1ace380c6ec8999118215ac5c78c0f0e86264411f86c907b201ec3e58821103e1d8c2e38db91b52074c5ba81a91a5237246e5846f139a14b4313882b105a233c25982d712d6087c4118649059602bc1d64451981e00a21d6c89703590e9e4ce89a707ca267c343802307c626941f58957133624fc3048999067627d44d183c9025a1144272852305c906a619d812d133a266c2ed8c1b176e071c0448c05182630a461f800b0d72336c35f8999118215ac5c78c0f005237246e583a711b20eb40d484ed0d921c442464451933a269c4ab8687133624fc25386f10e021b9448585df059e1a042c284ef11062c9a1d6c99d1336176c60d8bb7038e02246028c13185230fc00586b919b61afc2b58b8f181e00a46e5846f11421572137c99d1336269c49f83e5133e1a1c4cc802307c627d41e889a512ae090c137852d12d625a44d189a513360c5429287cf0e3e13bc39681130b12144c3c18baa826702f41108b45166204cc50c43759a221b4a1b6caf70bb6266a12fccdb0b9a338c68886d304bd0d9e2b58b8e827704ec4df8a88805333bc60d899d19b62e8a011c023133a267c336899a8047008c01489a5133a23cc4b84023933e008c2f985f1132e269c1b38857066a268a1b3c99f0be6008c2f88997134e0a0470282850bea37646b3899d0e8600a44d288f30b8e2edc0e38bc917a2306c044800b1332336c62389a307920cd43b084cf0f62266c6028cef0bb6304c2e686b907f20d9c60d81c70112002c4ce85db0d720fe42e68c1319de268c4d382811c0a37644d285c717a2049408d89ff08e634a40e98b8f17be213c30e87ed0eaa0b3a1b3c763018611442c886c912c211cc69481d3062e2e3a19bc3350f75012e2c8804b0d390c5e42788a717e10a5667785cd16c5052e4ce85c70b221a743c880cb047e0cda062c99d134a255c2e383d91322028c025c0cb075900a64ce899f005219b44cd40299336267c511802910ae2ef2014c3e106da008c02582810872288c2028a73133e266c5de804b133a008c47b899f06ce0c5c21c828106da288c20684050b9a33bc66d8c4713362edc0e38bc917a22d1405e8459089630146078a0116e2338c67b8b8b1a7e306c0448c15185222945c8897519f634445768d4b0e0e002c22e83f90da21b4c36f85db097638144cc8dd91ace28ac11e80c50696225c4d18da9079227bc3b08a7b16761c2c1c38029058503166b38dd91a7e26743a18c1b043e046c3b180c3018a225c16682951a5234cc6a3814b085a))) (q (q (ReplayFast.packedGroup 6 0x1c7c25d88930f4612145fa8764817f02fc5894bf994fe2fb45c94bf58f020d2a5f9c5f10a812fbe35d8be913320f8c5f34bed801e005c0284be793e229fe129825500a1233e1398a7e8e530d541ae81388763266c2ee858d0fad0dc61b883b104a61c4230fcbb7038e187a388cbb7038e29cc028899b0c3f187c4a343b187ca2fa41d8437187ca2fa44cc89f1001e003438540b984da110a018c9c9134226641b88729017200c22dccbe713350dc600f801b119e268209acc1d180a311c2dc40b186e22dc2018c99900620a7438880b102692fa619a89a28c3f18d430f8bc917be2f8a5f3c33f13392ebe385853480a32f9c5d7404d809a01441664be78e6600f25f1cbd1171d168e53885a303152f765c88c46899f133c5b88c468a1f03942874bdb84e62fd25b2c3e507c6179432043b78bca17d41db8998941f0bcc17e8b649173266416d81d1117126be4cd899f135e0244507899f0e3e267c29987490cf61e844cc83c9011a269419683cf0bea1d8438580df014d283e3a489a5088a0cb44d380c104e6094c10d85b716420d7c1ac8761035606fc1f280f7145126be4cf8533012226941968a0f0182266c33d89af0e3a0a1a4d7c08d141e269419683e30a5626641e483b8850f267c3a484868183269c3998286817f02fc06089ae972f30a461f497f99de17345cb4421934e099c4bf4245848a108232ecbdd17be197433189b290571794415409d85a602745f74a9384c62a4a5e9c47113412f3e2898bc2969309345a441d3910e074a5e6c2891341115622a89a697971c5c4d94bc5850e269a581c4b116052f0e38f8baa977b0f845de4bbf849a12125dec24d07612ee60cb87ff09fe1b0a44cc99d0e8a141c44c48fb8e8a23ea202c9a708761012446c99b0cf615b22bdc589111a15ea5d9c74917c9072e60281ca8ba3067c2e881669763226c3c5884a975713a40894ba387ca0ee25c4c41705791ed641387b496ff105c133843f081d277e4ce868713bd2d2618c81688c1b26642f5860c8f4f1e9c4cd4a8784762a1a07ec0fb169103e607c80fc96af062c4c184b887ef2f7c5ee8c311866068437083f6905f27c441783b08ef3268420b877881fb03f42b6455b8ab6269205ac5090af202d40cb45e78bce2d5a077c99d01de2b8a5bac19115ed174e67b8b8b0ba634120c8c1a103212da619683b88b63370437985b096c7225c1794b619126070a069c0d3090621cc0cb415b84e6056a15ec4390579115621c845481971a7406585908e1f09b438740f181e20ca25aac5fb0ead291e3d4873109de291c4504b5382e2163a104c3c7041106462ed8167133a000c0cf8190969f023c042899911c6127c28d4b4391b22f125a0c7550f22073c34042d785ae269201ec99b180a00f259dc99d0b821d0c3ff88dc964f266c49f84ef0d31199649e83e50771130e4ce84470872130c3324b1f8fa20b3a49bc8970a6214bc25d8936963308fc34e4b17883e243c2064b158f6211fa586c3c911fd2c0e3fd82e895f72b5c1dc83e50c4d2b062e3882a8d7b093435e4a97830217ec308450f93460814287485f8ff6217a52bc21f158101ae4d2832d00d521a61268a969007260c43445c99a66353436f8a1b0dda295c2e445d39716174c4018d0295e303dc07a859095d3165449d49958e86121a128c25113292b5e1f18341077129362228adc93ef20a44cc498f95aa11fa475c4bb11de0c0221ac8eb086911de4d183c908ed262e2718112886b225421a41519332038c0a881389283269c4cb8a4c8153088405448619316263c4cc4667866a268a2bbc0d7019a15da12cc89704b20d2a0f9c1f317ba02240e38bb7176a27dc5ef44c989922662205c40b134d02de33380b6870b1a5c1c241cb8396266a30bc61713410d1641d8940846b08d41a2406d80da218251dc23514751046208899e930b022c4c2460f8c1e26622aec08b0ab92b465e9899a88c7118c4cf4abd8f620bb226cc4d9133d1dfe292877e901b20344cf44b98be612e255dcbbd133d2a865e589a6948b2f344d3480996c22682229c809134d0a46148899e844f089c4d043f387ca0fca202c9a708a6101234dc69b1339119623289a68d1b17c434648dd933a291434e460b91ba182a1d6c3ad133d123640f848c81070944041481b90362c32281c81b0a0514e64448538953b090c5bf4019803600640b0401d803e00740b046fd888a0b12374c50911ca1ba437e86988a9f161c2a74a9385f6274a541c8ef0bb226923e6ca830f9a138c2b0811293e30ec44f883ba8b1b111c2c64a3f8a5611fa4f6c647032d02a60548a3e8723267c33d8462835726941c889ed03552a3619a81d495171fec2684a89822226622eec5dd133518364cc85b30c192a064d0830300c20a7253dc2cf0fe129be4b781968bbb13a42ee4a35946a060237fc9a712ae1bfa357ca5f0d5e15b2531c99d104619b40994a579ba237044f78a2b08e2357a13cc017002209e421f82c294a7267c2928ad2949317d44cf4a3f979226645da85fd171128f6546838c8d1b1a341494705933e19ec3824a3b868a2dc24e8cd5d08591c9e4e8899a8497092c39340b9817202ec09a4a2f8ebe0362513c9a307920a9615289a2943b087c3c48a5a9433267c38b87390c4922962d089a48cff303c4788c2b1149104e29382ec868b08840eb8bd1171e) (ReplayFast.packedGroup 6 0x344c3694a059a222bb2028ca0500a1285e5028cfc92eb25d4028489f987a227a503cc3d16e107ce0f98c1293ef07cc60a400b83e6002a044c0891825274e0448c1490c30224005459390c2164a2cfc8610b3d15ae4308c10844308842b541d78442075a05ec0bd0ad524de49e83e507751fae50f89a48dd30c6449b42cb8bca1faa11ac9d30595043e00a810e839708d40e5466f91a61ba21c2c69507090c9619d832483fb07f44d345518cde15424f1c43f17b50276033809c81a7034c4d048038102200a4e5cb11133d181633b8b3a8bc7227430243098bc60c224dac267171126c65a189a492e3272c4d2455d863a10ba261c43f09851426042855c84370f9410d4177904205da12cc3e504b112e63d784b8880b022c20240fd8a1203f24b6ca810301209e4138a06861b1174186496197222b12186c30d158919ae05e81d68ba3267460d85db172d148e0d080190cd6174216dc50712be2a6a036c66d00fa17ac2d9806c82c720a4544415f82c605740af82da89cb267c49489210a461d24272899a8a47267c4cb85f30a45251e2f8874911d506e60dc8b40884b266c2778726855f109415747bb952a266230dc3e507c60caa192c32d064a08ce07f82328c0b170c4e545b58f2a23e22a1c5e50bea1eec4cc41758e7605d21b6c11515962eba0eac1d513ed0abe1b68960820f266c4cc871d0b6a1a7c083861a854b090c157420784e629dc3ca854282b3039408881590c0a0f2409c410b9332268c06f810b054a081c09c42d385a62682435c88905e50b4e16989e290d30c741c7485b800626d2415c78b15f507261f481c88fd723bc3a18ac0851f23bc14747cd8ebe2a5a3d1c48d03151da63e6818a8ebb267c3b18aba8e331d041dd876107ca028a388c54711120bd236ec319071d1b3e29983ce83bf266447185e50e3a077c0cb849f061e146c072893d06d11b0669f898c8d77023c04287430b8e20aa1cbc397134d0af613982bc8d470f2408883b88d1726741fd8743163101860e28061157e266a25ac4b50e9211b231ac4a1019d18ce4ce866d0e8a1d522f3c1a50e1516c64d38273081916061f18b688aab17d41dc4551831616cc2f34017802e003c00989a70a1a0302272c5f1155d07de4d0881911c105fe443896e82fb26743a885c103ed05de34584e482eb05fc0be817702ea193438c86528a87094c385879d00c2016a282c8831371134e20f841708c9133e16782e911de12cc3ae449182222ac21dec243077912162fd87ba84cb094c132445992da154222bca731576266a0fdc53303f50c262e08308880b026436e43ff9aa621c46aa43b1850220642034397868210121b8c9ef0b610d164d08047041613e2138c31d04e20bb2165c2cb0d4601ec223859086472f242fe8be2861b19fc5c8425b90c6216a10dc4bd04b60d2a0fec73303f9056e1eb83df1361053e4d1832d09a5043e1f18a4f04360e5a054c0a90b3d02fe19d844707fe119204fc30310a1014636086cf142233ea01ec99b017e00f45a280bd0d76133c4cf87490a862fb40288999007a2d1405e86bb17d2027a028c99d026a05ec0d080510a4a09e428a40bf807a2d1405e86bb176e26645f484cf0a86000c00c849108b22f2405f809f933e149438f8a7f013e268a05fcbed14e604d40b38abb0c6a18cc5f38a7f07c6053c08789a5055a1e0c12c85348177301433f409f879229d45a64051933a174409a403d88ae02fc4d28be914e600f422b8751017e2694539800d002a0694015817b0e2201444cd899f15761aec3aa876306460c343c585730d6210dc3d88a7a807b00f40bc803f17da266c4cf8abb0d760884598815b13361c7c3a8830d112e15cc04f84c30a0a2eb442b8273010e268444480bb09de2af44c28344864708840ad8b30807b266c4cf8a73007a2aea125c8ef12e100f653980bf134a0c8c22b837113320c8c01e822104962cc21b8c71f0a4a0c342b2827902261c2c2718b9300021d8a186c4bb0a4a1d44186878b0f061d8c2808437142d00f635d803d16e2311a191c0bf134a2fa44cc8a731336267c55d85f50646266435d822107622cc2191c3230f76268a191c99b14e62aec4cf89fd064629fc292899b0e3e2e4c5ed800106e20c3222bc99f133602fc4d28be9133229cc55d85f508ae1eec4d1445794e626744cf899b0e3e149455d817913fa23bc25d8795063a115c5c98bdb010e00041b8834a8763092c191c17902f627f413c8bdb061909e644b8273175d085e1918079042e09e2125c31f175e09f412543718ec615944c5430d897623bc1a540bf817e29cc4cf85f5128e266a095c22108b102fe4cd80bf04422cc40438b1302561e544ce412b82561c7c4cf412b8ea202fc1108b31010e0dc45f4899914e604ac4cc8ad70792268a095c4bb090a021c44b85730aca15bc3588505134210e41398bad09de0c3429c80bb0aaa12744cf89a109de26843d884bb14e621a43ca834510d60ec4167812b032d12164cf85250ed20c743d184bb0a0e160429d84850f022efc1a544858b0a29cc28987ff09091e8e21c8273157a2efc1a587eb043e0b3c46782c300f621aa242c5170d1d0d162068485083e1fd43ba83a701ca0d12242c40d083e1baa05fc6bb099e2edc5f78bc908b212441b8899b17da267c53f8bf9002a004405f827d13ba22245898533010e)) (q (ReplayFast.packedGroup 6 0x51c3d6846915060f74539899b150612b41e484bb133a267c3a1843904e60d0418181b3005e1fd43fd823f0f262454481809d0a662d8c1d686eb0ada234c28b82ce813b267c301872b06f900be25d87f11072219410f82cd005e0e3c16a82d10f3a00cc1dc8139013a056a1eec71f0a4a0cfc48489150f962c2c3f888390efa0f7450e4469895a26621eec07b09150eb6390871708d10df63908468805700844ce8025134a09cc1a0899f00560c741d6899907921d844cd899f0e3e104c5a6402b804226744cf8743004a269415e802b007e266c1be853313122cec4f3402b933600844ce899f0e8600944d282bd00020df4015853303022cec1938998875b26744cf85e51336267c3a1871d0d9e2c4a1bec4bb004226744cf8743004a269415e8a73028e042c3d683410d620df41e489f10ec226ac3b688fd01f61df429280b486fb1ac425d899d133e1d0c3d68341133202042f2871d075a0bc42af81cf1112122441d432787920c9a010c025134a0af41398341000216d4399817b02f21eb401289a500020df41f28495133e266c1398a490ebe00844cc808109b224241768b93112e0f7441c449593120f24256899886fb267c4cd82730f5a00944d28341000227c44fd8479077626640408021127a1c7426c890905da2e4c44b8b4f0cde12ec0cb82cf06f90f7633782ce86fb1df43f7414784e600944d2834100020df4012810b00e62694139800107ba26941f183410d4626641398439133e17943a182bd14e61eb44cd8aed0e3a0204484891f122a24844be86cf059e122431d883b043e1df443589eb032e20e40a3866505810df64ce8073057a16d41be448984161dbc0ef43dd868216d447c817b147d0dfe3858a3e86fb05ec51f4327823a2622040c08113310b9e2f2892281031c744ff407380e601fc040841f082e122454a42d3927a23fa085c025134a0d041218a2d0216266a103c53305dd042e52480d5933e19ec55d40258f5a1e2c01288ef0fe1009607f8025091a268413687ad13460cd406a889b0f1600043fd87f51336267c292871d15de081c085800d001e0954093863706f20e2c04f8635094218ec1ee87c10929081e33d87f50ff612344d08417081e111c103848d16fe2682103c99d0e8a2e9207fc99b091a268413689a3066a105c00087ad0f1623bc3f887fb0fea035448d810b081e0f240888447091a268444d878b133e23fc415862d01fe0b3c5bf863282171ccc4cd899f0c6624940cb4025891a268413687ad13460cd406a878b0002266447787f11236081c4d18999079212344d0841704da0cd4000802513ae1e74032810a804b266401289a3066a23bc1e4848d11361e2c3a089a1133e149c49089a3082e09b419a88cd098226742da8634840f0b9c4cc89a3091a268420b826d066a0004181899f0a4a0c9c4d18999079204440a889a1082e0cd449082d300ca22f40858737040e271a193cbb1144e25b2173c2e712420c9c39985b8864f24a448c833511de1fc43fd8b7f133a0c9c5a0899a85cf1fd43fd89a3091a268420b87ad11361e2c000863b17621f043e2836b13360b9c1bf84e9032e2364492840f088e0df4316492594e61ccc4cf899d0e8a242a173c71f133d009648d89a3079212344d0841704da0cd40008bb1144e0604012829d05ce1d0248dc9a3066a0f2412a87408c6b243c48c8929124a18b407f8b0a892b18d424a48cd8e3e266a1d6c91512360eb2263c74712910c9e3a2899e81ab035459684c7068212344d0870f13450436121830710a1035647784bb133e14943c58a7301aa29cc4cf87490a4a131c1a0879513361e844cc8b4308ad03564ce832701aa15cc1a540d591de12ec3a4889b0f16255c2e3863f119204343d687f1059e13ec46680d516512d0e3b083c913452cb621c84c687db255c1f64a758f2a2e4a263cb2d11de226c3c58073098e268c5a1889704e6266c4cf85250e922cec4cc83c914ea14d43ca84f3091a268253ac99b133e19ec569871f1576242448a8a750c561ec40828b0b0fe12d0e47784bb0f160d2a59dc99f0cf61e82596c33513452bd64778af48f571a642f787ab02252c663ce83c081fb12ec07e89648e4b1c944cf49ad93320f244d646a9968a1aa44c04ab987a20ef254fcd3f153d2a261ba89b10da5299e04685ec864708841918bb694232f2454449f9971a293c4d8ca1119ed205653388c2892f266c4d084ef127e127424b8248843b10fc13982c8835709344d284451362269c196821d035616c41a988149363267c29289a507c20cb412689b1134a267c3a483e1049a0edc1e7871d133526c64f8899893032e0c4c0856a8c6f1c2c23f444b934a18dc4d88ab8844308845c7844b13f204aa57dcc0515f6266a337c749097619ba588c21f0fdd2bee5668a070bb6307452147238e462f1a576c66d13852b1e2928ace958b2bdc0b08a4295832d142c5845a84272e3c42380bc80370c6400d8213152511464ce899b180a176c22841ab934a0f840d547258e4a121a2fcc5f911c52ac64e988f0955f12ec12c4591933a1d0c2c84a97984a0d9a54acb2d134102f605e8b8f089627e45dd4a898cd62f44225832315032edc5dd414b93322ed42fe814a861b17dc186496190c2274c22e85d112c129ee43089d308ba23c44b0411f8cd6047a527cd13158d287e6898aec8da7) (ReplayFast.packedGroup 6 0x34fc383482b86ca04e2383c707102a352a40bcd3f0db61b546a584711a5211a240aca051362287a3d3c53d07fe1e9a168c88305a20292029c0510e56117c0294805986230cc20286e117e11f7e5ba82948fa30b3c57981968f8336e469f8d330e0e351c51589ef098a201c2168dc91b96356c46c83a90d551e9e32b875a8afb1c7404580990af91cae6778be10e551e4e139827708e91e162c184e902250ba617487ed112e2e62199c7450b4503c64d2833301e11dc64108ba68edf339467b89bc8e8f268449f84ef132e2e9c54a4201945627bc100898d15911016619840518610ac61588739871e02345d7473785620a82035c06500d51cae2e68b8c856b0ad436fc34307811b361f1832d0d451b0601e802b1172338c5cd46a98d9a0882348ca9f08591a2e70286c1085a131205dc9d301762f72337c45f08d21b6450d89f2828328ac7028b6e827b04f40a0466588d2207231dc3e3068218ea329c7170e721b14329463b82222ae21dec3e3078e0ef2168c5050ee61dda15cc63b05a229cc336867b15aa0ae44ce463b8eb20b4231bc9a712aa2ad20b1c163156518d612183708c470c642e4461b933a255c5a045c9849a118217bc3030f3a093417b45b997522bea257cdb9134a142c54c84ae84272f44109418f831e1c2c164459b933a257c3c84595812a2f3a28dc8db0a3508ce4d286a311de269417282330c35157e2928759156514de33d89a680af307402b40f981f21e940cb44f78d9213dc099452397060ca2278c24d151912563e78b46891f2e2c50f402f9342206401744898a4a1222194cc1d184a0ca444f407397c201ca245cacd0a462bea234cce308d11226440854a84f709ec37540579706015a243cb83175111de50a84f1178510362098618865f10e4197840c88d3285c4fc444f90a20ce43a043dd878e0c520e9cdc91b96171450a88d503a50f2e19a839f05910eb64d3899708e90e865218814873f1e545bf4373980a303a1b8c263166d0dbe60e8c25133a0d9c44f85230653301452142d5934234ac2e442d18682123a164c33512650a7e4d384390682103214bc9bf0d1d093e2278dd9049d09ee3a38739128908be13982f4842b1d244b241b580c60bd206ec14301ba065a0d8cbc91422116c4c0415b97922d14598858b08b61aa2085cb310b16047a064c3351345031e563899e813b165450a859b127501ce5c68987149d015e6128afa80a7352c36c8d5f143628ac1b840398bae34fc6a340338026003c08a8484805f205c4d0402b93320f240a840278ba2301c33f4021882e2c82004c71d07e21e9c0c540078a66121a000c073004a269421c82730682000415e8a7300422674015899b133e00bc18e8007122a246448b890312b2270c4cc83c900120f244d28341073e0dcc425821f04f624ac0df40098012009c10f89e104f60f4c385875f042a00cc4d687370bb9009e1e4884b06d21c7c497400994e626744cd8273134a0d0448a89c31332240c48b8919133e1d0c3d68009133a256418e899b134a10e41398341043e1df43c2827b00f61c2c0da8039032e014c0df40098c76212c01383690d8e039438f856c800f00bc18e8021133a09cc01289a508720d04015899f0e860af44cd8a730f5a01fc3e5809d000e1c1402b891f1242200c31d89a1091211dc0134007804a00840178273134a10e415e831d133a0d044cf8743133629cc4cc83c90012001c36487d10d3601ec16183770aaa2824484871f12f9001e01289a500120e7c4cc827308720af4010802b005e0c7404e8a73133626741a0899f0e861f2c3d68027000e14cc569891f124218ea003c273004a042c3d68021005600bc4d28439057a0c7404e80070a7226e40858025134a0af4539802b133600844ce82730872267c3a187cb059e1eb4017831d013a001c29c87df001236a41d085cd19de336c6238c1b028e2f2460281f30bb62e5c5c88ae7007a338c67b8b8b140a002c35c83f90da20dd420d8dbb032e18a44228d3f1a961b7c383822f0dda267c4d2841b1b76359c1798dd9145627bc6e08dd104ae06bc115844f049e20146d6842d0d8213943b88a79044e0a5c1e540538006014a013c20b0ee61dbc51389a1032e1c2c0018027053d00264cc80250f5a0084015802f04e6269421c82bd063a02740038a730682267c00483e5065203dc2b985908013042c01289a5057a29cc015899b00422674139843900020d044cf87430f961eb4017831d013a0f240638009059e001c284819701921fb4317859100f62154164836b06de00cc3008a79179a0bca064c76f0f5a00944d28341018e00044cf899b06de039401986010a721f7438f8b4d0a6e280a063c90d121e212c1b5400993361c7c4be4007934a0af4539899b133a09cc21c8341133e1d0c3e5831d07f61a2c3fc87f7047e0b3c07b869b018e1f4403d80c90586015c4cc83c9000e29cc02b899907921a6c066899d133e1d0c4cd834107420ddc2aa8291141224244b5897d03622f2a003c32907ca1db40048623000e0f9c34880e506dd015e4ce899f0e86266c382890900ad02764cd899d14e626941a0821f0f121df413d82c30e1601ec01c869b071a06fc3ff8003172900be4cd802f134213943b98226805f00944d282bd133629cc0178a49157500be010899d004a269421c8001133e1d0c15e899b14e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2f4607866b0112336c60d85f70d720fe44ce8a1b005236ec4f78b3d1b5a10b46ad8d531aaa137443a84b10595042641482cf0872220c18e80870a6a2af41298aa5107a0b4c258852b0eb22e142b78b1081df268c07789a7066a1d5a077c9a3134e03bc21f8cdb1b7201547028005188e34fc19a8043180a268469485f7105233bc2e68d6704e62bf405685b1085614d420a831d06360c4c5a2866b011211741fc86d11bb21d041e483bf06a60d841e28bb5033a36a46e480bd017606a46078135039a15f40c3818502121aaa07fc1a10dc21aac25740ef80aa2674336871d0a4a2652067cce312fd02b64d3879515f9015602a89a280df021c434405580aa26640888b0c80ab268c4d380551342099c4cc8111000a00ac1e48335134a010c551879f088e26743a2893106061de45d1812d00c7000c5a04055934e01544ce899902222bf43ca82c880ab01544d383350ead01564cc89a70222015457e8795059101564cc81110792269c19a84f1025a17344d288ef19de00140d98cdb0e8a19b42ed802b176e071c4308e05188e34fc60d86b907f21b4402a8b45017a274c2e88b9115ce0dd46b38dd907720f6c1f480231172082c36a8c05181e2f04671897f0e0e28ac11e84c5085a356c6a38d331a52010c2828447168101564cc89a709e233bc2e68c4719b62edc0e388610bb6306c35c83f90da20cd4139842b000a06cc088802b0792381469f8087063a37641dc874107b60fa460288b9011217445c88ae706ea1b546b386b7071e0bf45078d2902ae054c5c68139015a352c06f86c10729010e4d3826708e5001600284ad0085014e1e385808087266402186cd1345013e3fa877d0fd9010e00284ad13462cc40eb80430486013c02a89a106e22d1408586a913a6162c5db856b0b9e218422e8c471722076c1168999118212ec13182ff05ea225c52c8525000a29742388d2b1bb225ac6dc89a51ace1c7c69f8aef1c0636a43c280530086090c02a89a10a4a0dc44cc8263000a187417f82f5112e12ec4d2867b0e8a15d428082590f161d72029c05703a6014a02aca4700aa268a02fc9a514361f042e68b8a80ab013c02a8004809f001433d8a528087268c00284ad008630744ce8cdb09762694002867b1ace2cc40eb871f188e34fc4cc8bb7118204441e48221156229ec5c889751bb22acc1638cef0b9a10d4573837500c625a402a89a11a5611c413183cb171a1b547018d4b1abe28ac11e84c5085a26345c58cf719c6015c116831d00be200454187b10c4230146078c25159a30cc40282eb009d018e33d8a5280ab25a44d28999022210d4292867b0e3e13bc49f88830a9e044c4008a830b1218c425187aa8087010c4d1404f893a013a021c005095a010a027c58509a1010e02a8e030086001438f8c47176e14942608745009e0f3c4d084711a7e34ac33d87450abe173466d8b3103ae218411089d319de37644b489a50bb636e46b38621180a303c0318da90399018e2ca85250e3e074c04e865280bf0bb4575874080ab268c00285250cf61c7c02a84c10e8a24841e7855f0662051c24c4055934a0014292871f133213c407f84c10e8a24841e783310ec5013e4b584c68087268c00289a512ae1234292893f09de19ec38f87a9165e266408883c9169a1d8c09d8821028a182435140058e3e269c139852500860d043cf80050c7626642f282290e8a267455089a30682294429583bc800b269c139804306821154292804f1662075c0028b4502161aa44e98c4700863014186867f1722336c4ba8595134e09cc14f841f06821e7c22a85251ace1d146ec875915ae11fc5de893d0f6229fc6778be119c617341ba8cf7102e2e2c3838a2b047a1254345404f933a1e5402787a908fa2662027c9a10842268a021c043133a26944d185950a4a269c139871f066a2bf45af879f16421e544d0841f03aa13bc3d488830f9e26641678111079223bc096819a8087269c0218aef1345010e4d180050a4a1d14336871f0eb2176c5988b4502161aa46b38c47132a075c43089d308ba336c1fc89a71566173467786d11bb2162c5a28e051a7e26645db88c114020b24116856b04aa173c0218b9118362f046028ae71486338c1ba85d315ee205c14b4005934e09cc18e804f08aa0154292800480ab26742f089bb14e9001602789a704e60c744d1829f083e269c1a08439106e1c7c21089a109de1ea45978883074e0294583899901ca00145728111079201bc09b404f863a269c139805514e619b43cf8ae301de26741a3833513d2085c03c843f13b618040ca804f08120bcc02f82230516018c1224055934e015457789a280ab1494067899d00aa1ea44d08b5f1345033e29280550e3e265202ac71f036a14944cc8111134e07246ec8c47134609346778cdb1662075c4308bb70442274c22e83f90b9a1b444cc81111b7226947028d670e3e01541e485d1180a2e446078ae717820dd4671881719ee2e2c3838a2b047a1a2c2778883014a033c6d4845083930b244d141b5933a268c02ac31d134e09cc57e80550f2a104a02ac9a7087e0c740f581c900f226640888273066a10ac1e48b5f15fa16c44d08795083e06d42778b2f13ba2f1c02a8156842f09cc12682170a590a5e38382951671033e50a86c91332167450a815509d2033c25282968b2b149404985948e0f) (q (ReplayFast.packedGroup 6 0x277c3eb86750d9620cc258849f016e13440ee88db0fb603b44c1406b934626941f181b501ea01aa0dac005134606d433d89a507c626744ac87450a0e2bc4035c30304c601aa0dac005134e268c4d2832d07c606a418289a7015a26bc5cf41a9934626943668999133a19b43a285250e4906864d289a316be19f44ce87451346269436689990a4a1e820cec71f0cee20020cac8c71079063e5408056823f047c5c7418788be1b620c2c7890289033e66d80ce82b3217c40941578e2e1cf20aac96b0e9a18920a9c7950e1d0546449834a828f2b5447f414591261fba09ec80f0f4a183c0cb413787ea1d72087c99d12be166c58f410b8bc62d5a084c99d1836176c54b40ff8a521cfa04ecae90b2e0272078c5cd19de2b9c1ba8dbb1346106c6d48e0519c625fc40a82d50bae19bc2108d288043269c136802080cb24fc3e7406389420d3c3ec405184a609c2015c3670bb60dba014c71f00a1001601480050e3a19ec2928286800b268c4cc86cd000a00ac1e08091011a2d544d1402b8a4a00ac38e80290cf60a1a02fc9a10606098c19a841709e60e7c0bc822f11e61cbc10282ab1391015629082631566048c17b405189de220c4c240318016117460281f2805737646b38bb7038e21844cc811119b636e40288005188e34fc4d18da907922acc67785cd180a022422e83f90da200c44cc8111005203c44d189a50cf60014246802b14961c045388a8300c500ae4cc81110052268c55985cd19de311c66d8bb7038e21840028051180a022422e83f90da226941e480550cfe2e445738375181e00ac6d48dd91ace34fc084805f00522694246867b0e861dc43b1871f0451017e6948c1d021604a46128e031a96017c36d8acd143603fa018c9a11a5611c4131830300de0f2c22f86d500ca2d147018a1b017a19fc5c881291a96357c51589ef100e37245b6815500761ca41ad803080ab123449f8bb70cf6187c05e84bb168a021c38f84ef110601543e7875d05e2261427587b10fa103fe69f8c311866101407f405f99de336c6718cf70b9a1b4422f8d3f0252205c6a5805e821726641e48111087e139433382730592063c351879500ee04f4023882b081d04264cc8111134628041e48005176e26940288c4704c60c0c03783cb089e2d1470187b1017a3014607810900522694246867b0e861dc43b1871f0451042660e8c2502122b346188c33080a1b84541883f05e61ce406f80a682132664088802913462acc6778c47176e071c05e89d30cfe2e442e6830d0da226942468da91bb2359c6dc867b035237246e588d90e3e12ec277888315061d744c284eb0fa103c629280290cf62b4a031c4bb0526170c08440538ec61472028c10f1342001418182630d6e2d143358d671bb211c46958063188e34fc4d18da9065a1b345da80bd13a625842e88b910eae24c466d812912ea352c22f86db1abe286c51589ef026e043c4d08029133a042c131800500a224c44d1891f028e014c53885c109e9014e4d18029021e26844ce810b0e3a098c00280511262051c20b8921122a018c196875704ca0c0c3a283e30cf60f3c3ac84990c2a0ee41698b15034a14040de83a304aa060414e820b06aa0b0402980f0826f380c59e8dad085a26344bf8ce31782301460740539166186a028cc4700522674085810f1342001418182630d6e2d14335806313461b345da80bd13a617445c889611b52359c6ec84711a5634fc38484d90a6614bc28c849906e61b740298147178204a466d8e0300a2352c671845f0db6357c4bf8a1b040104a666d8cef0b9a097a087c10b0e3a018c1f1899d005200143a2810f07820ad409488a2821f043c014899d0e8a042c41487711346051c24c880c821f380c014899d021601b46dd882919b6359c6ec80630bb6306c0028c47134636a420d86cd176a071c43086b907f2043c0378b45017a274c228410f87e226743a2880d0bd61d1a085c0631332044458689a281df098c5de8319049a0d0c4bb406380522674031871d0cf614944ca406d80da1dc41f887a280c7268c031899907a2044418a800480c7268c07789a108e234fc69589a50c6600a433d899d0e8a242c285800504c624c46778cdb188e2edc0e3806f168a02f44e985d117222b9c5c68d4b1abe176c60d88610d720fe4368845f0daa359c515823d060626640888957079205446ec8a01089e1ec408589a10606098c3bc88ef00c5042e70184c5085a26344bf8ce31782301460740ef934600a44ce89a5133204443b8867b0e8a00140b1848d01de26744d280290cf61d144cc811102c6255c1e484e50cce23bc1dc812d1682011c105850481df042c3b180ef123a1c7c11485310976171c4778109106903be24683c9133a1dc449f874512ae19ec30486ff11de04b444e82e501de2d02085c33f133904260ac864881df29c4254405594f22542014c9a3134e03bc01482731542291414f80f5087202b41bf8011021e0d642db40298052267407789a7000a1d141e08533057100a64d3827301de00a44d08421134500a64d18055105233bc6238cdb133a176c60d89a701de30142fb86b907f215f414f841f0e3a19b42ef850b0da238140028d3f08361084694845f0e8a359c0848b450cd602242e88b9115ce2e346a586db1bb21b345da80bd181e2f04671897f0e0e34cc5158d471b52) (ReplayFast.packedGroup 6 0x2a2171c665021101ce5988ac080d736a44d189a11a5201cc69982b91a8e286c1658a2b005a2be44db86f71aa6355445f825910f601ac115425d971a0a8212bc3751512097437c41079b52268c6dc8a2b15f208f437b82930456097c12b88df1b5a26940838bd3136d02a65a2858b0151042e25c89a504b6042a16ac9a504b6251c14742d38142065a15fc76305590aee3858988856f1dbc69942ad91de0c043d142a791de171c1c1427f91de192a083ca1b14562be437b8109052637246e5822b0752236412f86ab020d09be2c1811284b726943c5823284a3033c699814684672694172821b934a23bc0e6414799c636a469f88170e0e11c46a38a1b145626dc0a342199276027443f854c828f36a44d18dad05d6237c12b825f028e08aa10bc5c711de12ec3a88382840f0b94464420187021fb20ffc4811b7601b20eec4b30ae101b6238806c8387075c19141bd93ee23c20ddcdcb088211ba0dccd29025105664498158835333bc66d8ae7019e068e67188170e0e04220ccc897071d05165818567037226720a0c1bd159903c66778ae70b9a0dd44d289a3083636a46dd80f1027b2f84671881719ee286c5c586ed0e0e06ea016cda90059048e69589a1136e27446a98d55117e1c0c1718ac50529047e2d987ba80db1b6456f810880d7091454c81a280ab02f4423811e805b36b40d440099346001403580550a0600244cc86cd079200b433d8955103224fc30481630e821a8c3d883e50f1e1f9c0a8825b04662c92016c009133204444d1806d134e02b41644009800a0154281806b13461e3c00481230cf60fc4172848d0c6e2b540164123801209cc4d340418daa207450d8140805b0fc413e827f11261c74281872d0932069c156870b0f3a11e41c5821b03310026035800500aa1e3c38e850300da268c016867b12aa206449f843504b618241f882e5091a182c31b872d0932069c2d985af059e002444681c500820c0c26982170402048c4284041824e1d041e4893d0f761324407813d022e00bc3ba862911a22d4a016c06b000a0154414878f0e3a140c03689a3134e0cd45778b21178a005c056817b0a6a1d0415d893d06be07fc51a885111de1e74295888502a212f4020802c824f094c3ca8bf682470814153404180820c8424c819880ab048c4d180551341048e0358481000901b64ce866d13461d140368163049a2acc4d0812702461d6429985ec80db00144ce866d00d6268c036899902220f2450081c3000a01ac4ce866d0f1e1d143d8810f097605120e1c2c90e820cec19c86370f3a2684131881080db01ac002899d12be19b444c826f0a0e18cc4d182190386140c0368893066a2bbc3a0898310b20fc40ee406d80da269a0e1c219000a224c035899d0c66257c336889904de141c3a289a313420c0c13182f51022081c4ee808d01221d640e185fb06f212dc2b3898304a20e941d1873684a30afc2394219800a01ac3c7899d0cda1d143d8810f097605120eec285106506ee12c8a2b0456202c12241af84be08aa0d4cda913460b5446f8257048a08ac0a3c1af0dee0ba420d8db8820f26dc12b8dad11bd03b66d682d480d7268c4d2832d0eae001403589a1035202dc49f881910121b344cc83e301da11e416987b1150a26bc15d82b7045e020455240ed934606a44d2832d000a049c09180ed13462694366806b03520cb405b89990a32048c0938005134224fc40c88090cf620a4449871d0f62094c3ce8a8503c60aec083822f059e06ec14d40ed950a078c15d8534816f26941f1832d016e269c4d2832d04a60954076814703f902de05b83ba834333bc2e686d081db26941f1832d134e1e5420540b7934a0f8c19689a70726263c1a98b2080d7268c4d2806b065a0864126825103ba0faa035c9a3000a01ac4d2832d150a26bc15d838e80d7267403589a50cfa268c36689990e3a1d14292862480d726944d18005034225ac4b4806b01da00144d1832d0eae1b3405b406b93460014076806a85b304a436a82a1903a042650d8a2b0dda2be41498dd10456095c12f406b800a01ac00189a3134a0cb43ab81a10cfa1b345da899907c637646d4899d10821d144ac8507097e1f5c57881971836071c4ce85db0556141c4ac8d2b0b9a336c67789a50cfa0c0c20d8dbb1ace301404485d10d7e1b4422f806f168a02f4607810902521b6450d86ed05ee098c44989a5065a00044848921087220c41c682d905760a8417981c50a661ed400442f7852608ac12f82571ba22be45158adf1a6625fc6718bc1188d01ae4d189a5065a1d5c0d0896912d61b34002806b01da02da083c9990c1e28cc083423184621bca175c2311b850ba64f786f285ab27bc6e142cb9a9a358215ccd4b0db50ac66a58d608557218435c400b80161ae214ec86108b90a5e005845c8527380c37d425f9c0616a212cce050df5091670285a8845f222417940098012266a111c86505d1085e50982b080a7014c4cf4201866a0e7a0f5ca31092d07760098a6683ab0d042da40ff8cf203fa0aac155133d055e0ab899e83a726544cf41cf82222c3205cc0b9134d007e19789a68037007c00d41cd87da26920e4c07f100506f607a8592836b29243bd407380e61caa07ac2210ad503b64d2832d135e2a1415d838e816f140c44988190cf6266438e899d108225643a28507039e))) (q (q (ReplayFast.packedGroup 6 0x5c64d285c712ae1d14292867b0a0e2f9416d81710af60dc436288230f0e126c473843082ab14943a28948820f14944d3867b0e8a1d64559401b933e266c4d180a1134e267400d810702aa00cc0b181a2820f006c4d189a1020e0c54019809701361912024c03311061c042f885f5165e26a416381a50c02012424241a3829a13bc49f88830cf6149455d85ff0be2158c26a89a882c7093429082fc82ab1c7c0a684ef134e24fc4cc84a10f52132c2938315152a11340d541079332028425689a68037307412680a1134e267c4cd867b1b52268c6b38cdb1662075c5a2858b0a4a165400d88830f5205344b78999176e2854110822d01ea274c5588c25053a1afc12e8dd912ea058c15789a51b720ca462380b119c6285c12b81a304522cd200dc99f0a4a162c5a28c1d133a0934050899b1346336c59889a11a56376413784911792070c0ad803108b606f4612825d0d7e25d422f82af0036268c126899f133602844d385250e3e19ec3a4826f055e26941e483f512aa2aec0aa86250eba150c0da8aff073225a4412878d0b7a18bc304862b03f211b449c82be803711c400d8c470162041a194c9a707ea0b9431b42bf9196259a157c3e1065a27c2137c99f13361c7c05089a70cf61d244d08999000e188a00cc0f51782006451d425d983a30941b383f7065109263a484b90976123415f41d99662070c0ec414196620502114cbc90b162d145988393180a02a20eccc05181d05062c58140833730745988221168a08b407a835e82ff015c4614145933a19cc4c886cb0d8a242c3aa82cf12ae0f6425d861b028a12742c284d1112a15a432f817e803b033c11440198032007454941079a7e1b5466d8ce3142e36e44d2858b1b52359c5988469103a04240838dc91b96351c1d488d911ae34cc0cd8b77166a1cc40ec422999b6205c6718a171b7234fc6d487070346041c50a8d47093a161469986a11a55066e1378d3f1ace066c238826304ba000c24e858512de0bec2a9888912b507d666d8ce3142e162c59884ef1106291c3e18bb708de0abc0fa419b934234a427788830f860d3a085c45f06a60a82050c9a30216266c4cf819b049202842dd82291212298448f835708761f3c38789a086af26942de89708453266c0cd899f0216268c12480a1178a16ea050c00504e61e7c114890912d6248448f8915014213cc3e789a084532c0411489a084930cd44d1422986e6101a0b8c66d0d8e16fc47d410b9336267c38f819b13460cd40b8824904520d5c15e870f021610ec24089a48217266c4cf819b134605c41248357133a209c08589a30336266c4cf871f02e209241ab89b505790d5e292899e867f1c7c4d0802f023e13bc441849d0d9a15241b785ee8453267c0cd82491336268c0b8871f0452149427982bd934200bc2778883014909264d18afd1336066c4cf89a302e210a44d0814d110613bc19a871f133a1d0c19f84b3093a02942a48701015e092422989a48493171c4778648845326744cf87431336268c33683350e3e150c1148525133d05c619a871f000a09cc3cf8171121225ac490891f122a02845bf89a1044e07ac2778883029a109426587730a92152c124876303161bd41b74171800a0cd4139879f0e3e10a457e8ba108aa28344d0899d088e269420f84ef110605342ef83a70e8616841cf88ef02e226942e387430a521c0405187eb06ae03420b8c0a5070a0d6c02540a1866a09cc3cf871f133a1d0c05083350a4a150c1e740a1800212e4050833504e61e7c38f89b5057a26844cc84ef1106109459381eb04920f241a283850a9215541b787768143269402585250b42171c477849d09661b2c36283ab014218fc0b8888708b10eee2a18b4c8763021404a8b0883f316543a481f88747165453741598b2a05620eccbb703b109be274826e873f130c5d0439395ee0fdc0ec41418b7217f41fb8bb702810af6250871f057a26d420f89a109de220c2658a6b1351047e4cc871f134200bc2778883029a24fc45089a9015e047a1c5c67b133a1d0c485419b8336266c4cf871f018d0dfe4ce84ff0d921a6a017c9a1110600ba1bcc7f5059e144c5d54373883e1f3a1b8c95f0b8e1d0c5dc428193420a6444184ef0f7e065c1408b2315c90cfe4d0829903f60a141d88605083e2b920fdc9a109de220c548899d0b76181440d86170ee62d5a0cdc9a31336267c0fd827315b62bf42238439133a269433685c70e861e44065842915a6282429485f11306268444184ef134a0b3c477871f033501ae677806a83f7266c19f8371133e266c0fd89a30cf61c7c19b8a490a4a18621b8ca4713310dbe070864683f7268c0fd843f17410d865248a0883f7268c4ce899b066a267c33685430e8607ec35e435f984a02c21adc0c306ad0cfe4d0833f09e6268a19fc99d13360cfa1aac47115bd0d4e23886d8818b1d8c062404b933a26943a185c711de012a1a7c4dd0daa09766d489a3142a142c12e4321933a1d0c25c832083eb07d40d143478a4a1d142d5434389622a2a197c7b105d90c8e19a8b2080d7033c0354321933a062c34185c111b905f60be899c8637351c2e68b78862b0c7c2e440c5933a1a1c4ce874301890c16044829c860313f421e42fd863e180423042f7883a146c4d942eb865a0f8412689f085d31d2c39d84e082fb1a240be40a99662) (ReplayFast.packedGroup 6 0x149c04b809b0d9e17ec2fa8761058e04b438587cd01be0d440228175043e1e0c52d8235031a216c17d41758a12189c2258233123a137a09fc263139e0c744d1832d04ca1a9409f832d0792025c04d86cf0f9a0e242aa40738036068c6b389a31b52266c00c899f003a02844d3896b12d2376406c8177133a01cc6dc8b31000a070c5e481bd08e234fc0c285cd19de336c59881d70386274c14e86bf0da202844d3899f1bb225a44b5871f094211340b88d2b08be1b546238b9102522074084809d02ea193c0d84185988e14942e68cef19b62cc40eb899f000a070c4e9829d179206f435f86d117222b9c1ba8bb7025630740508185035202c46128c05181d06c62598a8a8347006424080d8820b1e3c47785bd12e210c44828104830b1c7c04e8477093a12cc3fd84d10cb608620bac4a10e3e37246e585c5013a285446a84e90a92221c36b817482ef02844d38999095905c624684cb16ad036600d899b02a2268c4d2841b1b7602844cf8dd9003600642e68cef133636a46b38cdb1662075c06c80050386274c14e817100e6009c35f86d1188e2e445738375035207645e041718142269c4cc84ac82a326844cf80a10346269a039c2631346099418e832d00f201cc352813f88c20bcc146828b0512289c1ca40d99336268c4d2832d0142269c4cf80d90792012206cc0a1134e26642564073812e28bc30040498cf60fd444984bb15761d742aa87890f5a1db2015c2630b8e1d0c4ab831d11de12e433d852509760cbc2ca896f05aa1f4428086c70d8500764cf80a11336269c33d8a528037006405089a7133e266c33d871f1b52268c6b385250b2a006c00e84b90976376401583c90092268c0508d671b52266c00c801b133e1c7c2928745003a269c6ec802b079217346778cdb1662075c0e189d3053a2d142c581b10b9e1afc36883cd065a051c3d8825504a601cc5c88c4680e72b9c1ba80731b76092c4a388ef028a17d42aa80d9070e1c2c52681a5112e2e7414740738142267c4d1899b0036006400e8d671b523764015841b079a2cc40eb81c313a62d142c581b10b9e2f240398c47172206a460281408093269416a89570b8e092c47784e30a0217d40898a9b0b0a1b1c3ff87d1027e0cec096402b8b9a33bc66d8b3103ae070c4e9829d168a162c0d885cf0d7e1b441e68d3f179201cc4cc8bb50bfa291c10b8b81134234ac4d28dbb005611c422f841b05b10076292800509762d8200dc99b133e1654292858b168a00642e68cef0e3e268c6b380a1134e336c59887490976376400d80490f6203d40028bc90386056c01881bd00e61afc12e86d115ce0dd400e80190b9a33bc66d899b133e02844d389a3003603d40028bc900622cc40e181bd0d7e1b44039815b04ba2b9c1ba8c1d184a012412982550f620f246ec871f0a4a1d244ce8da91ace106c1968c47079e02c42fa8555035203646dd870b070e06945268763112e2e7200ec9a5003a23bc18b81cb176e179413f8a8f0fa103d61e4871f0a4a1d2424089a5065a073c07a83e50aaa0f3a024c9a300360f244cf899b0142269c6ec871f0a4a1d2400c8c1d0b2a17346778d6719b62cc402489ab1792070c0ad8031037a01cc61286bf04ba1b44573837501ea051c196801d0162311a00ec01d1345051e3b083ce81eb12ec3a4852507ea224c0a887810f121d8c07e401b933e266c0508dd90e921654292858b168a00646778d6719b62cc40eb8999176a02040a585fd148e08b44e98ab10a462684695829d0d7e25d4573845f00361ec407a84bb17ca05c207ac0051792072c128401b99b62cc40eb814b13a60a7455886bf176a08b44cc85fd0a4625d44cd8a471a56117c00c812919de2b9c60e8b450b1603d461289a10142269c4cf867b0efe25a44b589a30e3e1d2400385251bb226742ca8da91ace118400d8897179214540e58a15019e34cc0ff814682e3224c123406d8f120542024c111079200144a189a509761e3c3cd8150803737644cd8999148e34ac4d084a10032267c00288930142269c1fa85250cf61c7c6d489a31ace01244d28db90976296410c806d1a66006c0674049800a224c4cc804907e21284292871f07c60cb423c87530eb2183421986390316260c1bc8184809300142f584990f8e260c3c484bb0f31006e623848a803302844d3899f133619ec38f89a3049a006c00c831f0e86035c1e4817705d600cc4d2895702e2268449f84ef029a012436782ed03d217a430483b282ef268c05089a7133e266c00d8019063e035c126867b0e3e05dc0a68155081a0bac3c989a482ef266c4cf80a1003600644d3831f0cf61d0c38f8b1b049a11844d04171863e118417e86cf0bea0b1a0aac5f1020e0eb44d2410787c20eda06bc743049a19ec38f8999010212842f2800708c20bb41b189a104ee24fc277814d1052132c309814311422a5406b85c113d9006600d80a1134e267c4cd867b1346006449f814d02ee291c4cc82eb134a255c1728465103e1d7200cccdb1662075c050899f1346266c00d81070386274c14e8b450b1606c42e786bf134e37645e485250e3e19ec2ca824d1b52359c4d08d2b04420f2417589a51b72255c2e3815512d625a40b88d3f06322d242388c47169a074c4b78b91036a2bfc5db8a1512ea189c22f821f0daa006417142218a4a1c7c33d899903a5)) (q (ReplayFast.packedGroup 6 0x70c4e9829d004e1afc3688c05181e2f046ec8d6701e1035e4d0888307fa100427289a311c229e41e48368818b2694062842113450316062899b133e006400d8a730f2a1c7c40085f50592268a062c01b0137266c022801914e6267452989210662268c000875c8037267c4cd871f003229cc4d3801b01362684277893f0205026e4d3899b133e001402285cd19de2cc40eb81c313a60a7466d8c4707f21b446b384710036024c045809b08de268c477884f179234fc38f801914e61d2425684bb126a145c6ec8bb703de04ac6958b8308be173c36a8b910252025c0628a730e3e20041e48a53065a15541bd888d0d1e107c48384e306d62ec43ae40c59b7236a4084409b8036269c4cf899b0e3e0064539809b134a266c022899f000a269c4d185cd19de2cc40eb81c313a60a7466d8c4707f21b446b3801b0116024c50a84711b76213c5e48d3f0e3e00645398749100212b425d85f51bb217645db8517126a04ac0f78b831a56173c22f8b910daa04a404b8da90211026e4d084ef127e040a00dc01b1336267c00289a70136268424680d713460f2406287b114d20362062c01b018903664cf852501b103164cf85250189035e4cd899f003229cc4d183c9065a035c3d887611575035e4cf8525018a006a04dc01b1336267c00289a70136268c1e480a101ae1ec43d68a690a4a036206bc99f0a4a035a06cc99f13361c7c00c8a730c0625a44b5804511de12e4400894709761d743b584e30226144c2c485870f06126c3f4862d12261da206bc01b018b0114477899b133e1c7c00c8a730b2a20041bc87f10d021e2c2c2898b0ec502864cd899f07920064539832d01421ec43b08aba8143267c29284451336267c02288ef0e3e16543a484bb06f21a04111858500f601e4594409b934e266c4cf8005003612e404d899b133e269c4ce874313460f2438f832d01421ec429281468143266c022899f134e006c4ce874311de051204dc47b133a23bc172825b0189006e4d2899b133e0064539801b0f62268c1e4832d0ec22aea00dcdbb134a01142e68cef1662075c4cd899f000a070c4e9829d19b6311c1fc86d1134e2f2469f809b133601144cf800501b226942e68cef1662075c0e189d3053a336c62383f90da22f2400c89a31b520f2419680a101ae268c4cd899f04c61c7c022801914e6006c1e4832d043e149440083790fe20f942aa40d7983a06f40838b9102162b9c1ba409b934234a422f89a31b52106c04d899f0a4a035a04dc1bd172204a415c8525133613bc441899f1ace34fc38f80a51bb2026a06bc99b1342220c4cf84b90e3e006453980d7164d02864cd899f0e3e006453988970a4a200425d83790141042e13182f3134a268c20d8da9088a36ec6b38c47180a303c6128dd91a7e11c436a81a902122b3404b8c310252060c1418d2a820f34fc23880450b9a33bc59881d71336267c00281c313a60a7466d8c4707f21b445e481bd17222b9c1ba86d5183a269420d8dbb1ace149c6ec81a90212025c0948d2b0f5230145db8c0f02560d7a06cc0450b9a33bc59881d71336267c00281c313a60a7466d8c4707f21b440138b9115ce0dd46ec8dbb134a359c4d18da9083606a45e08c05181d028647e855480e71d4427d85ab085e104a022c045133601cc523899880e7028400c89a3066e04744cd899f01fe2674399833500e6011438f84ef14e62b2c2928b2301b217bc20b850e81ff292438f8525169903664cd84ef11061c7c052801914e60cf413e8b230f9e0ec414040a1808a01cc4cd899f029a006453989a3049a0abc19489a480e7266c00c8a7300e6268c19b8a49157501ce4cf8525133e269c03989a30066036412682af1b5236e40d580451ace266c38f888313b202840b181ea81432cc40eb899b000a070c4e9829d19b6311c1fc8bc9003229cc38f814d134e03fc1e4893f0e86255c5a681470142182207fc1bd172225d456789690f522edc2778b2f110617fc1e4893f1bb22d142c585950e9220040cd81471492338c304813b142e2a242248c0503ea198c5ef40d99336011400c8a731042207c3ae4073934e01cc4d140d7927e1c7c27780a5169a0344050c5f1132d026e26e82a0808b01144cc899b133e1c7c00c8a730a4a0a1a022c99b133e1c7c02289a1003214944d18335066e0eec08e899d0a421cca04bcd3f08e22072022c9a7012e268412689a3008a267c29283c9055e00cc0b189a7134a25544cf899b0e3e2b3c4b4896b003229cc55d81370e922bfc0da88250f1a119431388f7127216f431781f9057e11b204bc4ad1331011600c89a1049a0c640b4899f0a4a37646238cdb1662075c4cd80050386274c14e83f91792268c29084711a7e359c6d489a71a5629cc2ca84ad157625bc50a8999176e041c019812b1b720bf45a2815b0b9e30145c88141008901ce4cf899b0632267406b83c90e3e09342928169055e2d344d28aff036a0e2c4ab855b074501164ba8469021500ae5988b450b16167a00dc44503120b0a00cc99b003600640a8401d934e268424684ef127e220c25c867b0e3e1e3c31b8819113a0b9427c86130eee05c407f87b30f8a210c1fd4019803a006c0d1831d04c602844d3899f1336006406c817700e61c7c3a1813f008a08bc002802a808b171c3a1895704c6273c18e89a3079223bc25c867b0e3e) (ReplayFast.packedGroup 6 0x19442fc401f80aa070a00cc007134e12b44cc83d1133e26941218018803b215c06a401b87a2262200cc989133617d406a4007803600bc0038019003a007c4cd899f14e600b404080c9134600843ca89a10f9e2c8c56582c8805b1c7c47785bd005a031c48f81ec805f00644cd899f000e007c00e89a5005a02044fe8a730682268c05c83c90f2a26841d987cf15962c8a016c08114e6100c20080650f2a268c4d083c9064e27c4399872f040a0ddc561401d803e006c4cd899f0e3e011400c8a73134e00bc4d184b911de02042de801d01ea01044d389a301020f2447783250b7a25543c78043007e0124385802d034a23641034049823a09a44f883870e5e180418e82ec808726241dc837b0059010619581050a522b3a017c99f1336007c04089a30792006c4d389a5065a012200fc0450036120400f402d93460f244aa835101ca037c346870b074a069417280410315007e00d899f008a1734677899b0032336c59881d7134a376400f8341188e3014044830507f21b4401680431792070c607867f17ba00bc0318019003e001c3ca89a30592292422b406393322ed42fe812b1ace16e4078402f934213bc441871f14e60ff4017872703ee021404780e503be27941b440438032001c00f899f003600b43ca899b134626941a0871f07c602dc366882f057a14a408f402d8032001c00f89a513fa099c0168443134500b601684ad133100b600f8267134a001c00c83fd03aa05ec4d182c904ca1d7a00fc01f1332269c256401f8036267c4d389a51336268c19683c90091001e00d899b133e16ec00f801b1336010c022899f133a2684441871f003229cc031878f12be0f343a188ef06fe001c022801b00c6266c00c899f133a1d0c2e388ef138a007c02189a3134213bc441806b005a214c0fd40079332001c03987b1162501ce284883c80d71e3c19a84ef133a1c7c53983c9022223bc25d812d0696219444587fb0fea1fe413d810e80c7359c022899f0036007c6ec899b133a176c59881d718360aac38f801914e6336c1e6874300c6267c4ce8743134a006c4cd80431346268440d8045003e00645398001127e2d5c3b1833e80c7018c4d189a51ace37642e68cef14e6336c0eb81cf188e070c1fc80bb0da203c401e8a7f000e2c4a031c9990296001c4e9802701761afc4ba80f114fe2c4a021c99f133a011400d801f0e860f344cd85db1662075c60d82ab0e3e00645398cdb008626640a585e513a6009c05d81b70d7e25d403187b11625018e4cc85e5133a29cc4d1833504ce105c4b1837f1ace16ec167871f0e8606dc25084b919b6018c53f8a09169a14a40358dd901e2168426786c50d962244445853905ee05cc3ec4063859e172c031893717ad01ae000891f0aa1010e4cf899d0036007c3a183cd13361c7c00c8a7300861ec43d6806b05461d8c0db8b1280d7010c3d8899f003e266c00c8a73134a0d044d183c90ec22aea021c99f133a011400d8743133600645398043138a1e3c087885507f5010e4cf899d008a006c00f8743133616ec13385db1662075c60d82ab0e3e00645398cdb134a0d044d184170792258c1bf81cf0386274c01380bb0d7e25d403583e511ea23a451c8a83135615546ec836114fe2d346b3852901e20004148891f0eee0c845ac86c50d96208c34a88871116010a035c0451336267c00d85bb02b1010e2cc8246803f267c292801e80832ec4269836a803f01144cd899d134e267c00d89a30b760064539895906fe0b3c3a1871f104e2cec5a689990be217d4541898310ca2f5c31788550b21006e4cf8019003626642f284568037266c4cf80190036007c02089a314e609cc03589fd008610043ca83c90ec2115a035c9a101ae1f3c20f83228083011400c801b133e007c4cd899d14e61d0c3e589a30082268413983350b1a1f3a020c447008629cc48a8001082201f41c8401f9346007c00c801b133e1e5419a83c90ec2115a00fc09b018a006c050801f1b72266c4cf80051ace36a44d0804511de26743a185c7110613bc01684dd1662070c00c81d713a6009c5ee8d29025217346778cdb053a1afc3688ae706ea09cc69f871f14e637640358041007a29fc2378007162601ca016c99b133e1c7c1d7401f808a0064539899b133e1c7c00d8005133a09cc04d89a3003e107c2ee8b31038630146078da90b9a33bc66d81d713a60a7401386bf0da22f7457383751a7e02846948129057226842ed8c1b018a23bc5e48c471782359c6ec8ce3019e286c3838d331456351c01689b70146137409584b30d762eda051c9b70d2222fc14a8b330b4902866d489a3014236e469f80450b9a33bc66d8b3103ae266c4cf80050386274c14e80270d7e1b4400c801b17ba2b9c1ba84710daa03144ce85c70e8609cc04d88ef0e3e29cc23983350792111c0658dd9188e359c50d8c05181e2f0467180cf027a1c1c2378a2b0e32028c34587b10be213bc16840a1803609cc04d84390886268a04dc01b008a03144cf899b000a009429280190e3e29cc04d8b1d0f2a242458580d9003600644cd899f018a035c05089a281b3268c1e480d88137006c04d40c59336267c00c801b018a269453983410f2a268c1e487611575031600d80191336267c06280d71662075c00281c313a6009c5ee8c47008a17346778cdb1662075c4cd899f000a)))) (q (q (ReplayFast.packedGroup 6 0xc0c35b8b45019e19fc5c889a50bea03bc677876502062f84238802f1a7e02746b385db0e8602146dd83e51446215c66d88c3091e025c515823d018e041c031829515ee290c60d86b30d6a1abc04a857e814b0ad466d88c3091e025c515823d018e041c031829515ee290c60d86b30d6a1abc2ba857f0fc6025628b82d2805b267c2f88957003217cc4cb8ba713061d8c04289a514be25043a7812113460f242aa83e507c22abc3f8838f0a66180c50c837c8047268c4cf80930be217cc4d08997133624fc4cc8957134a297c1e4832d0aaa089c277871f04161dcc34c802d0045024e52f8abb1335021648a812b13350126002899a801300244cf400793360016002800709020062003c99f000e05f44d183350209001e4cf8525000a02940be8183000e03644d08863010a025400c80930092267411d871f09d2268c19a81710a862c8c054831f09121f4c38840a989d206744d08085012600142c180a9096a0a1206cc005000e149454e8239112e0362052c185134213bc0c1817d000e08ec4cf871f134603fc0c481710a4a029207fc1850306001c0be899f0476268c16480ff133a0cd42a182090e3e26842778171164606343e786ef03c204042a2418d830a060c003817d133e08ec4d182c901fe267419a8281000902964ee88890149062600285251765061652e80068307060c4d0899f0a4a26642778731156d060e52e800682fb001c52e8019000a269c4aa80071342206449f899f0e3e19ec232833b150e20020bac4bb133a2d8429888930e9205d40be85a282ff0b244cc4153866a054c53b4179868a15520bbc9990f761074439802082eb00044d1417395960b22076cc1d19de1fcc05888c301d9031623488c3103a2de45158d47018905c619a8acb029503164db80c482df2d943fe41698692144209dc0970275031611e8a21046202ec0b440b79442031445880b71b9a093c1154169818a0914115413b918604ea0b1c46b1341058626e875b167d056e27b899c82b3032c089410f8e922c3a036c9a10cda23bc2e3895f0f1e271446e810f06fe142436286cb07f62ee4532888b1122213446589450b1e0a6a02ec06d00b9055646289b281eb12ec0cc8685141500ae2e6812919b633bc5738bc900160fe436880a314222eec3f980f5159a28ac461823d018e00ac5bc8d531aaa22fc6a3887b1666290c09f4151918600ae2e6885d02522074015413f827e2ab44db414d832e1edc1a1414b848628b20a2c4bb11de159c5ce8b668283239446986a6827f26dc4e88d531aaa0b7438188750fbd028669f881d056222fc16e8d4702c2028209ec53b0d4d04ee69f8d2906360ac209bcd531aaa137443a810115a1049e5dd8102824712ec4d287fb093e193c42c84d114ae23f41dc8559071a29244804113859e0fbc3ed84b314f9041e69f847116e503b62e68b7880732b7c01c82ca81cf17346958b7b024502a64d080050532184a00fc4711a7e123c04b8a2b047a2de400f409d99de2f84073409b9042207c147402b94562de401540898136351c40e8a1b136e08dc00ec0ed003900160028999020e269c256401f9a8e26dc063401d818e044c6dc841b1345001600f801d1342001c1e8899b020e269c00c899f000a092c121826305fe1d4425c85f513120bd42ae850105a900ae6a389b7047a031a00fcc1d003a26842388d2b000e0f4459881d7180a02244cd8107134e34fc00c8d670c6a29740f3824304c60bfc5a2852705ea162c44b801f0cfe1fcc4d1899f188e001438f867b086a00bc5c880a910022b3c143885d042a281c2fa8969131200ac395809d1b72351c1aa8237026d044e1188126803b266c4cf8005000e041c4d3824307a219ec38f88010032251c2f989970bea0ed4032852509de007413182ff05ea044c09d8512803b266c08389a7127e13bc441801c82771e0c5574137873626dc3768a21024d031e51086f7017208ac12f80c71b5222c2095c99f0cf6294a093c0b9018a06ba016c6ad0059047e57c80c4822307cc14b410b93ee0a5a084c0cf13ed041e4cf899b04e6041c19a89a2820f1c7c003879f10ae2002082c71f04e6001c292879f10ae1d2438a4103890e2bea07ac81d0562354c6aa88bf1a8e21ec59983a116f1039e2e6808e81b3160c180402b9a562edc4cc802b03360362015c58b168a2edc4cc8bc9183a2cc41c98c05005502860bf8b7880e701cc55680a081cb197443b876481b333bc15b401d82862d2a00dc99d0ce205ba00cc99b133e039406c899d00322694003871f0036267c4d2801906820074003401b872e29cc0bc817b0482006a072c0e7133603944cc8a47134103964cd8007134a006412183d10682267c3b080d481b3039400c89a50682267c34380d9133503c645880c681cf269400c834108a6266c53980d8815f02bc2bf40e5934a00641a08453133629cc06cc007133e215c55d40d7802200541014065933619ec03240cf942219ac10940c79ba619a2062cdd10cd102ee6ec82588173376414940b79bb2169a051c3750571028636982b88137117c15c408f86ea1b52039c6d30db101ae5c185ce80c72e2c69a40558be6055200dc01b133d01263368370808b09cc093404381ce2682020c323134d00fe0ed81a0805f0c340d0402d8eee29b200dc525000e1d2439288010bea006c4cc40218c9a) (q (ReplayFast.packedGroup 6 0x2ee376811f0001011600b8045000d02e63cf899e8003000405d80b8829721ec43a81970cbe21c443c84d6803326bc00c409184aa0242095c12b134d035e13e80d68293055c4d340d581aa269a0a3c705134d04c614889a6824f089c4d34121933e1c7438d4001800208aa088cc05133600245e48110822f30144cd8009179207ca000c25f0002091200fc01f134d041e40689a6818b0004062409b8136269a05dc0010175019603289a6820b051c4d341038492269a020c0010081040610d89a681ff0ab44d340ad800202b207ec001053d03ce0008b5e81df2cec4d340e9839a269a073ca95134d005e000801681cb00040fe40bf817e269a06cc0010841030600080c0819f000422a40c7939e269a05bc60b134d02ce24689a681470004229409f80022bf204ecabf134d025e4cb89a6806b000401a407787ce269a038c4ad134d019e4a589a680c324444d3405f9226269a02dc821134d016640f89a680a725a44d3404d92d6269a01dc89d134d00964a384da802b14cc4cf4001800200244cd4001933e00044d28049002a1b8c01240158002269400a803a800300544ce86871336294c024899b0dc600544ce89a300021d0c48f804d16760c243bb404d809a336c6238bc9180a04441fc8015183607cc4ce899b0bb62e5c5c8897513460124371800119de359c20d8da9176e01644d189990792248448f896912d601244cd86e3000209cc00a899d0d0e007c3a187cb08720cd425c805b002a267400f89a300921a1c4cd86e3000225ac4b489210972014a02dcba70ec6062c2e085ad0146032c34e82cf0d262d3436585c103ca045c25d85410baa155c52a88230b1e1ec40d68a5705f225e202cc9a11a5611c44da806f025200f45a28175030e230c5dd8d3f012e286c0738a2b046202dc6dd803b928e00ea029c99d0e8628dc5d3888f0ec6062c2a085c111d220b2026c9a3078e00544ce8743066a0124139824310ae2d6c37183c10a6a14cc44b89ab097615d45878bf30a02260a01dc99d08f60a3a008c74901f9003e007801104aa027a00ac03b134a00540308480802b268c19a8049133e00ec4d2801513361b8c02f806f1106009404e84e5127e17943b1899909ce0f240bc40159336005421f89a3066a012401d89a5133e149400486e300be1d2413984e5127e2cec4778947097626640a583c905920f2c163812d077209543ca8047081e0d9409c80590cb2051444b804d041a083c0b6822504c207c41f98add059a019c07483d302d61f4200ac049134600ec4d2899f0a4a292400a80490dc6292404e899a802b266c004867b0dc6017c3a480710a3a0094272893f167623ac48a88ef133209ac08a8053002a0db413c814901f9014e08e811500921b8c25d88ef04e6292421f89a30f3a1d7c3998153034a016c03b8983031627d425580530fa1027602489a3133e00ec4d2800900be01bc44188ef032609cc18e808713c6139449f83d302c62af428480fb032d00ee01d8007049a2e1a030c6e3000d00ee01d8525133d014e4cf880907a615dc44b821c8077027401d805f134500ee4cf899b0cf6031c3d0803b0f2a014c4da89a280a702744cd899f0cf6031c3d0803b04a6014c3ce834113321e54079808d0ebe18444d14053933e266c33d809d018e1e84029803b0f2a1394139806100b602cc4cf809d133624fc0e281a5097619ec5b185790a7e13e43b9875c80c3266c4cf867b018e1e8401d879504a626641a0870b0ebe03cc30889a280a7267c4cd867b013a031c3d08999087601bc0438bad162601444d0888904aa1e54029801301e61f344d14053897624fc272879504aa09cc043831d065e267c33d83950302069403089f50ee61d8c029829102ae25ac37388cf0326087c43c887102a9031e3a4899e80e3247c493851c801b001c0068013011a0a9201dc0c701ee10ec4cf834109ca26644f8847d07ca0f7c023809d041612ec3a489a305920f245248641036605cc4cd8535127e225c189834b043e22ec45481bf135e07440b2835d14ee0bc409883110076120c1ce884905c201c2063c341133e031c1f289f113320fc44d180011336267c3a487051396247c27a8a70818f267c4d180bd0012266a05ecb7d149217940bf40a5814a2692054c3e513e1028e343801f0b21024608e809112e5023e2e68cef19b634fc573808f014611c40dc4023804602a4439865c8153008c07240a58bca065c47184b302de079204ec005133502564498beb0faa0d2a004c0090009024e1318930810b02f45e485fd024d018e13a8b84805b33bc66d86d102a1008e436886f0ec9007e00f899f0e861794406401f933604ac0168d2b188e30144ab8019133600245e481f3133e024c4ac802304c60c0c35b8b45019e19fc5c884710bea359c2e680851a7e36ec4d28953129a25a40778cef005e217400f899b00122f245db8b451776033c2ed8c05188e267c56681030fe6197460d888f0d6a0f0a00fcbe1003e230c66d86df10ad00b66238c0512ae00644cd8009179207cc4cf809312b2008c13183030d6e2d14067867f17222edc5dd84bb08e217cc2f885f51332359c2e685db0e86021469f8dbb134a297c49f8997174e1d8c4c1802d0e021b9448880ef0bbe07245ae8cef005e1d94081809d17c202946238c0512ae00644cd8009179207cc4cf895904c6) (ReplayFast.packedGroup 6 0x34fc002800316d600ec0438b13063a268444184bb0f62359c0118031002a23d44cf899d0cda171c4ae85a10b2208fc0618b0480631ec41398d67001e26844cf8009000a26743a1866d004629242f280311506268a018c053023623140928119133e2674336874304e6003c4d0804f0a121fb43ff81970fee13b4018800f134213b44cf899d0cda1d0c139834108722c5c34c80150a8e1c840668a628063269402582d70266111c1a685470062268a029c763034a030c5d784c3006a00542e3813302b618fc11f87d110ce198409c40019b72230c5bc8d47136e0e6c51086f71b5203c4000403b800a021c58980ad134500c619a8b168047267c4ce80090e86359c3b38015801e34a42e68cef188e336c4ce85db00122f2460d800b07f21b4442e81170ba22e44094881d14560e6c08f4003801e2684001805900b6267c3b1899f0a6e2aea001c00516d6000c00789a100ca267a001c00f1342000c3ba80308007008c002801500e2000c18e808700ce268c00789a1133e0c7400a8a41032e0f4c00f87ff0a6e273434d80790dfa087c276861310ee00ec2f484a700a62a9c54186eb15c21fc201dc1970ffe0f4c4e6869b088a1cd2018c00f024d008e00a8071001e26840018a41133a111401181a700ee065c1e9873513460f240464023807601c469f800f1342000c520899f0a6e008c018800f1342018402f8773024d017e4cf853708c500c6253807700bd008e0078d2900e234fc4d0800309ba17346238cdb00122f2401883f9183a359c01d8dbb133e290429b8467009a014c03b802280bf267c029804d001e34a44d084dd0b9a311c66d8009179200c41fc8c1d1b7629046b3802382ce065c27686130046017c0de8b91005a2b3460287f280ef003c4d08775024d000e6d480151ace00ec038800f1342267c18e8005010e019c4d1832d079217346778c4719b600245e488a700be042c1fc86d10ff612cc00180511a7e34a403b8009179227dc602867e80ef2e44094808f1436047c515881d1aa6355416e8aa913aa0b7c266814f041a082c1088427014e045403b8a830bca02dc1608a8f11b60ba2053c005010e0234179830b084502362f48275057501de071832d07920014043811501d62a0c1dc81390fda0f5c1ef815d043e283c15481be80cf1ec419785e900ce2622038c00f00df267c29b89a10a06049c3b9875c80cf0f244d1403b801e00544cf89a1148200ec00789a1016600244778a41133e12ec4a38a71069615cc38687630316260c3cb806f01f62bd424987c90f8a034a02fc00917922f8c0e38071176d00ee45b88af08c9005600789a11482267c29b8009000a2694059801500be11d401d8a490bca1bc43b187010dca06943f289cd13460f24082812d0e16270409c84bb0ae61964267403b933e269400789a100be00244778a4100ce267c4d2800f1342017c23a8053009a02cc00488ef007601dc4d289a3079200ec00a8005010e1ec40968983034a09c43af407789761d245388b7d029222b44c987f112f615942b9851e80cf119403388b516f9019e4d2806700df267c00789a108ea014c02680b3001223bc25d894714e20d2c0a4857307021c344c187f080bf003c4d0899f134a016c059805f0b862d5a02fc00f134200244cf89a500b602cc3b188ef16f9005600789a1133e269429b833b0c6e031c520801504ee1e4c23280bf009a014c033805f09ce0234309405f934a019c00789a101660024477899f0ec612ec3a48a29128e29c407f88b51306052403b4015801e26844cf89a5063a0014059800911de14d412a8015134617ec0d2876301f5005600789a1133e269429b833b0c6e0c740638a41002a087c16180bf0012267c00789a1134a016c0814015801e26844cf89a50a6e0cec31b831d000a021c1798311065e23bc52085090202267400a84470e6a01bc4cf89a50676002400a805f128e003c4d089a50166267c29b84628043267c029804d134a14dc00789a10c6e34fc4778db9025e029c6238009142219ac5588b91001e26840118cdb179200c41fc8d290b9a1e9c010818f0059029e4cf80090c7e1bc4321408d801e26844cf831d001223bc25d87490e1a15cc1a5821f116a0b1431f88710cae052a03bc38115e901be0b183d3032d00564d2899f001e268405988ef14821194313805b0b862d5a008c7830021004e4cf800917e60cca007c99f002a14dc0a8800513460f2455d8a49058e003c3d8812d067223ca007c9a302a20f244cf80150a6e0024002806f157629241638a8300e21d2425d8263001e0c0c29280af009a1c7c053800902a2268c4cf80150a6e00140378abb14922a0c3a484bb0606098c29280af009a1c7c009808d00ee1ce2053c18101be029c1c7807796c603d441c8a590af224d428b87f90fee01dc09e40af8256005613680050606267c00480f3133a1d0c336815301b2171c03784bb0c66251c31f8155112e066444a873905ea00541a487b100360a3c3c587f10a1208fc1678b410a2e19542c6894f17b215b200dc99f001226743a185c7097618fc319801b0a0202bc3e84155933e00245ea894709760d2c3c5833281b3269406c89a282a723bc4d280d9134503ce07989a282a3267c4cc85e50e3a05445a6899d134603cc4cf89990e3a054429b828682a314944cf411f9b52268c4d28dbb0836))) (q (q (ReplayFast.packedGroup 6 0x301401580b3128e009c5388c1d01de2edc5dd80a101da28ac6a3839b0062354c6aa88bf10f62ccc521801c8063311c66d8009168a28440078d291342009c5e4899f0e9202cc4a38a7101de2edc5dd80ed0b9a33bc08583f90da236a4044402b801e2684000802b00b2016c018402b9b763014623800917922d14508810b19b60fe469f899f001e34a44d085cd007601f4034807f174e000c4ce8c1d176e1fcc5dd802b016210140cf86ab005900ee00789a100761dcc093403b933e14dc3ae401d827e36a400e4035933e002407d8749001e268426e8161112a217a018c99f0a6e1d72013c99f0012251c0598026805f301433f402781362e9c14740238036003c4d08a2500dd006e00a8d6700122f240008b45021228440078d291342311c2e68cef003623bc4d28341014602a43ca8a7f180a090c013802f19b62e44461812915ce2de4039803914560e6c08f401b80360cd44d1401b8012267c0008749097600c428b8273001e26840028023006a14d412a8253018226745f9803b007a087c00d803d000209cc0028031001e268401180350a6a095412980c1133a00ec004899f0e9212ec28b804f001e26843b98273000a14d412180310046087c3c5811b134a10e416683d30a0a065a00dca710036269421c82cd058601ec0218b2a803700244cf84bb133a2fcc538801b051d00a6014899e807b09cc00280010062003c4d08023006a14d4004825504a603044ce899f0e9212ec28b87ed068e0b3a01dc009097601744cf40358012267c3a484bb0a2e003c44b883906961fd405a82cf0a5e2fac08d876314e203845be4031802a359c0048bc900022d140848a11001e34a44d08c470b9a33bc01889a50682028c602802f0cfe2e4401a803b006a00c44d28341002a00244cf8001000a0f4442b8243078214cc52a810e8077336c094803b001e00c44d28273133e268407e841f074d00ee573899d0f2a02a4505885f0fea059c09a88c316f201cc01c8a2b1ace0e6c08f40358062269413980fd083e0d04051899f001e268400288970a6a1e541d3899c806309cc01880b9066a268a018c99f0e3e267c0008009128e23bc3a484bb001e26840188273133e001444b888f112a14d401a803b015a268a01dc99d0c6600244cf874911de12ec2e3863f001e268434f8aab0d8e1b1434087ed0cbe1e2c4a2892d0ec500d61398009133e1d241258607133a1e54022843f038a0f542f74031828a24d434f40159332267c2928014804702e44cf841f0d2e2c8c2c680fd114900564d1899f0bca1d2407787a1024229cc04f899c8007267c3a48a711395000600789a1133e00044cc8003002a016402d80230b662d5a011c005001e2684001801504ee1adc4eb831d065e0c440008999115629044cf85370e3a1794040830f0f4a20f200ac00f134213bc00089990006005400789a1133e02dc5208537004600c42d984b901cd00c6309899f13321c742f2808113420c3c353817710fa0342011c99f0e92000c4cf8001133214dc29487a0802b267c026874b028d002e19a89a2800700044cc899f0e3a00ec4ce866d0a4a074a000c0050006021c00789a1133e00245898b6b0f6200046a98d5510f600ec4ce8743002a137435582cf0966219c00588ef0b8e070435d87ed03ba29242f8878b02720a3c06d85e6801700140018b6b010e2c4c3d880011aa6003c4d08d5510f6005416784dd10ce1aac2e68cef188e336c16e8875032200245e485d70076306c00583f90da2267c4ce866d0e860c741398d67134a10e406781170ba22e440478023134a10e41a08d53000a2eb4185831d04e6267c004807505660db45d780a5147a00d41ef815f0271008e1618a57004600f438e856f03a5008e0078d290252336c677813b14560e6c08f40158006003c4d080010076267c4ce866d0e8614f413987cb0976005404583ff133e00244ae88ed0cae1c8409b4015934a0d042c687ce8003000c002808716260954028899f0002008c00a85bb01920302011c001000a000c5b58cdb010e2c4c12a87b100a209cc00789a11106359c6948c47133e17340048cef134a0d0421c80fd019e02e407281170222107c4ce85bb0ba22e4401f8129030e36a450d811f14562b7c5bc88c3007a1c740ca81d30ade048a00ac7b1002a02b44d14015801e267c4ce874300d9000625d8001133e003c001803b133a19b40048743000a021c58982550f622dac4d08883002a111c21c87cb134a23bc0e082a70b8e168431f80cb02b208fc3e8893d0fda02ac3c587dd0ec6082c0d280470a1a155200ac001133e003c001803b133a19b40048743000a021c58987b1063a09cc4d08883002a23bc0e085c70be218fc0118009133a171c4cf866d0e862684389815b01960a3c2c6878b06760722011c023011602643e584370a2e19544a7895d00f62b441618721043e0802011c00911de267c007803b133a1d0c2e3863f038229241538005010e2c4c3d8831d16d609cc4d08883059e044c3e887ed127a198410f813900c600d45d740159a7e00140018b6b0076359c00a4001801e34a469f85cd19de311c002800316d6336c01d899d0bb600245e48c1b00160fe4368885d133e19b43a182731ace268401182e7109e1f2c5db8447038e301408b8be30fe617441b38acd02522074515800106822c5c3e74023801e) (ReplayFast.packedGroup 5 0x4244cf87490976003c69489a1188e17340028cef1ace00543d887af0f5a2b6400d800d13322ed404085fd0bca1c743d08383151e000c2d98bbb00d614cc2e084dd11d6015c5c8803f133a36ec3958187002209cc00586b107822c8c1a5814101f2268c66d8a150f0234fc0624011933e002400689990bca00043a480150f5e1eb400188eb1b76311c5a28a110cd6006c25d83830b8229ec5e48bb5177604242fe806b1722015c040800f13422a3c26e8d671a5217345208019005a34fc5128094801b268c1e4800f13420044520801b002a1eb44cf87af15b21ec400484bb000a007400a87ad0f5e0f2400084bb00361f84009800d002a0f2400789a1002229043d687af0f62267c004801f06760cb44d28947116a005a00fc99f15b21d8455d401d8696225c29a82770bd209d409689890bf60cec4d280e9006e220c4a3800d1306000c2de84e708321c34391809d028615845a8814c801b003c4d080111482003400d80150f5a1ebc3d88d670012267c000874909762d1431e8a490be21d8c3b58989012e250427380210c25005e04b84648023006c00a87ad0f5e1ec4004899f00021d2425d800504e614d444b834b0026087c4ce843f002e268c1e48335013e02f416480410ec205ec07b811d146a0d640df86e90021003600d80150f6212ec0078005003205a4139810d001a09e41a5821f01ae268a00cc005060e1eb43d787b10012267c3a484bb1342268c00e827700b6025c177876301fe2fcc00c899c803b1ebc3d687bd0f72268c4d08009133e1d2425d8005013a139c3b180ff130626940d38a511631006e00488ef002a1eb44cf87af15b2359c5e48001168a284408581090e92003c69489a1188e17340028cef003623bc4d280150f6202a419689a2803726645da80810bfa179438e87a100062eec03585330b662e4401f83c1061e04a466d84dd030e301404288c316f200e4515839b023d005600a801d003623bc05489a5065a268a00dc99f003614dc55d8027003a008c69f800f1342006c520899f0a6e00546b38009179200045a28a11021619ac6948c470b9a001452485e50be217cc5db80971776007c1e489a2803f1dac4c48465128226946dc801f0e0202cc0de8a7b004a2e4401f83170376217402b872b005a20741ee8a2b1b4e0e6c05d4027803a006c00a8027134a00ac52489890792268a015c99f0a6e1d240988034804f0004007801b134202cc4cf8009128e29c45208749097612e4277888300ca00a404b80dc803b008c69f899f003600546b38009179200045a28a11021604243a4800f1a52268462385cd19de090c66d83f90da200bc5c88129011e)) (q (ReplayFast.packedGroup 2 0x266c024800301262682001c003001a0124004800713321d2412685f10be6003c380800b012600cc49881e31106020c04884bd00521f3c27780dc80070014001400f800a0152006c00501a9002e00280968013001452040078a6e0016003899b0dc60002001c7490bca041a000c009179200045a28a110216) (ReplayFast.packedGroup 0 0x266c00089a3133e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000008000a000000004000800088000000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000008000a000000004000800088000000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000008000a000000004000800088000000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 87, 91, 107, 122, 157, 159, 175, 205, 207, 218, 228, 234] 0x4100400a00000008000a000000004000800088000000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j2.mp hpred)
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
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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

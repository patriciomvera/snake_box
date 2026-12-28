import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ca35462845)) (.fork (leaf 0xc21742d84d) (leaf 0x122894))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce19c31827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1822844f89d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1962ac45883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1ee3cc738e3)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3346584d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744a88d) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1021e43a859) (leaf 0x1348b8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ea3545a895)) (.fork (leaf 0x1762dc59893) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae34c63897)) (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x640a813024043084)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1de39c638a7)) (.fork (leaf 0x16626c49883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc157b2f4)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d236464889)) (.fork (leaf 0x1ba1742a81d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1762744d88b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1d42a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xa212422809) (leaf 0xa213c2684b)) (.fork (leaf 0x1622bc54831) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3646a855)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15e27c4780f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb8569236)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219431825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14227c4b88f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1b235c6a859)) (.fork (leaf 0x1021c434851) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc611421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1722a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc8589310)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1a232463889)) (.fork (leaf 0x1ba1742d81d) (leaf 0x123896))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x1ea1d439865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1b435863) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023fc7b8df)) (.fork (leaf 0x14227c48821) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb4561234)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3746684d)) (.fork (leaf 0xd619c31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ba3546689d)) (.fork (leaf 0x2022043e879) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1f636c5d89b)) (leaf 0x17a2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x1322240c809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744c895) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc4d82302)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1a2334658c5)) (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xee1cc33837) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c440871)) (.fork (leaf 0x16e2d459893) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe21b43582d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x6604c)) (.fork (leaf 0x1c629c51883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846f8a1)) (.fork (leaf 0x11e23445883) (leaf 0x11762744c))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1b235c6a8d3)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca12422843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x121812)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22644a889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439855) (leaf 0x105603262))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1622bc1882f)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2344580d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb255d2b8)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1a23344684d)) (.fork (leaf 0xd619431823) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x14227c4e89b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ee37c6b897)) (.fork (leaf 0xe21bc35867) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc357f23c)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x3943a8670cc1963084504a)) (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17627c4d893) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x133836))) (.fork (.fork (leaf 0xd214424809) (leaf 0x20238440861)) (.fork (leaf 0x1622bc48831) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1171a1) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba56d236)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234466851)) (.fork (leaf 0xda19422825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19224444809) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1da394668c5)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61d439853) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xca58d240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 15 1 5 (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0xfa1742a84d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f63d479873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f636c698cb)) (.fork (leaf 0xf21d432835) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x20230440841)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e636c69893)) (.fork (leaf 0xde1ac3182b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f460881)) (.fork (leaf 0x1822844e891) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d2394628a5)) (.fork (leaf 0x11718d) (leaf 0x139842))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb6565234)) (leaf 0x1f62f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xe61ac31823) (leaf 0x12781e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ba3344e85d)) (.fork (leaf 0x12622c41803) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ee39c5b8a7)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xba1340e80d)) (.fork (leaf 0x1622a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d239c72869)) (.fork (leaf 0x1aa2744a815) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc6d8623e)) (leaf 0x17e2bc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021842e851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1be3646b897)) (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x79072)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee39c718a7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215429845) (leaf 0xbf57723a)) (leaf 0x1f62ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1ce394718c3)) (.fork (leaf 0x13623c45883) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1b23544c859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc5388f) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x10d197) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xce595242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x10f1c5)) (.fork (leaf 0xba16c2a84d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422644a889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63746d8cb)) (.fork (leaf 0xf21d439855) (leaf 0x131832))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1de2bc5588f) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0x129822))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c4e821) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x19a2444688b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb155b2b4)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0xe61ac32863) (leaf 0x12689c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1ba2844e88d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x110619268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1be35c4f897)) (.fork (leaf 0x1e62dc598a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xfa1b42682d) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x13a2644a893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x11e88c)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b6334658c3)) (.fork (leaf 0x1ba1742681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f636c6585b)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd212422809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822c457831) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3544a855)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x7)) (.fork (leaf 0x340380600a113c2704c020) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb956b236)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1a233464851)) (.fork (leaf 0x1ca19431825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b85f)) (.fork (leaf 0x13224444809) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23646b899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13a2540e815)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f23a473869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 46 [38, 14, 110] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 80 [79, 78, 76, 96, 112, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d232463889)) (.fork (leaf 0xc21742a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be36c6585b)) (.fork (leaf 0x1ea1d439835) (leaf 0x1328b4))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1722dc1c837)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e635c69853)) (.fork (leaf 0xda1ac3184b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x2023fc70881)) (.fork (leaf 0x1c22844e899) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x10e18d) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb5563234)) (leaf 0x1101b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe619c31823) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0x2022043c861) (leaf 0x1358ba))) (.fork (.fork (leaf 0xda14426845) (leaf 0x17e2dc578a7)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x19222424809)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1d239c728c9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 4 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23346588d)) (.fork (leaf 0x10aa13) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b627c4d81b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1ee1dc39837) (leaf 0x10d613424))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x6a054)) (.fork (leaf 0x1c62cc51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15623445883) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b235464859)) (.fork (leaf 0x1e61cc31833) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xca13422843) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17e2c4578ab) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1111e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xcd593242)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 87 [88, 85, 95] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b22844c889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xea1cc32855) (leaf 0x105e04406))) (.fork (.fork (leaf 0x107145) (leaf 0x7a0ec1a833)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432849) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x2023f4768dd)) (.fork (leaf 0x1822844f891) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2744680d) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb355f2bc)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe61ac33863) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1f23d4728d5)) (.fork (leaf 0x17a2744a81d) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2cc52835) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x18620c21803)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2744a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc3d802fe)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x10f1cb)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17627c4d88b) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1dc39867) (leaf 0x10c611266))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xde1ac33863)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xe21b435865) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x5602c)) (.fork (leaf 0x15629451883) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbc5712e0)) (leaf 0x1f62ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x19226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f23646b859)) (.fork (leaf 0xee1cc31833) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762bc558a3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x1f23a472869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xcb58f240)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 7 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1d432855) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xb212423809) (leaf 0xda19426845)) (.fork (leaf 0x1822c4578a9) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1b235462895)) (.fork (leaf 0xd618c2582b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023c470881)) (.fork (leaf 0x14227448821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ea39452865)) (.fork (leaf 0x15e27c4888f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11b806)) (leaf 0x1f62f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xda1a432863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1722dc5a8b3)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021c437831) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9611421803) (leaf 0xda1341680d)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738a9)) (.fork (leaf 0x10e195) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc758730c)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a32c6284d)) (.fork (leaf 0x1021842c821) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x108177) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62d459893) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b43582d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce38c63867)) (.fork (leaf 0x16625449883) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc05792f0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ae35469853)) (.fork (leaf 0x1ce1dc33863) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1941a825)) (.fork (leaf 0x1de2c45788f) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d83f0780ed1d43905606c)) (.fork (leaf 0x13225c4a889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xcf597242)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xc21742d81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22644b889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f89d) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639471863)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a32c4684d)) (.fork (leaf 0xd619c32863) (leaf 0x12681c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1422744a81d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ee35c69897)) (.fork (leaf 0xda1942682d) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x11e80c)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1742681d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f63cc71873)) (.fork (leaf 0x1b62744d88b) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f636c6589b)) (.fork (leaf 0xea1942a835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xb212422809) (leaf 0xda1ac2684b)) (.fork (leaf 0x1822c457891) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b23544a855)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x85)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xb8d6a236)) (leaf 0x1f62f45d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e2344668c9)) (.fork (leaf 0xea19431845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1021c428831) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xba1540e815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b232463889)) (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x13e2744d893) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc2a835) (leaf 0x107607262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635c69893)) (.fork (leaf 0xde1b43582b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb4d62234)) (leaf 0x3703e0600b91682a04c038))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3344684d)) (.fork (leaf 0xe619c31843) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546685d)) (.fork (leaf 0x2022043c871) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ea3945a8a5)) (leaf 0x1ea2f45c8b5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfe1bc3584f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x15222414809)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11f80e)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 3 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da344668cb)) (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10d613266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e440879)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xfa1b435865) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x6704e)) (.fork (leaf 0x1662ac51883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c718c7)) (.fork (leaf 0x16228448889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x1f62ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1181d1)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x13623445883) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1622bc558a7) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x121892)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 39 1 5 (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x2023c4768e9)) (.fork (leaf 0x1722844c889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1d439835) (leaf 0x105e04262))) (.fork (.fork (leaf 0x103145) (leaf 0x720dc1a833)) (.fork (leaf 0x15e29c4782f) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21a432849) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f47d8bd)) (.fork (leaf 0x14227c4c821) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0x138840))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb2d5e2ba)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1c61ac32863) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13a2544681d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021fc3783f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe21bc3584f) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2744a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc357f2fc)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x10d1cb)) (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b627c4d893) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xf21dc39837) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd216424809) (leaf 0xda1ac32863)) (.fork (leaf 0x1e22c457831) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x4f01e)) (.fork (leaf 0x14e29451883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbbd702de)) (leaf 0x1f62fc5d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e234466891)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c4f85f)) (.fork (leaf 0x15226444809) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f23646b899)) (.fork (leaf 0xee1cc31853) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1e23a472869)) (.fork (leaf 0x16e27c4b893) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcad8e240)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0xba1542681d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xf21d42a835) (leaf 0x10960b414))) (.fork (.fork (leaf 0xa212423809) (leaf 0xba15426845)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xde1ac2582b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023e470881)) (.fork (leaf 0x1c22844e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea39462865)) (.fork (leaf 0x15e2444788b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb6d66234)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1c61cc35863) (leaf 0x12789e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x14622c41803) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x17e2ec578ab)) (leaf 0x1722d44a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021c437851) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x13a2340e80d)) (.fork (leaf 0x1722a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc758723e)) (leaf 0x118a2f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021842c851) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744d895) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x106a0b) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b235c63897)) (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2102202402803004)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1bc33863) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1ce394718a3)) (.fork (leaf 0x15623c45883) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f63cc6d8d3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7a0d416825)) (.fork (leaf 0x1de2fc588af) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1da3946686d)) (.fork (leaf 0x110197) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xced96242)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d855) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023c4778d1)) (.fork (leaf 0x1722644a889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439835) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0xde1ac1782b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e635469893)) (.fork (leaf 0xd219c32829) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb1d5c2b6)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3446684d)) (.fork (leaf 0xd619431843) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2844e81d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x110619430))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1be35c63897)) (.fork (leaf 0x1da1b42682d) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x13c848))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc2d7e23c)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b63346588b)) (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b62744d81b) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ea1d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e22c457891) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x87)) (.fork (leaf 0x1101a1) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x13a844))) (.fork (.fork (leaf 0x107151) (leaf 0xb9d6c236)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x15224444809) (leaf 0x115623444))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61d439863) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1a232462889)) (.fork (leaf 0xc21742681d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f63d4798b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f637c6d85b)) (.fork (leaf 0xf21d432855) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac3184b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2023fc60881)) (.fork (leaf 0x1422744c821) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ea3a472865)) (.fork (leaf 0x11518d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xe214427811) (leaf 0xb5d64234)) (leaf 0x17e2f45d8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xe61ac31843) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fa3746689d)) (.fork (leaf 0x20220438861) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1de39c578a7)) (leaf 0x1722d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1de1bc3584f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15229c52889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc658523e)) (leaf 0x1fe2fc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346584d)) (.fork (leaf 0x1021842e859) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb613425843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xda1ac3282d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x72064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x1f62ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x2023e4748d9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x19623445883) (leaf 0x118629450))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1be36c6b8d3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc29833) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1422741081d)) (.fork (leaf 0x1622bc5588f) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xcdd94242)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfa1742d81d) (leaf 0x123816))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1be36c6985b)) (.fork (leaf 0xea1cc32835) (leaf 0x106605262))) (.fork (.fork (leaf 0x109145) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc4782f) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a432829) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1c22844f891) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea394718a5)) (.fork (leaf 0x3183305609c11a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11a804)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1da3746688d)) (.fork (leaf 0xd619c31843) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23746689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1be36c4f89b)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10613f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(low h 70 [69, 66, 78, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1181cb)) (.fork (leaf 0xbe16c2781f) (leaf 0x12589a))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b627c4d88b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfe1dc39837) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21b43584d) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x5b036)) (.fork (leaf 0x16629451883) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3a4738c7)) (.fork (leaf 0x14224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a233448851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128820))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1ba36c668cb)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61dc39863) (leaf 0x130830))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762bc5588b) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x10a131) (leaf 0x1d239464869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xcbd9031e)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 4 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d234464889)) (.fork (leaf 0xfa1742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1f63dc79873)) (.fork (leaf 0x1b62744d893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1d432835) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xd212423809) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3646a895)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x20238460881)) (.fork (leaf 0x1822844e821) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ca31452865)) (.fork (leaf 0x15e27c4788b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb7d68236)) (leaf 0x17a2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xd219431845) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14227c4d897) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x114621440))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16a2944a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1021c436851) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13e2644b893) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc7d8830e)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3346588d)) (.fork (leaf 0x10218428821) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744d81d) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021e43b839) (leaf 0x134838))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be35c698c7)) (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2402803004003004)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ce38c53867)) (.fork (leaf 0x1a625449883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce19c31847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6394718c3)) (.fork (leaf 0x15626c45883) (leaf 0x1378be))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc728e3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc4782f) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1121ed)) (.fork (leaf 0x1422644b889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x122814)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(bitC h 53 1 2 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2aa4040829d01e10d664c28987043506d60da821b1312261c4bd8ab9156e143427d43578cae2aa21aac44d06a714c427c435192b6258456243418a6a29c4557433d91b60cf219fc3b3076a08620e7c1cf115a0cf646f821e8677196c55443398d9e261c35b41298e362d5c38a4127824e04a410e43378ff227544d2433590ee21ec10d43338896260c55b41cf956a22a40e788ac86630eb41d48218865f0ec41d78218865b21d4498432b9e7a3d32171c2e31b490ca61718da2864f0b8c6d0432585c6367a13dc27b19750c8e13d8cb8864309ec65b431f84f632d218ec27b19650a9e1538cac86370a9c6554319854e32a218ac2a7194d0c4e1538ca485930b24648430f8592323a186c2c919190c2e1648c8a86130b24644430780163202181c2dd18510c0616e8c2685ff0b7461242fb85ba308a17cc2b9180d0b4e1698bf685eb0b4c5fa42d585aa2fa216fc2d517cd0a065ec82df05022f2a179c2df178d0bc626b86c90e310bbe346868f15890bae55b87f713aa269a174c7f713aa208a02ec05d04310b9e12585cf1106170a172cdb9101a36ea171cd990002366a16bc07700dd0b465ff8c01010b17640428ab4859332141268c86854f328436a8ca284fb32f465f819d833a2ab213dccaf04a632c213acc7118de310c57b8c4481fb316407e400b801631ac62c827700160b6416e8c6b04ea30646148c3b00160b7415c8c6b04ea31b46288c531886311461b8c2705c6305a13bcc2d15ea30ba13acc59181e2bac608400b85ca09ec16e8c2b05b2307416b8c0d05a62ff4168827704fa0a9c164827500163d2c7a48b8c8017002c5cd427584ea2ea2164c2c917650a9e1538bc084fb09f45e8427784ee2f82168c2d117dd09ee16e82d905720b4c16a8c3f188230bc6148c19183630446048bf717d20b9c140827b17922f2c5e28bb901f62eda173cbd917aa1992172c2dd05b20ae462a8c57188631141708c3b1852306c171cc0717fe2b9460042e1988a310c6168af1185d0b7e16f8bb504922eda16fc27b17710b7660f825118410b6615c82d718150ae616c82dd05720a0413d8bdb17ba2f545e48bcb178a2ee407c8bb685bb0b545f542d985a62fe216bc2d705aa0b445f642d785a62fea16acbe300062f92169cbf104962fca168c27705722f7a13bc27d04ee2f3a13ec2a704fa2efa153c2c9054e2ec2164c2c905a23d247a38b8a85a3002c5cc42c984ea2e9a15cc27705022f3213bc27d04ee2ef213ec2a704fa2eba153c2a705723d1c7a28b888573002c5cb42a784ea2e92140c27704f62eea13bc27d04ee2eb213ec27d05023d147a18b868503002c5ca427d84ea2e8a13dc277175609ec13e8f411e7e2e0a13ec00b172109ee13a8b9e84ef09dc13d8f431e822e1213dc00b172509de5d08275954a2e72005caa1171d00260048b37001509ae0048b35001509a60048b330015099e0048b310015098e0048b290015001e0048b19001500160028ad5000d094e0028ad3000d09460028ad1000d000e0028acf000d00060008acd000509360008acb0005092e0008ac9000509260008ac70005087e5538aa3158108765528aa1157d086e5518aa7157908665508aa51575085e53a800a840b283c00541ef9416002a0f6ca07001507ae4b9800a83d325c400541e59042001a0f0c81f000d077e40e800683a7206c00341cf9032001a0e6c817000d072e40a80068393204c00341bd9022001a0dcc80f000d06d63f3800283671f9400141b18fc6000a0c5c7df001506263748006830f1b9c00341858dca001a0c1c6e3000d0606370800682ff1b7c003417d8dba001a0bbc6db000d05be36c800682d71b5c00341638d6a000a0aec6b300050566357800282af1ab400141558d56000a0a8c60f000d053e3068006829b182c003414b8c12001a0a4c607000d051e30280068273180c00341378c02001a09ac5ff000d04ce2fe80068263170400141238b7e000a090c5bd0005047e2dd8002823b16dc003411b8b6a001a08cc5b3000d044e2d88006822316bc003410f8b5a001a086c5ab000d042e2d480068213169c00341078afe000a082c57d0005040e2bd8002820315e400140ff8aea000a07dc573000503e62b8800281c3001c2b7800481bf001c2b6800481bb001c2b5800481b3001c2b4800481af001c2b3800481ab001c2b2800481a7000c2b18000819f000c2b08000814b000c2af80008147000c2ae80008143000c2ad8000813f000c2ac8000813b00242ab800a813700242aa800a813300242a9800a812f00242a8800a812b152400440938a7e0022048c43d0011023e1958004811b0c94002408986460012043c2eb000101ce173800080e30b84000406d85be0002035c2dd000101a616a800880cf062c002406583120012031c187000901860c1800480bf0604002405d82a2000202dc14d00010166052800480af02840024055813e0012029c09d0009011604d80048083025c002403d8126001201dc06b000100e60348000806b019c000403380c60002015c059000900a602b8004804f01540024025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x28c455c400980122a4a2caca291571164e4d08ab68af328cc55c44fb945e2ae2186ca2b15710bfe27d8ab885ab092c2e1403f807e2ab2058c30d016231e463d8c7118de09d416a80b118f231bc638868485ab2aa40978c5918be312416a8277985a18d461740b18af20bfc62c827705fe31642c9857901620b546258c3105f6154c16882f505be15841798bc315b62f122c9c2ff18b215e45548c45189202c416a42779886312413b82d4816330b40588c2e8b2307c42c7c2bf052511f6728847d1ca506fe0df8aac8b070d0c1a48218818b031406082188b032aa43df85d706ad15fe4958b6f12610dfe1bf8ab68afb112410c454f8012153a2b0c56117ad0bfe17f8c6287730ee4788457b87723c3a2bcc2ff18c90b461688c028aa7154c609457790b22ac20b2c7fb1161019e0b280670451152e12583ad0a9515d669f87811a8115ce72888e11ca515c64a38489125a209c10d456f86960d14496456d8e52079c10f8005043915ae6bf82c31af915a66a68d4f1a7e35046998b151a55159e3b58aae89af135c5594565947e28ec562456391ba2364562435390f221f41a98ab887ef066c14d828e86d32abc2f8836887cb13540c984aa85870b0c55787d487370a84144430785420a24109c21504260862180c5f10cdd0be61fb8ab885c31b4c38842dd83360a22027c04f15650b660b484b485932ab40b482ab037d0ae6558811102362152153c3e511c22ad213dc2490b0505a60b48aac81fb220c43f821a81a338341cd8e0e8017158c2b2827b054e0b4c64f82c906020be400582b905b20b746408c6f190630b417080fd185e30b46388c6f17fe3004068863b155103f66038c1b01fa30bc6388c110cbd03f66148c17184e30f462880fd18cd0be617c8c37060e09d46264301860e09d41808c5118d2002c641456584fa33222b1cccd19b50c3e13e8cc685a70c3c2b182ff18d20b4c1808c528ac731fc17f8c6318b231f46388af918dd0bfe1698c4f189a0b8416ac28118650b4e14082f918710a0617f85630aca0b4c16a8561050115961688c048ac7154c60a456197aa16845e9455f9b16001c6c6455d9b8e00146e4455b9baa0d2c6eb45599d02259473f45159562145455b8ee313f63b8228acee109723b8a1dcc3b91e1a145478543b9956e0ee478685111e150ee61dc8ab88aaf3cb41358f2e86073cd40048f3686030be461e83030aa60b6460c42f98602155c16882f88aaf154c60b42d197fe0b4455480831801093e1278aae8aab2abc36987c90ee5154e60785f3182115466378c710d3a1a5c10f454d955e1b4c3e483788a9701e403745499562209c4a3858710ad15162888a150a01150e36a85f30ed2093a2a0c6130c2a086a29fc11d043d14f655b89a716d626a229cc8a7156905be388816f0e2914de55c8a2916ea28c212bc257155d144628885358a2a2ada27ec4fd157114ce318852d8f9a19ba0b5c16b02fe1c4a28aca450a2a2ae2292cab9156e260451681591349147e33984db0a3319fc10f4517948225dc51944f78cb22aa2278cae7045113be12d8161045513b628d825f044d07d60fa806e890f2adc25b844708dd12162428487043913ae05980b70431139622c84570431138e25884bd15851386432886f043d137e55a87fb127a220452084d886970d2c55944dd956a22b45b588ae89b719cc09a866e89b322a455a44cd93462ada264c25b04a9131e12e821c898b1a6434d8ac48987275c4e989d113aa087c34986951589130676289d91d8d12fe4998b51126912ee3918ac4896b08945708228895f129c59284a086670ccc250449d8e821cfc249c8250435122e4f189dd1589122644b882512590ee67858f0d0772292455a44818f121e0c562447f8e322cec38b447d91de23a410f402f805e2ab223dccf51a1511c669f82611a8111ae46a8b45119d119622684cf093d116e4588ab4824717b4091835e88a7281421c443f8242056410d437d888a0df21d0caaf0fa217ac3a383a0887b202c10d443b8b8a0dea212c861084910e624f8b2b09450f1e26783c685e31354178443794c20d644e344359dea099c77b443396220a22218c80b138510ae7628ec713ce27a410f44258d0625d2211c21f0fea22c220ec7f71355106e4b1835e883328b45b28a32882f38ac71e44139d16098c74644059e2e1012208cb2709fd10363ba8aae8817111427d43cb87960f9c4e443a7874e3c82202c3a71e3d10064e989d115890fde2808b0f09f10f161e2867487cf2ac40e981e110a90f361458b0d050d0f2e55881b9037a21521e2cb3b0ced0c1618283c4878f110c24f43c58ffe2ada1d0c3a1155d0f0e30985c2877f144c0fb84fc877b1cd435b43bb8a2613f21cfca6b073d0ee678585251e190e9e78d82691e390e963a5874904350e8e1ac8a288743298c1cfc6d30ed50e763378b490ce10e2e3a3874504350e2630f8652870f1b3410d4385829a060410f4383829e087a1b8c371155d0df655c81f706f90dfe3fd8a411345073e0e78ab486fb143c27f437b91321d1c30f85c286f32abc3a18a630ed50dd61bf8ab286e71d0c55c43718e860da21b6caa9128e1894329436b919607244684369955e29943b54367948e28aa1b2c29d03fe0a321b1c6cf0e210a460f8829086c3202c465435f91a62db4468435d957228c45bd8a2c86b7) (ReplayFast.packedGroup 6 0x46c08985c28ebb2aa433e85d106ad1d3e55b86d90dc91b7e36f8aae816b02d405c82188e9b086c381827a8e471b2c2fc46dd841a1b720a1c14502862b0a288ca41157214440fb84fc869b081c101834c8e13161c13d47038dde1bb410d46fb8de2128237cc19704311bd626d867302361b62379c2bd052505ce0ad81730b691bae0ad818d0b691ba655a85cf14aa1b9e55a87fb0d4d1b9655b85a90b5a1fdc35e821e83a716b40e984cc8dc725e44bd821a8dc31fc42ed46df8bca1df42068b590be91b7605d86b28db70a7405d81f105251b664ea89d7043d02160428aa88afb111c2be46d780820872360c0310172064401646bf9572144c10384fc877f0efc55c46b78422083c10c41db82e216d20ecc1d903b6087235ac08107a11ace15e82a1031e0a4a358c62905a91086210895315690d361a6834f04311abe59c8aa9007e1aac49e80ed01022ad2356c97f1302086a355c949156106ce0d881b313851aa63fe8ab08d4f2ad449e84d88d4b219455840ef955203d457180ee8d4738cc72346a19c66390a34fce111c491a766f48dfc862b37a470142f585ea0c52338cd451ab119b66a28d5e8c2314ec69745e19a3234ba2b6cd191a690c7618e8d0a84fb09f4673456199a2339a2afc27d19c115766688ce08ab7155c2b08d5a8aaf154c2af8d468aa714ec2ae8d308a7714ec2ad8d1a8a770c742ab8d0c863b0c4c18e8cf6862709f41898ce285af092c009832f05ad09f6184827d19a510964a782630849145639081e30ad90ef6376897b049a1b3c35d83bc8787224c2e5824b0e7a17b41e1443b8496178421d443594e627d20bdc53b02f50a06140861085bf0a0462f82df0aa631da184c2810612145463043b9886a0ee2306c4350c1915662ac860c8cd73b0476946699d863b42332cec11da1198e7508eb28cbf3a84758465b9cde0c9232cce4f1cc1195e7268e608cab393c72f46539c9a397a328ce2b1c7d193e7168e3c8c9b382470e46479c16387a322c2e51be90b8e6b282e28c7f359c171463d9a7a354231dcd3d1aa518566898d248017002c681461380163402308cc5f06110a063088281186918466188c4a86073c9418143239e460c0a18dcf251e510c3e7918f28816302c467542f3816233a2005c0b1001633b2169c2f319a902c6308830f06460c6c05882d3193918461798cd88c1f0bcc66b43039e4e0c0a1d3cf19074d0ee678483b88c1b3c1c1dc457b9e0a15ea2b5cf030af510d676f84348ab33b7421a43299db20ca2193ced7064d0c9673e8324864339ec19044139cf2104c2ac8e848827104c74842e59b6a0b9218fcdb3063d0c666d88318862b36b418a42e39af20b8a185cd7506150bee6b982fa85eb35bc17a45619a86157e696855d9a2e156e684855799e60c7666f831384fa333a184cc7505bd09f62a9827d063a0c4c64b8c73061109f613e8cc08aa7317428acc31188d0b465e282d086572f0c168430386560c0c2ab8f3286070c0c79d432b865614542ab8f308a2b0c0c79c4435886a3bcc28a8ee8886b10d477e432986523bc428a8ee6865310d477d4327864e3bbc28a8ee4864f10d477c4325864a1564744432588263a52190c3210ab23a1a190c4131d250b96190832505ca3712192c55d1ba50c862ad8de0863f0c7c19082e51b850c862ae8dd0863f156c6ef431986320c7c1728dc0863f15746e743198ab6377218ac31506320b946df43198aba373218ac55b1bb50b8e17183150ad6362218ac55f1b2d0c2e194830b0ad6361a185c55f1b290bee19382fb0ad6361217dc55f1b250bd619282f50ad6360a17ac55f1b210bce17983210162326c18c42f384fa331216fc2df063e0c541858c9885bf09f466142d185f6154c16882f505be0bcc2b0444b889625f455b460b9dd6135c77644bb91ba236425d833c80bb128c25481ad00b907d6125808b03e9054e12681a302e2054a304c29b02ce08a228bc19b073501be125807500dd13c612580a9011601ba264c25b02c213c427744c58a2e2ae20b6caaf02da1322261c9d113a61314261460784960f0a1bdc24b06f50b3616182cc8c0b0a7414842e9800a0ba219cc24d06710d561aa8ab88c071c840f18c7118de1a2c342856d027a2aa2173c6370e6e0b9a300caa90caa2cfc19d45ff925a2d3c49a45fd85122c1414644ff89fe2ae2053c251014d17ee27f8ab889f313e455c45018a022ae22fcc773155d17de3b78aae8beb1dc455745dd8eda2aba1e8c3d11569176e00087e884cf099c50845d9934a2ada134c26914f1151e002882284d709ac2a340f181e22aa22e4c6531551170e32a8aa88b8322bc55a45bf91562ad20bcc6d5154a05e2176c00105d916f64568ab48b73000c2dc45bb90be2ac22dbc85d156111be2378ab68b6b09340a943cf879e2ad21e9c3d315690f561ea8ab487b30f6455a444184c611021ebc3d7156916ce12986ea8b63092c03740eb81d62aa207ac0f5155103b60768aa881df03bc55440f381e62aa2016c249005911de23b8ab688db11b455b447388e62ada23ac475156d071e0e38aac8383070455641c383862ab20e2c1c515590b6e12686b6800f001c16d425584aa2aba2d7c9a7156d16b64d48ab68b57215455845a993562ada2d3c857156116961358a8e8b47216c558438187022aca1bbc377156516665168ab88b2f))) (q (ReplayFast.packedGroup 6 0x353c2b48d291a650a1e1478aef050d25f64bb89758db2272a4b9c88b12e3258c2bf496f83e213b2262ca610989239644088e485bf0b7c2de821e815302a4055821892db1aa475647c18f8227e42d24965891224b441383a481d3020426f40e581d20394111495d8ba6087a4acc6390c6e086a4abc08101061a9a1ecc1690b2506960d28ab087a72ad41ec8ae307a5255617e821c92a71f2c2b3494f939a2d5c4e340858f7e175c2e44083810602124a6c74314c628d24a5c15f0445176e40585da92931354559494382b624fe1558222927318944a3892c8dc3209437049278d5624f41e84921904a176a48fc2c30bf1245e4bb8a611469077e2dd811303be087a489c62b0edd221653185948edb02ec42441e7895a1db20f1ccef19e2078c0f3821c8a3319f428c48598ce62d0c33b47ed84460184113412b825604b4561440b9572143420547d7833206fa1d1cab914c60e8a35fcab90fae116435f84e48faf2ae428985fb0a02080c19746bf865e1afa356c2750612221462c465b8a260f42307c6ad0dc116fe55a88590b7d182e30587d68aaf1fb432d43278c160c9a209c7ed08250cae195860e85eb1fac17a43198fd60c62168c32b05a2155c6af431f8fd60c7a322c7eb0c890b4e19582d284fb0b44195827c81630cac058461186560b44308455386560b442a9455f85a20cac2af455b86560b442ad47f585a20cac2ab8d58863b0cac168831c86270cac168831286130cac168830884eb0cac16882748a770cac168853b1a69185600586148ab3182c2ac43b98c160ee2306c60b0c190ca630583288cc71fd4331465f8fea197a190c7ed06410c963f68e710649242e3fa8e9c8d531fd474f4305955202bc20180f0834b1aa41828ab482eb05d42da402b837e00ac0e241a18342069410c4907835606b410c490588e23532480c0d90b3a147a47fc73f0e821f2436981b304361c0c08282e081e703cc56b80f091fb298c420ca4110810226044821c91f713540d4849e91f334fc1398d40879f2ad40408523079d23de55c874314ca16522fec29d0bf91a16638868518dd23d60d388f3857a0a3a44dcec511363b1a478c2bf015a0a32475c4a1165a128a076c2ab01d923a6040808309b1239649e892c91a701ec12e822a9057148c41548c59bf2386c45bce011163378c6f648af9c2e378c34e484d874e15ac20288b08c2717745ae856685e702ec14e85fc80170cac30982f319ba20a4457800a85e70bcc005482983ba332a3face9708963a62195cc9302d23252168cab105a220a4554858d06551fae3f58ab50fea2ac23f6ce751ce621343f68ab0909b213455448b19e560c0a457c2d301611e4e3c98ab4915b02b40cc88689157066c454c4cf0955229e5568031096e22960b381be80870664432402f808600bc016489b93e227bc10f48978c5617ac33c48918c5e167c13d488598e204bc63741cb8396272a43fcab715621fdc2dd81e10b2521de20483fc90e718ac317821a90e3077c0de88cc8f8f1f1c557486980962192433c1df037a2352432c0310059218e3558409126503ee07d80f90cdd218633a810b0cdd1b9655b8ab1043e1b943fb81e10b75217e554867f0b161e5442ecb3d0b85216e340868315891e563ca8aa890b32cfc22d48578cfa179433a48558bd6181a429c9fb09722ada428c577039a169a427c58d005a0664556484d92b22ac2344c5f10739072e0e589c28d0f1a243438ac490930a840cd828a908f066c421c4b709410196032821c908325dc2cc483d8be21dda41bc391043920be293806f00ea08c411347df857a1f7a416c5f1119520ae040880685bf34fc3c58d40850338d47228e5684eb0a0413a82de90530cac01f82d0904737b470048219d8a27c4763402981e200a407641dd99de0774678481f867a11ac1af88090bce087a40ec6c91396061c38c481b91be179c468478d8f1a087a40cc809043d043617086d30219205e677872919e1205668a8d1c90272abc3638719030a1032408caaf0d8e17e40c28718901f04dc10f480782ce088a2decd3f0f1a35020a8c151029216f2402c16708e905de2fa81770acd200e22d814b09b1200615b828a8fff07ec0fe82188ffb33bc3908cf08feb369c1828da88fdb39cc2108e748fd7369c3548da88eff29942f8836902ee17d2086c10d0e311de63bc877e8fd31af44eb859282832abc3bd8722827b31c4637813d028208723f3c2db04351dfe3bf8ac48fcb392472d47e3823a043c38d47e1868a1d923efc1a7050d1f7626784a88d8301343604317862e0bb23edcead0fb33af476642a7854e08723ebc55906520e9c2b5830f080a0c8a3bec77d043d1f5668e8d32870717c4468836b070619d23e9c5d511651f1e3be85e90be91ec65548ab10b1615dc3b0811b167a13da3d6c5cb05a91ea626681830b511e9e1438b01051916162c2827a8f4b2abc363877b0bf11e860c4817d0bf11e7633c8b450ce51e663fd81138b4e044c2dd4423956a073c19e85d508451e562c5867f09ed1e4e19e821f0fea17023c7c19b0f1312dc25747838cfa179c33a4775957207fc3b9c51305fd0f9625b83e48ee32ad43fd8a5509b11dbe2f682d48edb132c255476b834e127a3b4c59d0e2a04643394765834e135424f4535955e1b4c2f88a6b0acd149e29385348ec72ad42ea86e68ec3) (q (ReplayFast.packedGroup 6 0x2cfe39a873704352cf6275851686130c243424b3b888a1e3a59bcab5127a116a59acab70a4612dc0b38b070afa11d2599c12b028619ca41cc83910761722598c9c916da272a594c16902ce1332593c14909b92c8e0cf8197067d14d655787d10a692c8614d81ff05b91f5e55680310fad1c2631187088d530bec6a48d5c85230a6c14842fb8d520bea17ac6a905e90c2e354830a8c7f1aa431f42e38d520b8a58fca3710b52c7630c8b1b928e24da58cc0bb15511426284826a893b209c24e44a59542074c0c4821e807312dc2524035806a00e412746f385361bca58bca630da2072a58ac4b715592c464978b7b12652c3655c8a4710f21662585c3450fb7135421c464f9bda381c58486471c52193c71c86531c92155c72d866514261f6c3054b099c0e23121b3cab911020d9a583c16705361ffc03c8222960b2ae4542888b0b292c0630b87bf0f7520566a685690aea205248fc28b0866247a57fc52304452be62938a43044518862cf862095e30d0429889c495df1b2438e87188fbf23d457787de913b22745be8af090272abc4098b4710212bde2388d4895eb142c135489d913e22742c94af1913e22742664aed90a62ac2575c9c316fa2712574c96315c12b9e3e886d30eed2b964398972906f383470780d1106d2b8e52089168fbb1f74581846491fb23f43a4895895c321cc10d882712652b7e06c80df0f252b7656982d895b724f455841cf839e2ad256cc33d151617a41af4ad58bda19ba4aeca85074a245a0e7c95d039d29e62cf8a78951b2ad446d8a8c903320644e6494d950a25324bfca8512fd2b4e12f825915852b4639d873d0435138670684e11c1d1a6612e807b13e11a4e349869908551aa66b582af1ad102c635480b1159e3392058c0b119f92b3e6778cf116123372310c6210e112b362c98b7d09992b2e14d80c703361642345c68b0d22087a564c4d7093d057617e846c826304c40ae821a958f07cc228817495832c2c1104abf89ae133c4e54abd8be2262255dc5f110c12aae1fe840f08062b0a2bccab912ee15e2553c8270b092a9655c832f0ee51f7622687dc9547067c0554aa1956e17645b485ac86fb0df455c46298c5218b410d4a9f956601442178376953b173416a4a9b91962dc44664045843a096c03f803d808a015401e80a683bb33342b08aad19f233ec0ee8cdd0ab92a6605d82a1086710cc1454a9794d2002254ac29b0ffe0a22379c1f10de52a4e3e586170ce92a4614e84eb05112a3e0408222951b1fe42df4a8b867a087c40488d495130a7405d8288950f020c27b4a7794ee2aa253cc7d105c129de2e9867d09ed113e2278451122529d61148a7395ce08aa538c07f0439297e445896312552966290826a94af0a24579828e8c7b293c134463b8c7a18ec69f8d411a6e34ac58a8d28945b2adc52184cc941f24f44408936941b170c0a385c88fd70a74331c1ff052515e655c830d16c615e232fca8505110c96192866286330c9432f42fb85f60c62354c0b119fd198e354866288271aa4757431f8826395473442e5863e1fac1728df692cb0c7c6f9490b863e37c2209c41312150c8673683209227032c50742af855e2ab2480c0d7141923f65b289648c1f033c3074885957208044424869853a02ec0d386f28b9f21d42e789129083254451646b5956a148c35a458981ae2402055c0ab10d103b62c38aa90b1203b4556477f90822ae2358c8fd15710d6e3bf8aae831b1cdc2e786b082e706340b94337866e2ada16bcaa908120d6a0c8c00d05ad01260248190949722344894043816e010a524c7370bbe171c3584561865615821bdc5cd0bde0dea522c9410c3224c2309c613155d28fe530857892732a1449c4a3b94ca13ea51ac44f08a20862519cab909ca0bfa518cab9148e1cec1ae4a2f84d2216a516c5d7145516de2c585b694571fec52a88b29453066c5564a218ff62ac250bcab910f22984420462794c20d7205ec933097e0a2c31380bd15512856124821a942739ac19041b1866a086c0d888d4941b283455b429f90f617b41af404d809a00b214ac29f052a2b0a064c0c701912846366872f1415032605680c9065a2aa2507c0cd0431283636c86bd0bb1282e35d82da94132abc15e817104ad281e4ea8809138d28160e5821e8c0f173430349fb8232042c38d49f585861e9a4f8c1ff13df0a7411349eb885e0ff24f4c0cb0b61278614d8226865b250419649db817e030c10c45578aae197a0c8c0ab032221924e7c9a513462b0a4d8c313063a11ec0ee8cdc87d70fac2b98ab4807b00f40208226935f395c4d6c90b1cce104a4d5c9eb1d8d0166263856e80ab015402c8226808b011402b822693531d0439f821a87d739441f58e52934f007c00e813d15521a124d1ce0d1346383a4d2ce0f1c1a0e545594399872a0e6456149a387322aca4d0c88f1255267e49c8493904e124a4cec5f516aa17da356c6ad0c4e30bc13a8c590d0a02b462183088d5b2aa46228635185e1ab24cdc61f0b961cc44c14199832a066410c40f381e62aa2029c22300a608a24cccaaf1a5215d44cbcd331a91264e2758aa893232aa462286ac8fb71aa43ed44c7927a2ac212dc25b098d263e1d585130a05013e02787cd0e252626557886102ee0e0a1cfc39f155d2616444888d0435260e44685ef05a925fe31889728ad3) (ReplayFast.packedGroup 6 0x390472247f9867a1b643fc821e968b0e94408457b841a2e842bd821f000a31824f2c1690445278606c8b448af70cf426e81cf0106174c29389e1043e001412d42d185a20bea1a8c96112b61f0c3de840106a22adc4f2857a810b021455448578be229ac42b867510c21b6459889cd0d96202428c4c618992144c0224c5f853607fc1474c5d8b3e0e2a62dc5ed0c0d2ef63fd8ba1177919e628c86790a3d201e287880698af194c62ace490aae396c5098c539d6a2adc75184c10c1531465d0833d1081313e46f85c0989b11ec2b64be581ba2f92625c5e9118e2a2a338c61108e219c2624c59f0e21311e5688b0c891729ac36987d10be2072c33a86810a321a0c364848b166131062f683c48ff320243fc8546987f2abc53585f10fa21b4c3094ad7937e26ec30941c3838a2b5c0e141dd83ba2ea261ece17175930be6178d48987704e44594c1d88f630746784c39858a0a4a61bc07d043930d60ab821a9867046408587129863094c41b4c2f8aea34aa60ecccd183a2ab2613cc2705e930b6002868a833306641444c2b98862aa46668aad18b21a1413b4af795ee2aba614c4131d790a5e14b8292984f300433849dd93ba216a5ebcbd70b910e6e275839a984b02ec1cd414598e205146374291857e0a42611c99908e23522610c90b0c9d0a0670a8321175a0a0260fc3471159307623d82770c0633ba60dcd610615306667c8ba8982f205c16f4c1582b605d2609c51519e1304670a8bac981f0bbc36c4c0d8406081c10c4c0b846208aa604c74110a9301e36589d70d7a1dec2d94c05972a193a57dc22515f6089a601c47b1a3d18260f88608980311ec2f04bff9332352423d88f903c515ee0b3850f08d910162bd840489cf139c1114bfd9c022fee7228bf99c2a2eb471a43919c1a0e447074bf7915e2eb25e1ca4117852fd6000838a97e716743894bf1821a28125ceccef19e2078c12882ce9333347c69489991a662e725f7cd5d05f52136509866512da3af4766832910992bd61568af497db156c17a4a05903a28123ecc3190642182e332896d0fb2182a247c48d091e08725f5c58b0aed2fa63fd8a411005276676289d91d8d2f9e056829d0b212a9e2cd8aa6831b17b40c64b9f973e2ada3f7c52b0a0e17ea398c69d0d3d07263f785da837307240dc845a8e5f1cbc398821a97cb035419e85e70835206636c881893cf26c455b450d95720eac28642659a7e09946a047cf9012279a004c7cf00112f8e002851897c3233c28c488583fe07c44428aae97bf057c2da4bdd8d9a0b6a23bc477156d279e4f389c488d720242354bdb8ff614e25e9c74117a52f6655b821f0db205fc29e4bd782220d5a5eac2010e860a6c1444bd38bde2a725e8c33d0ba613725e7c2b505252e962eb8ba4979b25443fd85a6979707c447a4ae384062efa408c87915c5203e40885550396203c2b34bc9999a09da457cdf91bde38044574bc792d200225e2c783043d21562e6885497871fec26c4ac7956e1fe45ba47219742073e54681ce859f1c84394821e859b056c563417b9a7e09bc6a04179859a05e40bd82ce97832a345d081cf168b14642c4859d0cf32d1433c4bbf82b616d238ac10b02321c523b9cab907561dca5dec33d116526c60b389b0977713dc2c681be97730a5c15a828e976f213c2e449df93be27945624bb58c46161c2e44bb3839227225d8c10d043d200614b8800975f0adc5614a9b8be229ac54d456b8ad610125c5c94110ea2e2630c8b8592c624ca522c87512c629124d8c527148211ba327cb891716193a13bcb8504ee26c2305cb8b0c151a7e5c4869e85a309dc5c282d08ca32e2432844179712105a13ec27704f9184613b8b850c21154e13b8b850aa5157e13b855e8ab709dc5c2855a8feb09dc5c287f4863b09dc5c2831c862709dc189427584ee09d223dcb8508f514ee5c282770a7518565c2861480172e140058d131a4d0e9e5c583a6880b2e2c2024bad9712389a5d5cb851a212ea65c28d0e974f2e247144ba592a21dc2280cab90a022c4c17f4ba38d9206245984ba18d92275c598477d8ef61df25cfc1670a1e11ba426cb8b0c1a21320b1c4711a51056655a8ab70ff6056410d80fd02421b9a0acc15902c613325cecd4b1a2a17825cdcaf9173329040408ab4972f1aec5164b958cda0bea5c9c03701d52bfe0af8afe88cf149c23387fb0b512e46031822a971f1fec59b4b8d82ce2bfa5c5cf1314da3c525c4ce21111e388a5c3cd390ad10cee38187cd0f7509ce1ab8b39067509963c08265155d09be139826f04392e1668282011a0d24165578d2b1a6e241257ecab90756102a352ce0d0d4a383a23bc47715fa11ca5c1c42115612dbe4b68ebc96932dbc5a48ab896eb2adc4ea85a88df3067c37c4b738ce20bd25b7c88b119d1e9e15f89db0f4d2d9e12d821d00fe08aa0f0c1bd03c2253a5b2cd1508e234744cb4b63857e031c3d34b5d857e066c15080ad05252016222850f100907960e481e5129d07e60fc8b650fbd233e404894f03ca11aa466c8cf16ee23325adcaed09452d561a587651565264613b8c590d0a0c4a184c277061226425a7cd1f1a662bda5a6c90b1c092d2e55a89510bae14e2286c50d088a102c5898500924322244904b499012253c06f80d90db22adc4f3850f088a2ab4402cab7096e20125a1c0830445)))) (q (q (ReplayFast.packedGroup 6 0x22f46524c57833e065c1974bc1904e2abc3008c090dc5228e62387cd104e189449e85cd11461b8c5e04c478f9a20944138625127a1fec45985cd0dc6086c3678c909877258c14f4c058536088a5decbbb0ca2315a5d9c6b9165b2ecc10f4b299bde30546f148a18cda1b8a1e0cab306962aa4312893d0ff62ab43c484a115da2ca43fd86a70a262094413893d155a257446f8bbd0db21b8c1ec866d03ee14041e0829b0445227e413834b1cc62aa4312893d0336227c5598ed515521fec3c484a11d462bb46f18645165222847178a411e0234542608eb50ae6237c46d8be908f630f4185890b067a2e84371861d0cda3904695847118092ca6554858b057213da38bc825104e25742808600823b1e242508aed0b521b642c585ab021e047438b480f83360a6c0ff84a104462bb459447978cda1b8c300c825155e19b424e87c90da629ac381880e82ab2aa42e985cd0e061b8c10d86cf15521fec0aa8c75132a162c15c82db0b5618043cb87e295e7290429387fb03362cec14d81ff094232745768af315521fec04185d30b9a088c38186e3043605a43678c7505b6162c15c879b0c012bce2e083af0782088c0dd815b154a276c025802c8c3f2aa430f8aad03362ac43fd8b210c6a032c06683fb09ca12844238aed0a92258c61d461f8c3e2c94559461f9562135c5568af30c3e2cb42258cb095e7310c6f18aad03362aa45908c5f15e630ac5c58d55199a0b4c0588cdd19ca0c242ae8ba91a46345468e8d390ad2306c4858c3d17de37b45848aad1642066c62f8af3058618d476a84d7156637e42678b3b1956112c6fc8e0115662f946238833194d2ede5db82189877066c49e87fb1642317c0ff8cad019603341fc82c30b12139464e84a115da32a456385a913ae1b6428c85d318760f12654c9770dc61dd46544cb1955224f4628861910bd187e5548841033612844238aed0ff629543f48aa90a92175c49e88df03be0cf4412858b057232bc30f84f6995f086c37186bb099932b60cd8b2115e6317a2bdcaad053624f43fd89630f06323c2c48ca7155e1b642bd88330b5e05a40154cab955a2cec6aa8ccd05a6337467283090aba2ea461e8bef1bda38040588d231a2a347469c85691836242c5848b210336317c57982c30c6a3b542508aed188d32a62e686e6988f3a8c66682d30162337467283090aba2ea46918d151a3a34e42b48c1b1216002c31d83a71c0e191c3288c591cc61fec7208be50ae6258c5228653188e16242ab8bbb0db2392472d8a1318a63c045208a230b51329e4b18ba10b121fe2652c6c915d518de31c863712b21b8c3f9c7f30bb5328e35c82da992b0a6c64a480f821a203a650ca6b0f921b4c56c8aeb021a202c381435189ae13545d08aa9128218945578a6b0f921b4c55f8aeb13a2202c381810d05c2203c56c8a0513520d442e980f90b91327e37189a9101d312e6258aea993b149c52082fe99370c3c19146f392261bca64ccc330c01325e6118e48992b276c2c74591955e11c466682d3016234546908d2b1a6e35346728aad06162d9414d8ba90aba09d4356859118b1324e2e684d899232e844b18b3113c21e0c36c4c8f92c6215a50aca15067d1e962068b470f4930e6638868b18dd1c7638e871f1589302e35c821e9687149c5a149e9981627a2597cb2f05fd063e150818f1871323613a855c99173814611ce191755305e72086a087770eac1dd4bff98462ffc6a4847b000a305a479c18f11e532262898081044d321e283812a990b31c40a18c6e91fb063c62f460f902223f4412880b0c1d320e6f18c14990320940e44c7f81060db263ec977129903ce20a80f2988f33345568c11182a1a941c884e1173a094c3fa89a7106d30f668a8d1d0ada308a617ce4b1cb5305618a8c3d1bf21a723facd150aa62dcc0b187f497a724f459b8b419682170230ec61d17a5304e6098cee832b06545d24be999de0b3c6784bc39c82193a5d3c4eb148a2aa2583c015001a2c1a31fc1ff15110b9631f82e485c70b8c17246458c7e19121d3c2e30c890c6e1d3831a861f0e9c1874651974e19425ddcba71c752eae5d38e38816302c45d5430b9ac60c2a5d4ccfb17512ed65dd8aa892bb222c4ae4bad988e2ae25d2c1f318292d765e18ab4969f2fa455a4adf976a2aa23f7c7ef157126661068b5c88cf214c233490181c22b7a44ec89d156d18863778620915f112c253486981ba2402307c0a30c1d20160f888688fb32e9455a427384e62aa2384c8270e111f164028ab68ce330bc4cc4131969e2662083c10702610bd633882f48cdb2abc3a085ef0f920e7a2adc7c515dd0bee66e8df91d6a037423887fd085619b42ad82fb05ea25946f788af1c0a2c245d68647174e38ec71a84170caa39247228e5b1cae1f6263dc59d0ce531e636889528b37081c03a82228b0b166c2c24c2d80ea13c209ecc7118de30b409e4c058bc230124efc9df1d8d17d65578aa90ba617a427b814d0be9254e55785f112a531de53586d11079055659881550a7931d655b8c75043e1b641758155166131d64eb86c5166131ce28782fe98db2aa426186d90ba609ca0fac07903e91bce0c786f28feb1fd417a47bd8f861ef4200484d8aae396c4264c6b8f921cb43dd400994ce0022634cad315f5319e6a48b94985f30bc5a74c65867a1b642e988b298c7) (q (ReplayFast.packedGroup 6 0x2cca202c4d7080a0f2449e87fb156612bc57685a702260b3455787c90da619b4535870305c203e464f44058f2e0f260cd863e862f0bec5588317127a135c3cb84bf12c50d364d4834c87732ab415582c903822a8419b82cf17e61b621a8c7c90dde167c170434d8f921b4c381821b064e04345d943278e061f9a191c24b0b361c0c10d816905b50c7e5418967152d0c5e17d8d29155e021466682d319ba339455880b100162ab46aa8b21016e02cc356855d1752348c31d8d37102a306c1728ab3155e1f4427281ff03363b5436987fb09ae2c9459d84af1bc62bb4485831f148225dc53183a112ae0dfc18b8513101e1ccc3ab85f8862f298c4bb8a410da624f43fd8b4f171e25f40c1831702190c7e2728f01063e02042898aa5187e250a18fce2f1d46398c55784c11d6a34a42b98c3f1a2a34746998bff17de2f0a18bc827104a30d20bcc06902f10bee2678ab2823b142c6434105968e1032042cab10c3e047408282fb155224f431280850b161f641d58a5509ae228c18b844b18a10c5e28985010e722a1448b42fb8c3e2abc0828aa9156224f431280850b1621042c0814f023a1f6452a87fb09ae0bec2678ab285f71b6436988a105f61dcc1a68ab3155e228449e8797062d0c3e37186e104350bee225844510d22cb2082cab10c3e04741a888a309ae2acc26584d3164a041422c845708962acc0fb8aa90c4a2ab45d082fb0756144c1e48c4f0f9a258c4f08c550f06206217dc44b174215cc2228ea308b237e42608eb5199a0b4c0588cdd19ca310c184855d1752348c68a8d1d1a7215a4005863b1daa2aa449e87fb1c5e22cc2708511102e11ec61e830b05ca193420b8e411876194c6958c47113e37bc5948965161238d45dd8e4b1c8a396c72b8319064219944b68ebd1d9a0ca41dc830f064610141938ec91d723aa418f86a10d3e1a746f1410583ee2aa4312893d0ff604141d585130ee632745428a61122e25dc173874b16922e8438b821f059a1c0c553895c820b2aa4312893d0ff62ab4459810514822a1448b8977171e1c8417d83c11782060a17dc6fb154e32041d241058ff624f455488b31c5e15cc7208df91566333416980b119ba339462183090aba2ea46918d151a3a34e42b4800b0c763b545568f01020a34ac5b2830b05ca1c4459187891d46378c4858e050c8e105c329889f1bda23147008bab1c92396c18c8c530642395c7228e351822383470786a509c221bc5f4825308f620dc2f089a715e60bea388cccd05a602c466e8ce5061215745d48d231a3a34e42b4800b0c760c2c1728f011c5e15cc7208df908e207dc3fd8aad05fe32742878803151a3a8c5f4847b0bc22e544b28e050c8e231420b8bab0ca6392472d831918a60c8472b8e451c6a2ca4565871097671b643678bb298ab29841a083ba989f03144f543c9880e0f241ff8c68942b1c0c553821a8a231fec49e88b317421c8436c821f0ff21e4c598880903c217341a086cf124228542884c4788e233746668aad01b2205c2a88bed1596316261dcba1155218943e486d30c3a3284598895b12c21b643de858b19312f0641283a495e72b2c62c489f88e22ab45ca85e1159630aa388cc59113d041649e87c90da618745358aeb10161c0c388810d15e604143104af38dc626a410d8b310e42265416d48a3899e2aca1a8c61f155e04745548ab1127a135c5568ab3099e2c9445088a315e60c5c2258491099e19b41a84af39146187c55984cf023a2aa455884d7155a2f042258491099e19b41a8418395da12dc2d484cd0306077a18bc3ab155e1b4c3e487fb0ee62bcc17c8201040e080c5378aeb0ace155418b813704321b6412489cb0cda1b8a5e0cab3155e1f2449e87fb059a19b438188b3155e1b4c5358aeb10121c640868a05043e1b8c4098185078208042ee84af117a2c8c64e845a96271b6437189ca95e71f242c5810d0df62bb42d348b38ba6313a451c61f15622acc26b84cf0f2d22865208c7c8f2f209c3cb489f8d0a2fb2353c471155a2e542f08c9518551806369810d0e321c7410f43c195da152208ecaa9023a2e2a173c5d311be22ca166c979039106c65dd8c5482ab065c166411d9552187c3128ab1127a135c41388251566133c08e8841077a021410d858b117a0b9a08ecab11566133c30f84d702aa2ac455984cf0c3e135c08e844b08ae116424c8aad0c0207dc64a411d999a0b4c0588cdd19ca310c184855d1752348c68a8d1d1a7215a44128827001618ec55487fb155a06c444f83c115662094413834b127a1fec2e985cd0e061b8c10d86cf033604721e0c6a70a2625741e0819f032e1afc552832f1626228438b41b195662094413834b155224f43fd81b115662094413834b1552189449e8af283632e3c45985130ba6173438186e304360934367811d033e0cbc38b415582aa112c55487cd1566133c41288270c4a24f426b81b108961f3441288270c4a173410d86cf192106c63ca896319222e84367833d053e086a0aacccd05a602c466e8ce518860c242ae8ba91a46345468e8d390ad22094413800b0c762aa43fd8aad1146227c0cd8a410a4e2acc412882706962aa4312893d0f12128457681550f2a06c461d86e28363209c30081f70bf62f9420d834112c631d42f681b09147311c45186a70a262f044ae83c118ae140245ec33d1176) (ReplayFast.packedGroup 6 0x66c54c40f795662ab45588085009e07a400381f714aa24f43fd80f7023a0bec590819b167618d405b80b312c625cc2728933144e12bc41388250b9e04fa08ec1f7023a115c22c849915220ef4095411d8a2614041d783b10df2144c28083af03ee17ec08e83bd025504760fb83f71522090457140f794aa24f426b86e90ee21d7c07b844b08ae116424c8ba115220474211413f95da32ba095c93d031a258c24984be823b0ef424982cd0c6e285207bc93d0ee21fec5e9819b095e1e24576889c81eb25ac50740b992ca3812055c14f0789001e0f4804f010a2ac4556819f000e10241d580810a260f6c55982ab0a2607dc040822302d22bec5c68409127a1fec26b84cb09a602ac520897706fe2a845d0885315ea2b4c04883dd04b6000c01b8c6501d502ae59281f70a2602044a183c909ae1dcc24d844b08ae12645d089630c621f34055400795662ab4042819f07922ac449e89630c62001c5208a85122e24dc3a587490925001e5568085033e0f24558804f03d2001c3e6863112c62c943fd84d70172112c22b845909322e8407a844b17421f343188963127a1fec04180750b82139446f833d049221842f688bb12420d8a07ac0ab0a4e2e3c19e859d10c219cc2f688bb0e2a248438140b9955a02140cf83c91562013c0f480070f9a18c44b18b2503ee24f43fd84d70172020c4ab85c10a4e327427f8b2307f212bc57680f503ee0c5a07ac33f006200b42d085330ce60ae445e40b9809e07dc3f78aad156202140cf800707921f343188963164a134c26582ab09ae03dc293850f0a162e3c37388e111b602e40cd8aac817312bc08e8aed006202e444e802d0b422ccc0b5851f01e9047615581f7164a134c26584af15da22740b4822b15a60474571822f0db504762018427067e0ff405a82ed06de0c44220813f04b503de0fb87ef055614040d88b2307da0fe401884af005a03dc25e840c815702d40fb82ab09de2bec12e80ab006200bc016821d0b42001426d86730cf2087c34880f4815702d40fb8219067e01bc11c84fc800f2c9426984cb03ee0aac3fd80af154610bc1dc80ab1482255c12f8507023a13a45558259057608ac00381af080902ae2178b25154602bc26984cb03ee0aac3fd87ef02562c8c61680ab14662aac4ab811d04b20aec191412b83ee1fec257878915da12f409589570a4e327427f8317067d04ae0fb87ef025610bc155893d0ff606c42938b8f0dce238444e816904562b4c20183050882192c1ca85aa880b06dc257425f83ee250c57d833f04b2097c55543b983ee1164272833f18590c8e11581af000d0c5e0ad8ae3046e12d20d8c1f712860cfc280419f809e07dc0f48085156224f426b8aad1cc62acc6fc8b2506460204289894315f60ee417d849b12c612fc413882519ba333462c82750aba1f3431889630ae639045f2819f08962e841b1829f0bda10120cfcccd05a602c468a8d2119ca2ea468e8d390ad23c0455682ab0992020457d825d106e2e347518943001618ec2388ed5154a17ec0cf823b095e34ac2c8831716ca0b946f1847b0c9a242c2f08e05172a38646f686511c0206c21dcc51303ee2c841fb80b7016608cc197849686472acc19181e919ba38bc027808515622ab40cd84d309962f947208ccd05a602c468a8d2119ca316413a855d1752347469c856912c6398c005863b03ee3b5449e87fb09ae2ab427882fb0c621f3425f8df91e02209c288844b088a12445d084e11bc63a8c66682d3016234546908d1d1a7215a462c8573001618ec322864d082e15ec3298c450aae30746298c3d0771144678087cd0c622f947208ccd05a602c468a8d2119ca316413a855d1752347469c85690ae6002c31d84711daa130475a8aad095e1e243f784bd062e3a8c6428de308f6191461e830b1216193c5ca85530bc231146958c090dc6323a278cbe51c82258c731857303ee3b542608eb51aaa317c5908b3b18360b0c31a80b701663a8c172893109ca12bc57683171bc611ec4858c3d17de193c7808a23143e2e841a6881e86c71f3410d87030d9e0d8c598859d0db106c63298c110361126e28981f715460cbc6168a32892f1394281440590c20cf21dcca130616396c4858c8b1c910d3615c8c7a86472ab4027899901090c7e61884e0862f0aac6778cf1036e234c28a42fb927a2a1430740ab964a149c5208c9d1466126405542b3842213c20f4c4cf15650726159850883832abc363877b0f4906e646f87d2809f2abc0428ab109ae2ab417d8317079206e4225845708b2125c05a804f075621dc4b5866d17423282027c4910932125c22584d71566013c41281c8809f116422b80b5088a112c5578aad07921f24369893d0ff6013c22c8457016a112c55783c90f921b4c05584e5067e19b45358ba1040e01bc3818aeb194217cc0868a05116a1602027c31f06a20d344d4863108961f2455682ab0a4e29345288a5506461394018802d059207042d0804f064e1c9439588970bd607a4562434d971e200c1a641b985f62abc5568085062e0f2445087c90da62ac449e87fb09ae0ee40cf819709362c8c0ce82f9021a1c645378aeb101a0bb405a8219040e01bc5528c9d0be6200c0dc851087732ab4042831705f61014558434d87720d34018824b09c907a60f4866e8b032c9c2ee45118bba061410f440d8b42))) (q (q (ReplayFast.packedGroup 6 0x146410f85e70ced14b62cf862d0a59227e0c98aac80cb00ac03248979672168a441cab50a260eac1e8487f83ee2b4c114467b8f7e170c1ab858b0ba21b622c0c581157104be337812f0cf521be55c8a85109f222c2c0c58116fe23da32cca430b3101de03b82b28483392c32c85570cca1564120856b06523b3475e896d1426318c72e44c983e20a6c264484d95da1282424c45708b213d41cd48458b06119240cc29d0a2607fc547481583fe144c3f6480f91ce23b456240a38146027c0508ae88fe70d0453284f88fdf1fc42ed47e79552251c42f47d3840208341ae47cf95721ccc531835c8f4b15cc71843398e920ce23ccc53b17dd0d864b18360871b0e34569479782d230122f5c5830bd51dc6092821e8ebf290c390c88b122d184e55787cb0c2500e626a8038890f1b3c193403d8556096c01e81610969068655b8167090d01360d0804c8ce334744828d391029093e36a86d3049d00e601c8aac8a770c241958ce51832347c29d867102c51c5e576837f15611c567518bbc827f102409f47118e6e0b5237dc85b15251ba625884a28db7162c2d546a193be3b120e1c1c31559153e03a854e8d3f178c16a469d956a220c37445b1801a0cbc03c85b0862f258c18b41e383c62ab2348c7430b29193e55c8a6116090bb61768aac8bcb2ab415588a68acb298c2f2877684d3159413442d1853a07c4478416386120cac6728c190aba11ec61e8d150aa60b440b18b948c972abc2f885f48c7b124c58e454f82ce24fa216c42d0a5e153a31bc9630be9187e21383fc8c1f220445045f7882e194a236c013002e11b22fac861070511b622c846c8727096c1c98ad28bd72a8c10c448b90ea126a1c8c87512c6122a068cc1116520e44068817b16e5173e43a8a4d11ba2e3a2dec9790fe5131e1a584c7097d04963cc8ab081b7036c09245a7901a2a7a235c33d08d6087a2cdcaaf1352254a2c8c5f1155d0d9e55c8739150a0d9a11fc67309b6123201ec25b007a087211bc237047e08a22c0cab90e8628ea2bdc63112c6124c5074569935a2fec72b45119bda2c247038bab0c8e392432886591099131655c887909890aa65618ad30552089a280c96b085e2622278c875037100e60c980388937258c318857e84d309a456242718926077a0d4c423067a2d020d1c1a9034509b6138826d043905ce101817289333b5419444978bba17dc5b08aae84df26ac762406f840e01ba0c4c5f1067a202453588d680f709bc25a403d80f600f20bec17d03121772248c5ed119512364e889d3181d122e49e8493126511e668e899717dd11ce3e58300888302b4220446d89aa23ec24f81a383460862220c1a7058a1faa218c4fb17020c32206cd49061510164e68b5913910fb65578a6b18f10f6e55b89d7030214f21dccb95061630821d1c97b0da2272a011c02309aa2aca1cac58b0b850dee1508c250176080448f437996e22d2a1b7ce190ca10d8e3fd8b9e860b2ab425b8aad05360c12191ca210b4d0c8659d8ab2863711143c4402390ea008a170c56705c217e2188c0ad10910b8609b82e0860b059c0e242e78b7a23e46094251906e094427041eb992e396a011caaf155a008c1828a6b0da607ac26b8ab905ce1f243a183790cda155450b8137156e12dc18d816706210c6e377870306b210c2188caaf0da629ac086881305c2087c22587cf08e50b9e55c84d7155e1b4c5358aad033614d41008bd5184a031c3e88aa91566186c2f885dd05ce112c4e181cb1746202c18d42e78f122adc5588a410ff625dc503895105ce2e84188431b98ba19e218bc5f111a10c464f0821e860b133c55942cd867a1c9c2b1402395622ab41888aaf03d6135c55c8305062e0b345568ab7096e2abc55c830503361b4c535837b17160d2c2498827108e0ccc3a28a31088e272c2cc852702ce11b424683a3155a12dc0cd829b02ce06fc015834b06662abc1bd8493162e1d14126893d0da629ac53d8a811246244424589db05be0ae41e6891f0046213c1618ba30bea09bc10f822118662a1a166caa9155a2abc55c830505422adc0cd88a7059a2adc3c48ab2862f066c55c84d70da629ac50b8aeb04021d1c3a2880b17aa086c31a829b07ee295c16185f10b3e258c3374311899e2aca182ca850e86299447b84fb0896290455b84b713610c0e52089e685db0aac45242e19396072c3d0821e85bf2ab4150819b114e2a52166c57d088e11240fe839a85771ffc54842b985361ffc52b425f9bda2ff212ec4b702ce148c23c425985be000c0bd424186360c0a102c21301ed07ae5568007156e111425b8b9e82af055c08641e99bc630820e0caaf0f921cb40e0419f88b2115c0cf41b18b0e1b8a0d7cf010a02143c629419f92262c820c7c8ff05c203e42d3418b9006077c22d416b81ae278207dce57064103de056818e810b27dc4e885a8800f001c26a8ab2809f056c0a940079566001c0f48aad010a013c07b811d1562135c592816b08120eac09f87cd0c620ef452a893d0ff606e44b1818d09260b3449b870304362a145418a7f154e22442cf812b0a1a1b6407d816f0ce604a445e87f9043e07ac0c58205145621145ba887f158a26e43aa863c82d7001c5568085009e03dc558893d023a0ef4374849314aa135c16686370e06086c55384230d9204aa09fc0af13d504ae3e68c48823b) (ReplayFast.packedGroup 6 0x27344b187ab0f062a0c53f87bf156e240c4c2891903da135c4a4812a83db128c5768ab10f62161c36c874f0b8615dc5988a4f03da216a4e6cab7139a2ac44a380a2939b086c40586e115611d763e68b00880b112c3274035935600d44ef83bd156d00d65ab86d508b2115c27587bf0c66276c3ae844d0896277c55b80351016202410d87cd1742285201ac035143a1b6201ac44d0896277c55b827f080a2734536803509ca09244c2830f156128763e6816a942b167c33c4a0f8c2211c45ca4a058896033406584e50c9d1d3e576874f156127f646088bf0ce91eb62f687ac93d7277c4f58ab106962adc4a38b89077a18844c249eb868a2aca4efc9df13d6111455c49eb93d6032c4bf8ab093d7277c4f580cd0af927ae4458a8509362ac24f4c1670055279e2e8827293bf277c55949e1927a21d405e49df8f1e2ab24e4c9631572223c4d080bd0f661eac49e8ab5082229b42988abd155d26e60418ade9363202c4e3476f91261dba4d6caaf0e86254a1acc35911e126ae2e58a4a933b29b453285fa932f037c06c80e114d611aa391caaf0f161c8a3c8cbe304390d5e1ab8ab080cb014c032474189ae051a28ac5ed155e1f2c535874102ed09966788cef1a7e350413287910a29046e26d86730236087a120cdf91c0a191c71884171566378c5588ded0a2223147008e511ca60fac5d588ef0482237e71a831f182121ae439853f892624ba247c41f091d04de2fc81370acd0f9e0d38b0a830f061c2d583e70a7d10b616084d308591c9e435872711bd259e2c18764927f08041068534926f2ae45368a6b0bf6083455749318b06127a1b0c5f114d60d82492c5f112c61f2c318867485e707fc1794921911623c2152c2a504d5000e23e8003054d0a2e16187c90515247e57684ae922b29b45328410902b26143f4434f81022052024c34f0091242622586e3108e2ada47dc459067d0c8e558893d064523e61a287dc91ef2abc1c58a6513110b5e58c82d68b230b0c15e85910cdd13d610084f491e329842a28b5f0b2923b64d68c171cb1239622589770f1e2ada27ac4f50b29238e10087390b6122ce55c8b2f09f9225e1418279044d20ae01184a68f871a4c35046638536198a1beca6d14d60df455745a592a229444fc87c30b490d8e0d2836288a3114424f4639875604fa2efc2cb00a2075a2edcab1112e16ea2d8c2ab105508462e385df05a9083e10782110b0513ce13b8aac884331cc55c42fb8c32258c1e240f5955a116427a8457167a111455b82fb01ea0d1455940f5955a21e407a88250842116422b80b5088a2adc52084f512ba145a210c87915660d1441380f588b2115c05a8445156e1fec27a844b155a145c07a8a850bb62d1207ac4f309ea116422b80b5155a145c07a8421150a18e44b1893681eb18c42d883fd150a03d23a6c21b0b3e1d32442c0b1199a0b4a25ccab7097227f243dc20b13d106be0d78ab882bb057455b44878142121a0d4c1a915690bee44082fa8fdf32bc55b453b83e2325218ec31d0a750136008804c8f330c743cc40d181a22aca38bc4b70e2d16c654288e4840f081c2d847e992f21fba263c345098d072620f81c887770eec55c4085810a2ada360c7e9156d013e0f9804e8d3f22cc55a4009940600222cbc913174d13e65c78ab488232ae420884f8861b2ae42cb8b79061919064ce8aae8833106455c4077876201da19cc6ed0671041655781050bf1173e2e78ab4868f0d1c360461d86922a8a2e2c87b0c39063643d818c854f0a9c7284589841a2ee22a2ca3f157112a6010801d03c50d5e1ab82af176911d6524821a87e3149c5218b991285019623a80650389009e1c0802706ed047e08f8ab907e22aa45568925122a246c1a586351562209c41281471566135c2678977018e22142548ab912ee0e9432744a987ee0b0c2c48a6117421e0c36c821f1012253a1f8caad0696211c55b43cb8b8a1a7a1a0c23715c5051e24f8b030951048e1008527143a0bfa08fc0c70196033455683f907e218d41a5819b093e2ac455984cf09ae209c4268847156e2aa448a890911c6048c4138ab71552047c24986e30d9e17c46488aaf05861f3410683f682470f140a386410cfe1b6409184930dc61b3c1e58abf043e0d042a2888291c70d2c24f8ab3099e135c55b8aa9122a242448d879511da127c26784d7156e19f4471897709be07fc4c7834112fa1b245f048e391c62ada476c3c511c62adc26f897703fe263c1a085e712fa1b24467821e91071ae4550412381060d2c0cd8ab3109a211c2e585cd156a0a6c2898883024606942d781ff13c9239e55b897714861d3a471c1ff05fe1dd429386e691c31b2428c48df9402099a46bc49f0da62afa218c4311571234e2188ab8919725dc51f48bd8f9a1674339811902511a463488ab8905b29ac41648b584a611f2453ca3d163d22965268a51158911a65e48aac86671b642d742f790c2087a112c907093d079e0ad8aac8247020c48a834b156a0f541e8877512ee261c55b82f71562241c19987ff092610e40f384b308d20e84269822515a60f840914425958a238c4af8424914705a435d82288d871b0c450c6b9064d19de55b8523156e0bdc0d043e5888a0f92247c4bd14b10576247815d043912160b3852315822e3212ec443043a121417e825c854f394c1f582a68c5b)) (q (ReplayFast.packedGroup 6 0x14f6027816d099e07a449841b193be2adc55a87fb12a2171401a8285095e0efc1998aed050618cc13c84c50a4e29042fd823b0452225c4eb8169010614f40d885c8898b171401a8285095e2bb44ef8ab70f521524371435193be2adc14283450fc2127c26b83510dc510de43a8ab4877f2ad452a8ab10fb21fec1bc4333806a277c14280bb008109ce55c8a85098907a65d28aac809f259c0278aac82db185413a832b0162348431d8d371a9a0c2c1728ed51bf2038406e8ea319ba11a45f485e1172a25947028647118a105c5d586550aae314c5098e5b1c9638d45fb8ccd17d9010643a84af15da038406e80d7148a2e2c3d987b70f560d2c24f876509ae0bc40b78bd90b3e2ab462d8908806b277c7518ab7050a0a0c319844b006a345430a80411daa09cc62c8275065602c4690863b0666113422b84591d6a244c27584c11cc62aa40ee8671086e14fc5308a6b1e0234ac5b2830b05ca07a42a28333089a277c55b816d04e6115c22c84eb155218cc13f844b0082244c21b853f14c22db4536896305060efc35f888f04922ac42bf87b30f6e1eac33785ed0a86328c18741e9956a38bc2b98e410d4e07a22a2c333089a277c55b816d13ae112c02085450e1e01022a2c70b166105b6139833308ae11642758aa90c6609fc4ef8ab708960104226853f14d60a0c536816d12c6000c33f87830e2a151240ac52715191c560b5870f0e161b64598467f806a345430a827318b209d419580b11a4218ec199845708b213ac55481dd0ce218cc4ef8ab7089601042268913086e14fc5358d2b16ca0c2c1728a611e0229b42388e6309823ad476a8ea30f5630ac2cb85e1156a38c45ca83bf12ca39044478511093637922a2c0410666113429f828304fe29b45338a5b0c66277c55b844b04e6115c22c84eb155210dc4b1879d0cde19e42a188c313aa2cc42a28a7f1402216a2a2c33308ae1164489849b156114fe139833308ae11644b186330a8a13ac554844d0896277c55b87cd0f061e74337867f0bda1b6429f87b30f6e205438a8ab119461c2240ac5191012253a29fc63313be2adc22582730666113422b8459122613ac55485450f9a205455886cf0a7d20564b187830f3a19fc36c866f138e230424d8ab08e2b1b1455887098e121a9610d84931029181e72883e11ca515163e680410e1618cc139833308ae11644b184eb15521e0c4ef8ab708961134503854513be2adc2258041066611344eb870f139515160b5821e886f258c55787cb08e61c3c42b433395722a1419943398fee087a199cab908960ce455c8633156225cc05d8aa9086e1d243a58a1b066510de225864e8673222c2a2433392c618f2186c70f0e162cc2139c44b015a031c06180bf1552139455c8a8511162734327874b133e2ac212acbcd1561093e3d9817684832adc13988390cfe19f4199421794d6166a020c0351a2a185466e88851a4218ec22589df156e0a1414186331daa257c12087b30f560c3455c8f0108ae116427589db12262aa46218c591cc61a140b5830912c614d453f8a8308d21e0c2388df903ba19c461e830b05ca010405280d30d9e121c64886b9199a280423e821f140e1a945358a5b0c9a34ac42d86a70f3a259437e8e0519e239044628bed0671010601a8d150c2a33744428d210c760c3455c845908ae13ac621830903ba19c44ed8c5915521a142348c3d06160b9431982410f5605ac4ef8ab71226258c3c1827f0506112c4af8df90f6614d42388a8314fe398c7808ed5042e29b45358a5b1a5617845ca89651c0a191c462843710b628045d08c9108fa087c36a824f000a095402081e31c821c545fb8ccd17d910de5b68ab70f3a0bec2cf85ed11860c3c5584217861a2ae422c845713b618cc12087ab09d62aa40b589df156e258c3c186d90506112c4af8a8314fe1edc3d9803504f2253c4058809043e2e8421b859f130a280455c844b0b3e086c2f68a4b0c0e0bec0418ab510b6144c111841b156205a410b443792c614cc2f6821b0e122ac219ccbf70e29085e10b8aa0861b2a14120c95f0896277c55b86331326028405286cf0482033406580bb018e13945548ab90f9a298419c8749140e1ae418685950a3226544fe84368483264c126895f13be2adc01a8d150c2a2214690863b08963a8c14186331cc61ab40ee8671139a115c275859713b62aa46218ab518b21a1428987cd12c611a40b58783187a0c2c17289eb048229b427e888f09362ac2120c9eb1e021b3c06980a501423ad476a84c10b36281c238821f1c821ae4243873f1a5617845ca8965048127ae3678a610672281c60549cd95721d243274993956214fc4af844b13be2adc31980cd019602ec06384e515521f340b58ab914c2193c4b1888b00121e0c2a286d9129e202c40483a5043e167c5d0879d1402229a29fc63312c625fc24d8ab9111a115c22c853f1325257e226844f1572222c542849b15612526341895f0ce92466404821f0a3227f41e549038b522d4c2d7475d925e2ddc4964035806a1ce455c87370e6a1ecc319845908ae244c2758aa912c62ac429fc9470a7d00d601a8aa9016e02cc0f6c4e5080900d631987bf140a26ac01a87b703da222419d41ed8f6e126c5584035880a116422b89db135613ac2268a0513d6112c4ef8ab7050a18cc0f68035128e2ac20f6ca0b0eba) (ReplayFast.packedGroup 6 0x297a12ac1bb1012222c4b1882c83bf0d1446b41bb850600d448a89df156e18cc06781bb1012095c1418035019e06ec48a803b13be2adc1428ab31012275406f86d3129e27145588ac90fee247c4a3834b0a92077c12a86e284af2aa4056896304ee11cc3698a070b3e1b8a12ac5ef1199093e1a2849e83770a0c01a841104762ae448a8153007618cc13c81bb050600d40a9803b13be2adc142863304f202b40618ab3082208ec3e484af15da2ac43698aa9122a251c55681b513360ef4249817f0f6106ee49287cb0be2258c28c886115523224369817f843e1df42f4877682ef12bc4b384d50b6a177c0db8aac829b24944b1814d05ed054e0bb8ab5156600d4142817f14d6054a0bfc8750f5e1ecc01a89df156e0a143198059093e1d942de84d7135229e20bbc7430f6600d414282830c6624543ba8773111e2acc0a9892b12c5054e3a18ab90696127c3b2846509ae23fa01dc03b156504c655787cb0be205da020c34b0926127c26b84cf074500ee0988aa900762abc01a89df156e0a1414182790f9617c40a9804105060a1401a803b02622aa4319817e808329ac365817706e201042ee86130f5e09243c58185095e0bc45768ab1093e2ab42c3834b036a095455a41b595722a94289815b045105fe55785f10f96133c558849f06960d145c58ab5128e2454127875c82a72abc39f83ec826300ec55781310e7e0fb2098c035050a09e4319827f0506277c01d80bb015a2abc4b184730be21f2c55b859f0d8e26141b88ab9008211941a584c715622ad44e4877480832abc4eb851514d61b8c4d8821a807700d44ef8285050609fc319827900762aa405d80ad01662acc09889631daa12bc24f893106962ac46f189e112fe2ad40bf897f12c60d2c4f08ab50082223c3ba4041950629fc3d587b70f662adc4bf89630696278455a89d715721044297852b14da398c55480dd01ae3a8c3f480bd10c601040a985ed04ee292c3378675136627040418aad0dfa12f4258814301d606ec40c86bd0e9e1d642d94153849a0d2c4b180e101ba086c0da8ab713ae0d2c576815302e205a438784730cde09ec2f9884b04ae16bc13089b50e0216ca0dac6c9155a1d342cf871b007e0b3c0ad81c680832aa44b18ab50696218c126804115722ad4208852f0a56033c75a896318b2311455484711042038406e85ed149619d40418be90d922ab425e84b1028603ac0dd8ccd03b633742ad8719030a1c7c1a04041843605b40208aac82ff26843ba416d8d9204aa098cab300762aa405680bb12c631647318c4508e2277c55b882101c2037401a8ea3050a0a0c13f863304f2135c1998ed5095e13542678b250996134c5768cdd1d6a05b45f487cd0d9225ec5588de30262209c24989850bda15fc3d987b714fe2a0c5258aef05e22ab40bf81850e3e333425e8341113a0d7a098c309065602c400584d519ba0774691863b099e25ec4eb86c90f9a03740708be91d6a134c2658f011572135c4b18c591cc611c441089e1156a38c42088a6d0a562bc472081b50f661edc53f8a8315de0bc40958aad030a1c7c66689850dc612f42ae85ed190a11ec4688777101e34ac4828e510c2204c432283b8836b258c24d89a1111a06d4460852c86830c2419580b100160774691863b0aba11ec68f8b870c8a3c0455c8ab51c621044536852b11a21ddc6428e41101e34ac728861102620ee2199c97f156109de446849082df1f2c41e40cf957214c4208404182e21baa01dcab1156600d44ef8ab7050a18cc020803b009e127c267816c807718cc142803515660104141803b082229b455c853113be2adc4eb80cf128e05b41a5875d0f661b244a7880b02de2e2444688a1130907a63628ca282df0d2c310416d893e135c5d040cf868a127c3648abe80832acc01a89df156e0a1402086e3019e0d143f0849f0f9a135c377859f02dd033e02089df156e00d44bb803b0dc6033c4478774819f251c051404f928e2a14445856e808300ec01a89df156e0a0c067804112ee1dca020c24b00762acc01a828513be2adc1418279111a25dc55c8f0108221dd428983af03d201043d9849a808314c4297803b0a261ab44468d151566013c01a8285095e11c44ef828304f2127c3b284cb155a12f40ee81b109d6276c6218c590d0a01042f68a4b08d238c420d8083187a089c569823b07c234ac728816c83d3160c55681b182b60d02067c0cf013e2cfc4d5404f806a0a144ef8ab70506398c1a2849f09ae133c5d089770ee500ee5598035050a12bc57689df156e0a0c55a83bf156225443fd8d1500762adc55a8ab10ff63c0452089770f5100ee01d8e63068a0fe443a8549193a2ab426c87a90b9a242201dcab3156a0ccc62183090656277c55b83bf007600d44ef828518b2031c020403b83ba02c430a8d210c7607a4695867113be2ad401a8285156200ec62c80c7008100ee13a8ab50666310c4ef8ab7006a0efc34281dd0ae638bc76a882101c2037475182830ff610dc0d887a3155a33342c082771bc6131461e86450a4e3274520830b0bf6390401d890b0a62013c75a8cdd0a222fa40b141e995662ad41998c430d0a09d455a85731c5e2acc238803513be0a140ee8b650a7a2ad42b98e2f156600d44ef828503d2032c02041e9956611c4027816d03d2211229ecab90a7a004c00a8a850b2d))))) (q (q (q (ReplayFast.packedGroup 6 0xce42d4430f8032007c022430188d21782174c68111490a9e5cb8ab6853f22d4153417388aa05ca142c6471bf23812141c4d5126109fe184855c84f32ad403e83df082a0f5a0f2cab70fee27540f2427395ee2fba12bc4c30cf508ee6728c1883cf10bc55941e592062ada0efc0a1014a034c3a486c283bb112c226894e83b725dc32740e9810603a20ebc2b505822b0a0e6cacd156d06c655a887508b506564798cdd0aa505de69b8d4c82a72ae410680ce82871f44180413599de33c4392872b1589047e0ef8ab2808f011c55b411b82d229cc451411189ca1d92075c44f049d032668a847117d9030e2a486e2817f175c32e40bd94fe1692030c52717320f42023c16907b22dfc2d74041956e25dc3fb82eb16ea05a457c403f8db2123463d403b8be614b201ac285050600d40208aaf017a00ec05f8ab302ee13540b88930807702f401a803b0fc22aca01dc035017a2acc01d8b250ec900ee01a80bd15622d540648285006a129c319827f13be00ec05e8279050601045578ab116aa25fc4b189e1156a2acc059893102e2076c3e6803f0b42075c0db8aac807f258c26d866f0bda2abc0ed816902e209345768ab9082214bc2958a6d1562258c55b866f0f3a17cc5048061007e2adc08d86f5039a219c2c9888f018500fe0888aed15622adc00287f70b4616ec2ed803f0d562ab425e84b1036e050c0eb80eb008e30da088c21f0222168c3f8874c81932aa44a382371711030e29382fe817b02f455480bb015a258c05980b7023e2ae40208aaf007600d44ef8285050618cc13c80c306aa033c4478ab506662aca061cab112c62adc55984af123e06c455883bd03ba0ef455887cd15722abc2088a6d0a5614bc064849b02a61edc0ca80c3026a202c23a41dd956a1a741c841b1846e126c3db88bd036209344bd8931154a135c55a8be518e906c65588aa9157206c440c81e7154906c64b18ab507220cf414f4195904e22420a9c7cd02a6258c26d85e701f20f144c2814f06bd054e554803f1562258c09a859f01462ab435584bd09622ccc04080ea826b258c06188091016087c10d85ed10c1030e4b18277061d02f608f8885001601046958aaf007600d44ef8ab7050a0a0c3198279017a02b406380c3017e310c18481dd1a46241431d813515722ab40ca8845156504d60f2841114da2ac40d883bd0476162c2c3898504ae17440a9814f026a1c4421e88cc84af2adc1de8985043e20241878737135508ee1de87bf1562251c506836d0b86172c249875d0f6e1c24085821f10a2247c55941b188222ae42898aa503622ab205ec0bd1561079676a8ab5128221d42b98e2f1cc63c047518ab71562378c3ec87fb0c8a37e45b2869f06161384485864d1c0a105c70c8bab0caa155c6298a131cb6390472440bd8c661f340b5811f15720104557803b006a277c55b828303ca02f40678531156a17ec1a98814817b277c55b8633050600d401d811f0f9a05ac0f2828504fe09e44048963128e08dc11d8773082202f4536882503c209dc4bd8ae08477202455a8a8d067a149c49b88d4846f21d40648ab483cb087c4b18782823f2a145588237006a18cc4bf8aa9023e222c4b18b1a83c320240f281e105d108de05d897e815702ac20d41c580c2018c0e241bb91e22ae20a9c7bf13cd044e5df815b046d0326445888f0ee9010655981bb156a0cec0568aa91282171443a803b006a277c55b82850f9212bc576836b156600d414284af15da06ec55a833b015a2aa44a085c502a6277c55b82830c66149c5b5899d01920d442578aed1562044c0208493131626545ee40c983762ad44ef8ab714aa0a0c52080350a4e17ec4ce8a510c66095c0648ab3067602b455489410f920a1413989610b8a02fc43a8153007609e419e84dd0106225c111823b06e21edc3cf875d156231b4020437186e2160c0ad8aac86e311943b2849f09ae204c55786d3073e29ac0868c4a86d7073c558812516aa124c3fd858b0b561b3437687e286a32aa43cf87610db62ac2064c1bb156a095c19d80ad1552250443a803b006a0a1413f8279019202f43db87ab06962acc24f84d7156a1d940868a6b15b10cee0dd8ab510ea00ec31987cb0be2258c430833d08350cce263846484af06ec01d80bb018e095c5548333132e2ad212bc0c70f9606ec55a80bb1552171401d803513be2adc14282830c6621f464e825703762ad443e8035050621e455c87f3018e1f2c05d8aa90b8a277c55b82850c66167c5598335049e0d441a286cd15922bac45f885684af19e455984af06a22bb456341bb8376054c29a425589ae13544e288090e062ec20a6c5f10f9605320ddc283006a245401d86330376095412b888b068202b455489df156e222c63e8a3d150a25dc0a9803b006a0a143198333015a2acc19d8ab10afe013c4b084c311ad0cee4458a8512ee1f24558857f009e256c4b088d70f7a1eec5428ab1128e12242e1858b043e10ec38142578376277c55b825712ee09541418035122a054c01d82850c6602ec0638aa915661f2c2f8851912922a4c4b481df068a1b4c3de877702d62b2410f8aeb0f0a202c48c840114fa0cea12bc035050a2acc12781bb1566277c55b8a8504ae213a1a0c7cb0be218da199c5191249093e267824e85ef0d1423242f18be2258c1b54257950a0a1431984650696) (q (ReplayFast.packedGroup 6 0x2ab23edc73915711d966958765155d130e26183a28fb30af401a82928f831ce4542875e8f7b300c32843e5868a0f923d8c3450e7d1e7e6088632817f251c3128ab7017e1fec52a887510821da619e88690ed21b02026c9470c4a1efc1d6879f006a084c1a5845708b2092c2e5804d176d1e7e5aa83ac8c6f0bd45fb40b9817218da3c5ce5107d2394a3c2cded0d851d9660187648eef300c62646c38c221b0a084c445108502fe0858109017d0e5608583948ed3112c48f44c781ae037407084c68bcb2ab410c86f90bc9163630a858c8d431854301ccdd18b22aa462186850abe180a34dcaaf1a5611c461346938d2610ac34d86a08c6f22dc31b447988e211e23b2cd330ec311c435447598896193a32dc0810cb5065e009800f032e0efa3a7c44508091d361fc8e6287df0d2c35583ef125905de0bb8d150ce11cfe26a81468e3f0d1423645e19bda178205fc7bf017d1b8610d898510161b8238dc0a501421b8c0694715925a1c261a587dd15651c0630c897287b30f6455a4529896e2e7a234c5290a0e11a237ac9630c621f2c55d46f186960d1449746ed8af630044d38c128a3f185c28f46eb92a22d72301cc0319e233bc62c86030b191ba676289ed1d8d13862708ab08dbf20dc55946db8d6a184a362cccd0611185666e86148d8718dc35acdf91c011ab6556829b13d11a9e0cd829b052514ee0cd853a8d0306b4017467f8c32251c588467b928e2e222c6cccd0ac1125e55a80fd09b905262c68ab0826704cc0a4849686130c2460c8ba9159e09fa298cc0118cd120e62686a90bbe11d6238867a87b3102435a432387aa00a404442cd98b21a142af4277983220a413a421389260eb20b9c8dd0e3a0b32095c6ef025503fe4bc897b02e621cc07f89770896084c4de89bb04ed084e2f88aaf02a62ad41c88ab082e705cc1a28ab282e7112c0b984cf156505ce0a38aac81ff19fc2258aad028e2acc5568977089603fc55c83490686084c208848315720f8428840ff92ee25e44bd8ab307b22ab423a8ab108962ae40cd891f095e0d241a1821306962abc4de89bb136e2ad419187fb0a620f0407f8a79155205cc1cd453184ee1b8a23acab906922ac41a2834b155e26fc4dd844b12b211d42988ab1127a0d141a5875c8a632ad43e483ad15ae2aa428a851088eb1eac3d98566872f00d414941f7865e07da1c6c38d072e096a1c9cc1b073d0e361c6839287b311d44bb8ab90a622acc5be844b041a17ec29383d912ee2ae455986810fba2ab21ecc6a706862ac43fd8aad1676066c1ec891f0026092c1cd86e30a922aa2353cab915661f74556468195662ab4340824b02aa160a340c97912f62564558834507210f661a185830df205d448f83d888eb25dc2258153156907de29881f708e919fe2678ab28cf734a4600466f955e1f242b34651955e34ac2388d33081909d613a8c1917522b3c64646158aa633945d48ccd19190de655a87fb14aa0de43ec42b78c2a0ada171c56d0b7a18ec48282e284ab133c12a46478e1a1c5213ec55304f918de70d8baa8c67386c5dd46139c361942142c965050918464b28e068bdf242c14245e19216381a185cd4b0615177e6a58bee8bb7221469045c9910a348a005c885001502c60588d208b7b02c4691456d8162002a279c4f30ad915ee27985e08ac313cc68f430986121582195c309065509d613a8560863b0c745074487950a15ea22ac73508a90d661ac8ab8852f0a5c55c40d381a6121a277c4ef15690ab64bd82ac87c3065c1f0411b8d76046a187c8cb1571007600e830e842318ac10841db83b62ae2030ca4100c116e652987c08b57298449b448f8562123a2c8c2c50b2107d64908ab8818303040fa41178b420b0c08b8672886f221c21b43a387462aa20efc98103bd07a64bd81e884ef258c13b44f5889613d22d1c59d0f39165e4d586a48b27261424d4587904a15d644487e88abb25dc3e742b78c760ada19cc2a106710b8e60d82e2856f0adc171455384ea0caa0bbcaaf1a5215d40bb45458be229ac57345438a4e143c20c453f8a5e2b4a1d6c9470c4a1d720fac3ad03e903c65548b8301e1081e00982068a7b1bc43c48aac895712dc37c84aa8a2b020428982031285144655c832f0ee913be52a8bda89db1fec55844cb92c612fa067c0cf1571131e55b8a4312ee239c10f8b6910d113162cf87cd0f391296557872d0f961b7a0c5c7a90315124644a8ab888f72a145e544758a2611a6226850288ab1bb45804369955e1f443668368887b20743b4821e8877258c0a144378e8e2152156c9d7110509ae29082ad080e09aa20dc1930fb50f8622c8bbe87a30aac27743bf8afa1e221dcc08109d90e8e42e84f686d70d14559435594da298420842bf8f16098455741af9daa2ae40fb8f0106aa314c22281ae855f2abc1b582af057d033e22680ce873f0a146f1890a871f12dc0b3822301060d5a1b6c7cd1506299c1b6437189961ba21b6ca03178d0afe55c81f7057e066c01a829286d72abc55c82af041a066c52b404d8432160c018804c86bf0e3c1c643538b3a16e21a8cb5d15610cee41386208673066c21941b7836e177a15bc6711835066614d8198852f21d44478ab50a2613f2114c2b7052d084644c8210838b2ab40b081c50451061e55880d50b16061c2d5810f0e250cce55b84a50302) (ReplayFast.packedGroup 6 0x107e32a8e35083d129e14b8c9a85ab38d45098e4505a90c1e22b8459060d12563c28140860f13ac183418992c621d40c442ef85de087a1f5c049092a30fa1b0c88906c10ca672883eb0651027604e8427155512963668984892b08343ef441b96de130420d445589c22fe2209c27d135e104a20dc6650835104e61484128093012455b8455040611143ed4455955a012455b8ab303261e22217c655083f30bc1f6404f84ea20a402743298f0a37b41a38e010aae199413e8c9b04d60ca47668b6f14261f9416a8e531c8a23bc46f41418ca61f942ab8140883709f4209cecd0826326a1f0c2b307c1104e194826a86cf3aa41b343ed8aae284c3328b6f05663b341f0cc9b06520a5a1cac4131d7d0e364b6866886cf25b475f435f9c9639721a3ce490cad0b567248e5c859715b431d400b801618ea159ceff0ab10ab677f860c852f3bfc2b5427d9e021562135cf010ad5084604182d483e72a1455c411383e6044a0b9c8d902e504960928ab4840b14a455b4203888a1d620dbc65b156904463758ab4821f0d7c1c640f78f9a1152069c88b052d029605280d281b70d2434040c380a213ca05fc4bd04d502d61568ab6815f080c1f0408b8e7a0842028c3090ac1013e13e8c18809b320c71a404980a20124026844b01ee2acc2768a55068a135444f8ab116b6133435d818d0926030a026c44515721ce450b404981162acc07b8ab500a20124026804f08ae116405a8963155a0d1c27286b7032217cc299408b8f822ae2028caad01ee1ec45594049817e043c07b8aad0092013416580af0222115c22c88fb09ca022c15981b7156610bc02880db189d06de1a28ab282232ab4088873f1565044607b83451565043e55c88790e72295454288d2817f03dc55a80bf0f822ae205fc3ab017e2aca026caaf0e5a03dc0268ab3068a135444f8aad06ce063455884a507da124c558893d03c9013655780f7156a2acc087804d155e03dc559886f034e0bda026c04d083d043e1a2863910dd013e027810e80ef2abc396807681ef2ab4558897f157206dc557886f01ee258c20d839481ef2ab45598aaf10de187410280f706860442239c93d01f1107e4b183948837013c08743b1842a0a7a1cac63108e50d9e1a2841a862b1f0c34a869283db12cc28e841f0549013602681ec84df1df42b2415384de1ba41778152834729fc0d141c9897a07220f2cab715621fec52a8b5b03ca1b043b8430d8f0217e213bc6b50c6504f66998561027a300a12bcd41057e34fa00fc021003e1b7a10ac0d501ae1382107c0df01c2138200cc01900361b7a0f6c10f15721ce40ed41e5893e2d6c21c844b03c906e66f18c83062a18ca088c2150221068e4a285b882e3178c2e3871082a73b14763826f113627b4343414194263c04305413d895204f2092c93d0361043e5568193187e043c55440f990ea132a061ca550ff61ea449e8875024a06e437240bf868a04fa027c0c31562227c559804f017d030e026870d01862ad40268141156e1f04226815281872abc3968a6b133603e43e38ab109a211340d3849f094e0d2c4298b15018505060d18ab4809b1894026404f809e2ab2026c04d1565043e15e82a1006a0834149404f86361e242258366809b0134556889f156202fc20d831b009e2ae2085cce504ed01360268737135503e65578a6b028101de3bc8104809b2ac403b8735092601342ba8b3f15621882026c04d156a01dc39c872d155e143455b40778e1a1efc5588077034e076c4a38625009a2ad455984d5068a2c2c5ad849f0896079407c80771566069c26a804d068a127c2258aad03b61894558870d0f7e1c1c18687bb0dba05c207ccaaf14d61f1c0a0821f072a18e437a4077956e013455981a7161501360268737135501363868ab100ee1cb40d38a6b07622adc4a38ab302162ac41d88ab70e1a1efc03b872d15662ab453587c11572251c31286ff009a0d2c107875d0e161c3c57580350d6620241ca80f90d7a05fa026c04d156d042e3e3814102160d2c0618b69123e112c08786d90619043e08785b681872adc4a381ed043e1fdc06181e483db043c5f5410b94d61cb438681410f8e2ac43df81a715662ab426a89470c4a1cfc5ad844b03ca087c085810f0b1619742bb84930da21d6c08240f994d61cb44a386250f7e0e540b8817f0efa16ca03bcab107622adc07c873504262abc3e08ab90c4a2ad43868ab303da0d24387870b04ae112c27280771661095e3858201156a0d54575880b167e167a0f6cab315620ec455b80f90e6a084c5568aaf0f822ae43128ab50e1a11b439f844b08ae1b8412482190e161c3c1868077992201dc0b841b7841a00d435940f98e1a2abc1d88ab70f822ae43128ab3036e083c55682570c4a2ac44a3834b0eba2adc3e08ab915662abc1a484d5034e2ad40f68aaf156e1f0455c8ab3041e0d2426a81a7156a125407c8aa483db129c22581ed00ee05c4186425792c61e0c12b844b0c8d095e55a83550e161c3c0b5859f162506de1d88ab715660134557417194fe2a0c4a3862504ad03e60b881b70b69013655881a709aa2ab424f844b0f822ae44a386250b421c2c38783bd009a2cc43708a8314fe083401a86b301f2130a3a7c20d0fb10ec655a81a395661d3c100873908162ae41d883af088a068c3c48aac8e9f2acc0d3874f0f12))) (q (ReplayFast.packedGroup 6 0x3a8c1c1844b0056398c019836909823ad4621832b1a2a02846f18d55074e02c466683090ce2306c2f78cad18b22aa43428991052a37b430886db1642186c1fb82c31daa2ac41c7802502d605a423e821f05d60ec472083e0804b2aa45568cad07ee0b0c590861b071e0e0c0158ab1128e398c1b4851318860cac68a80a11bc635541d380b1199a0c243388c1b0bde1a1462c80511322066c76a829b0066088c029808300f21e54272821f004a00140e381e303b2120c66e8ded0fea184436d8e4104790f867188494852b33340288d1505290ec65c588330ff10e0e0158aa91cc62ab41b48c43065634540508de31aaa0e9c0588ccd061219c460d85ef195a1a1462c805113222c8430d83f705863b5401987750822223c7208a6d1bf2258c1c78b4d09c20dbc0b58295070637b41f0823c80572aa45588aad0a262c8430d83f7058632b414d803315662cec015894712c6161c380888b0762289c0b486b904462b84041876e80572ab46568ab115522acc59d80331642186c1fb82c303360a6c0158169076325dc4b18701071e286453d8a81007e2a82015caa9128e144c30d80330446020c015879515da25dc380838f1432087c36c841c871f258c3c14369889a2aa40cd8ab1062e093c5594317889a08dc33d834b05c3119455942d581ae0374364897d09ae2acc1a28146859f0afc257844b05860a0425183490d7e29b41198aaf0be21b2c2ee428189ae2e8213fc4c11d6a3b54617828104fd0ae6700845485033904722427f942619541928665082508f62608eb5190606e41a381410aae15cc11e841a84db0c6420d423d9c620b52102c401129d01164d1801f008907be28c89e313ba14620e2c01904da273a0dfc235047a29d2081c429020506964458a65062d05f61b48aae818700641d8402b80a62aa40e2802b0f220d5a019cab1156600cc55b8aa902fa030a0c3c963111618f20becaa9156205f43808ab300660f9c55b417d95522adc0198ab3156205f4061cab907ce030c222834b046e19ea0becab115522acc019817b156d03466fc85df104603420bdc3e709aa069c21c8b7b069619ea0aecd15189a0c2a061c4d5088a1daa050c0b10595027e4c389cc80cf02e40bd8c2280cb028404f86230ae100ce559803300ca2adc22184cf0a462ab412e8b070cee12ac0fd858280cb019402e8ab880cb2aa4032806715620e844a38aaf11160da42498b8880cf01940198aa900ce18945428ab112e501960198ab700ca2ae40ff8afc80cb2adc0ae84470892244c2258065155e1b4c5318ab3068a2ab40cd829b17aa114c182828b05c2030a0aecab3156e1e3c556406595662adc019806508962cac0f88345156e148c5548aad00ce059c0cd829b1562132431284530d5a00745b3894702ba00141c788e11661019655980651559040e1ff83fc811b179c1e240658f1e2ada019c0331572017655b8445155a08143e2808d096e059c28781ff03360a6c0324059863e0a02019cab715662ab40be805d156e2ab425b8167156a2acc55480590fa2298c369887903360a6c4728305037e069401988e503361b4c5318437068a114c0e589c31396202c081887911ca069414d8433004a032c1df40339716250430c80330696061c3c7417d88861e3a081c5f114c61f441b4817d0436150433c810314f106963698a630e8626b42a1854504c218220c3caa9155a12dc0b381bf029229dc22984a30396272c0618023059e0b8410f84630e2608040be8661071d00ce14d819b02ce07c421983f7004a08d41158033077d030e3948bf280b33ad402e8c59188634546668aa90d0a030c66e827f156e2ab425b81671c5e2ad47528ab30d8a347419580b10ce20b2c5578d2b0ca211c418082e518ce0a1420b89410c3201646aa819b053607c41f08433037e0fdc6f7802502920b0c3618a770ae605ac2158ed5077e032c7318bf71676107a02ccaa900ba186455a8881155a2adc5598a850f9a01644b18a610f06066c4728b3b08a6233c32787af0879017655b8aad096e2ad45598aa900ba110c0c3819b053622ac52b834906861ffa0c3c881088612dc542862500b222aa02ecab7155a2acc59d850d0da6298c5568ab71566065c25b8ab515521e3c472819b053613cc22389db17aa0a2c29b8a851282197c1ae8a7b057207f451c834900ba114c55f802303960b843d081a508be061c0f784b913e610d44ff450d955a2adc5598aaf09e7065c3c784470a7513460c4851886d31d141b4430198860c0455442cd98860b3455444cd98e231bc4d38697063d083e36d88b082f7345400f8019041e05ec5ce853089972f4410f441b9d6a106a23ac01f041e2e72180cc590d0a0c02185c40d08ea0c2a261c21f0c5a179c30d89f5073911be2e68a4a833306b406683cc80cf2adc55680670cee06621f0caaf08e234ac68a8c4315521a6c5b987fd0af61bb406f8550872b3aa41ca82e708de0f8212ec19b0536148c25b81c503360a6c0b386ad00a60972237c4c11d990a5614a8ccd01850b9e260838c85bb0a6c16e42958ec20b9a033cab70a462ab425b81670cee066c14d8b070d5a06fc012857d166a1ffc237806700a62552022c1f1134a006414a80448333148c0f88b0703310fb672083471c8a0d7c1f642e79a5234cc55786a905ce120a259cab914ca2c32254c5c91209) (q (ReplayFast.packedGroup 6 0x2d437385cd0d4901165588033003a00bc1dd8a6d0ee6112c0f080270ae62bf475183ab0a26378c621832b1a2a028405886c50ce2191468e80250f9a337455486170d0a2ab443a805312c611c4295852f014a206c7208d2b0ca2012c5f48d33060217bc62c816b18ce11ac6f682530c221b6c6668df90ca62fb464181b90fca0c640d780fb1c8a38dc022873080b30afc3c6402f9562009c0128aa90066290419d858712b9009e55980fd01f2009c22b801d08b21bcc55640279bc6345462186c51a3a2aa40198ab1155a009455a8513003a03f408d80a51a5634cc23880f900960c046338ded0c2e1f341c78cdd059a05ac718832b014202c433886450ca217bc20b8e4107760d1422b80bf1bf22d34013806707ea109c1a38e01005e1be403c854b04722bea017c4451d46144c76a83710a7e2bec03f8079063e1394608802f1c6a0a7c06040279bc6345462186c51a3a0cac0588671155200cc5588aad004a2ad4289801d075603f408d80a50ca237e45a68e31014219142f784171a5634cc1dd8a6d01f2112c0f087cd19ba3904297834508e2111475180bf0c2e05ac166838f0602019c36c821f18ce0d1c0ee82811bda2034700802707020a7c08787e515f60c6403f8059035d030672287e501f609b2025c34508ae030437c837107760d1422b8459017e0eac2898aa90182031415784e50206012c016853f029231fc57d411b803a2ad407e80f9155200940198aad1562315422581e10f9a185c19d89630b0e0db44ae8acb02d60e3c10f8ba103be280435288a7188103f607e80248223258c4928ab1128e17c430b851906821fdc438891b0b7503f655480331562014e55786d30676014a07ccab3156a03e400e898f00661dcc4bb8a6d155a2aa4012861715620d140a382810f9a0784565816b071e087a07ccab5003a1dcc0128aaf0e8614d200ec025155a2ac45548947003a03f455a870901f103f64a3862501fa144c459888f0e1219ea07eca8511161c52052c5870c4a1b4c19d89a90a8a098457d80831306086c37183270536046a029caaf0b0e085a027cde315621e141948140803b2ab40cd829b155200943128ab1128e00cc01a8663058603f4027838f067605ac0528aad03360a6c0128ab101fa1d3c559831b1d4600cc55480350cc60b0c312804f071e05ac36c8de318860cac68a80a1016200ac5c3864519ba0b3419d89630b0e014c4a38513003a304c0ae85ef0222066c331829b000a202463080db0d7e29b411981dd0369044610f86c90222390455882c30c4a066c027838f0536007418f8963056a0b042c38ed509823ad44a38e631bc61edc3d981e9130a2b842f6846f042237e47188afb12de2d3420b82cf1846138c303814082230eb424d86f10b26034c44689090d7208cc140832715f62d6c3cd808304822aa2052cab510ea29143db87b308de0e4437181e9014a1e4c0e78169168503f60cd80350cc60b0c5548625128e00cc55780fd155e066c01a866305862aa431280330a26044416286f5071e258c2c88aaf14d61c3c33686d306762c4a07ecab50b8a03f416286f5124a03e4522839109a212743db81e881fb00cc55a87fb1552251c43a869f15662abc2e280bd0b9e29ac2c3862502221b4c3818527024a2a3446c81c7155e1b4c54187b301fa18040ca8104838f0eb4196849d117219ba0caca010901044655780330b0e2aa43368703022206545578a6b1552251c01987a30f661c8c0f48afb13721a920cac3ad042612740f441118066161c3368703155e1b4c5598a6b155218944a380fd075a084c24e897b05b604dc0f08797043e020c2c589fb09ed03f62c3866d0e062abc3698a6b03362aa431289470f461ecc09b80fd0db2087c12a87f703c222bc1e086e281fb2aa42c589fb0b85014e0128ab112fd013e14d80350b1d00ae554868518b2310c68e804f0d410096621832b1a2a02846f18d55074e2ab414d8ab1006602c45548cad1642066c62c8685199a0c244c88671183617bc14a8ded0c221b6c0128ab51c5e1fec4a887850056067c0e3811103b2095c02989d716e6320c71a81950e9a0fec21082ff193a21342508467016a152437180fd19250766556802b033e2c846568aa9004a2ac41fb82c300662ad430d816b067a2ad41fc8875193a13e20e3c24f15650446556829b006600945548ab1156a21e40888083148225443fd8b4f0056067c6568b210c36066c1fb8ab312ee201c161891f0b5205ac36c402b9aaa310c1958d150162333418486711836378c5568cad18b22aa43428991052a00947178785156200cc55a80a1074e17bc6f686110db6066c14d8e63038e2ac455a87fb03360a6c26f887914822acc0418b37167600ac590861b07ee0b0c656816b0679071e0e3825700a62dcc6418e35062e06520e3cde31c5e1e146f68ab1156a38bc59083f7058632b40cd83171cc6186c2b9838f1bf20ae413f41958ae609fa015c97713ae1ea42ec891f02d2139a012c033155a0da4012819f0ee6263c53682d507ee0b0c0198977195a2aa4590861b156205ac0f0838f043d0096559802504ae35546218d15155a0a6c6568c5915521a14666899100a62dcc1b4803316763a8c0158e63065602846f183a701620c243388c1b0bde0a546f686110db63b54720823c80a7037437687fd032a34a2012caad1676) (ReplayFast.packedGroup 6 0x5ac4b1894701462a0453d8a650be21a241c589490cea25dc36c8a170b322ad451b88a713ee010423d81bf02d2011c50082eb1062030430040418be22994445856706b61b4428c86a504220102060c6f704cd02d600e8ab901162aa4558870081172acc027829b0336295c16e83fb07ea032c0668aa90c360a3c1618033003a2ae455883bf01d625dc445838f02d6258c53086d903c2253c10f880d17420a041bb8a0114062d6c2d08117114e0e741878333117629ec5174051803e00644e781c50a3629d457d816114e101366f185df1bda014423e825710422dcc02683ec80a3034471a89d9085d013e5598aad003a2ae455483c3003a2ae44458aa91562251c02781970f1e111c02880a312260b72028cab1003a2ae407b804f1552251c06480f914f62a0447280c1016a33346aa8de318860cac0bd86c50b7a0b2c1d38c590d0a16345c38c1b0bde33740cd878f0fce031475a8ed514c2222c028804f0f1e111c0cb891305b90146731867b1bf20d2c4128493169a114c5688bad0d9e0d7471881cb1662290c20b805103de3a9417d83ed0be2179c71a8d2b011618dc5f48b4881f32ae447281f481ef2aa430c40c988861e3a060c01d15722abc399853480a3378c5588c431552308c2668050816b1e3c0cb84470f4d014619583090b7a01445c38c1b0f0a308c23a8798811734ac6218c5900a2032203cc0511a65013e55b801d157225dc5598ab1003a022c5548ab1156e2ab403c8619003a2ae4521804f0fce258c05a8aad0336093c22782dc816b131c2c38a6106ba2d24568859f0985022e55c888b1552251c55b8a430cf6028c4128ad114c20d7203cc01d156e2abc032cab914861572017cea3156e38dc0138e4514260e544d787a5005d012e06f804a809f2d8c556404b8e66030200ec01d155a2cec55940458e5a1dec365816e803b2aa400e804b008a2ac455b8b51077a0cec05a404b803a2ac4025804f155a066c263831b1565013e556819b009e0c6c559404f808a012c50f8a23144a00745588aa900ca013c55940658c322aa45598ab70cf61f9c1a5808b043e1f740f0404f809e01145b18aa9156200740258ab7143e288c47c81e10a32251c4b189290fce0bec03c86670985013e00e8c3e80972ab46568321003a2ac4554868518b235546f18c4306562adc75183791c8203e406780fd19ba1b143018ab301ee16f45c38d2b05c6306c69985ef1daa013c558801d15522adc0258378809f398c1398ded009e184436d823d1c6221d45f2884111b6333403240fd81f20a6c47a404f89823ad46f18ded0c221b6c6fc804e81ef258c5548619133603dc0a1859f0dc503e661f801c81ef258c5548619128e1f440a18a6b191e078437e8c0700f10316554842b0ba22aa4762831508ba11841ab4045808a2aca033ca6b0da61f240bf4045955a2aa4558804512a200742eb88750c321f9c59d819b156e29543fd8769145501965f482f4808b03140228aa91562019c00e861900c903160628ab681172aa44a3808b0cfa124c1d186bb107e20ec51640c18da61f441374065928e1224521888b00ca2b443904045808a2adc222878f1559011655480c100ce2ac40228619156a033c4a38e631c621d747208aad06423a8c6fc8ed51aaa130475a8de318860cac07b8ab11552007455688270696066c30c899b09262424508829b14ae0a3c21d82c30e0a323a07bcd2b01ee0af447e40f78d8a12a41718c1b0bde105c0278cad0c0603266998272808b2ad40608ab100ce00741de8aa90c4a1efc5568947075a084c1a587370b962234022871107962f5c41c857f106a232446388b90db2066c2a381dd043e104456486c915e103161908aac81832ac4557801d0182209c412872f0a6903065548ab100ce251c30c875c817b009c509406780ce2adc59d8aac80cf2ac400e806715520f0c3af873b030d019e03380bd068a2ad41d58aad014a10b40cd8bb906e201fc1ff842707fa032c06684e50ee901fe56184e300fd02f655a8aa91562007457e8ab70c4a03dc19d80b58b0e26143528b3f0f590296282852b09f901fe20382a30a1101e6554885f1789019e00e8c3e8097067c3b940459552172c1c4402f8d4623b2013cc6306bd00967208346803b009400e8aad11f22aca012cab3005e0094557801d155a1ec422b871f0de500960138025005e2ab40c9801d068a13541f28b5b0f62112c5548033008a29ac2e287cb15621fec2c385490d4a04444d483db18ed011626a83450b4e258c54d402f804e15cc0228e2f1bc6310c1958d15014202c436286710c8a34740128cdd005e2aa4558895100661fec30b86851daa007455680bd0b9e21d4029833b06da1a7c238804b088a3a8c7208067155200cc5588acb00a5019e62c80670b0e21d42e28a6b13520d04352870303d1019e69586511a660c042f78c67082e37b43c286530fca333418c841b01f6391471a8c15019233bc6788be90e561c94212404b804a2ac4554833b0066009c43a80450f9a00bc00e834512a2185c55681470e82012c554803315620094029801d15962ab2025c16b00ce29b41be84ff0a4e012a033c7fb12a221d434f87cd12c602f41b68617007e05ac19d85cf068a207c14086c90dc62bac2f6846f0b9a310440685331292136442d85a10e3a2634091826707e621b41ba404b839e)))) (q (q (ReplayFast.packedGroup 6 0x2a146aa804919ba30fc5568339015a316430a8123074e333464680f912c602dc31a80b3032a290c5408a7b16f6066c5588e63098229842c3897715661f4c1df82871d460b0c0328aad033601e45428195148630fc4bb8a610fa60a1c1618339016602dc0568ab3077e18d45408a7b16f6212448f811b12c601f44bb8a6112c6290c55888e7007e167443087271542253c33988bb0d1e1a343ab826880cb019405c81491a56241439d8ad10722306c0c4859f1c6217bc6228df909b608fc09e8b4d09c22a841398c2302d2208c05e8eb5146a05d40df407d8bce02aa03ccc3f155a06545588ab9041a26645598963014e2d443d587b3006a0ef40da80ef0076139403c812f02e101e60248ab1032a30fc0678aad1572266405387b3036a3114150820d03362acc01a8293056a0b043d58b511c820c6c7518cdd18b2185409180f909823ad40e48ccd1bc6398c2088355123e12bc2958247048a08cc0e584b109c634ac4828e31190a064c03e864500f2304c092412f8bce14b201dc9630496064401d86a481df258c150824900620d2435280ef008617b42d0812e83b306341c84125863a04920dac3bd0676165a053cab1032a2ab461f8e411572066c02480cf13322acc18d8ea319ba316430a8123199a323407c84c11d6a07241068de31cc6355419c8589050e0e9c31a80b705860b04183841106aa247c257852b048e091411984b109c634ac4828193183601f40538165071e38c46228125027a09ca053ce410982378c73181cb182638c40da407d80fa0f7c05341cb92c62ac449e87fb10ea0d3454540cf95720834067414f956a24f452a87630baa2204486891d09de2ae409c814f13320f120e3c445019106be5588ab50ff629540d783210d7607320e2cab1156a24f45a787fb14aa06bc4c082a681ab3ad426080d4833f08043d98516829b258c557814d0116067a0dfc4cf126106e653282f082e326140b841b58eca04920b8c1710d4906be5588ab50d3a13e449e87fb04e1067e5578953094a0bc20b2ca55127a1fec278413b8276066c3d982030f122aca09dc16f1565029e09d80a682871b140b241258bde050a075c82301d61e7c092419595662adc0ca8ab7187e2a140b78aac832b2ae459d8aac8327181c3c581d6831319ec1e1849282df0a840cd878f032e10cc22384ea82cb311433d4049809205944028aae822f284c2ab811680932ac40b28aaf034e0fac55c804902dd05961f58ab90e66059455a8a4711021ac43e78ab708962ab43c78ab282f718d45c2416f857a0a74302847b0c6a25ca0b2c16f02f6059455b417b956601240bd816e82ff2ae44b9862f02fd061e412887282ff2ae444589730c560d620bdc4d5034e1f7c21c82090416160a0b7cab3155e0fac0328ab71572298c0d384d508720d0c1a4816e827b316413a813c82df0fac55c8aaf0e66069c024829d0102148c3ff828f15220b0c224815f17be08b436a830c82cb0fac55c8a43111602e40fc830e81732ae45218032816b2ae453280b4809f2d3405c882301ee02f42ab8019042a013c08b415d8536066c1cb83f6817b037c2ab8bf9017a045a0a4cab90e7a224c2cc41438bee1e1409241418536066c52b4137920e10ca08bcb6f071a044408b84a6824b1f9406a400b8bb6002a091c5c9001503e608585c8804f1f94013857301f100264b0800881a315cc068411b82aa07da03cc32b0d8a16f44828d2b062601e43de8265081903e67188bf881ab284c1928665021e035464d40df9c8203e2060cab501ba037c4a080c081ab2dbc088826a8097035402540e181b203840c4410b8c2a154c08541179d9a0ab2088cecd0931043e76a827c82073b5415940fd86de0d1a07cc613068d03de20b834681d7184c32940d18c261952066cc03170d032e22584a081931e3c55940678e5a019a022ca6b008903162678280809f013c50940c189962ad205acab90e661962050c15b037d022e2cf814280a309745564033957225dc313402f955e29ac09b84d709aa043440986d904a9007600e820103e214d2012cab9005e165200ec025003a2ae402880330e722adc2028ab30f1e2ab2028cab11552009400e833b15722a144458963163a20941d281da809f0a7c3f2404d899e110c0a34041957229844bb8a4110f21062012c025155900be5bf84fa80572ad45208164804b2acc045819b009e0a6c019801d15722ac4554888b016a197c1fb8a570c360b0c0b5838f0cf60d2c01283c7087225dc1408a61018900966f18ab11552022c00e8ab91116066c027829b016a197c30d8df91aaa310c1958d150162295c0158b8718362d3405083a70bde19ec1a583f705860e3c0b58ed51cc600cc7518041155e34ac2388d3306021aa40688ded041e09dc4bb8a610db20134751808b1cc635546f18c430656013c68a80a1074e02c414d819b003a2ae405a8a5700562e1c60d85ef15622aa4445865f0c3637e45a68041155e11c46958d330d52083c6f6830101a209dc0198947014619ec412834b16e60fdc161838f02d61b6406080250aae0b045dc8ed511d612f402887311c8200ba026ceb503c2013410f8e31050229043fd8b5b0b5103160f0821e81832ae44bb8ab509be290450b843f15410106558801d1572222c0458aa9009e0a6c0cd80b514ae19ec41280330cbe186c1fb82c3071e) (q (ReplayFast.packedGroup 6 0x2563648aad156a13b40cd8c9d06d625043a08ba112f6127c0ea812b066a324c371406986e2128c5ad84bd0b5e05a416c80e50c3e01a2049caad0336024c04a82f7156502561da83b707662ad4007801d0792185c0cd80bb0cc6016c1b586c9012a0dac276844b088a23ec5d0886509ae280c50085a116b61e743d4868305d102563a08ba1044a2ac40ea895102561b8c2f68a9d0b9a033c0cf84dd0ab611fc2d2836d02e5024e1db8aad003a2ad4276800f0792185c0cd80bb00b60cf42df852706d600bc23585ab11f621942d0879d0c86192426e4065955a0354071880680b70b0c3e68364805f2ad443a80c0801f007400783451565003e55681e703fe031c35382c7033608a40078065001207fc0078aad0336031c11486a7058e0f240178ab715962abc0f383fd080621dc55a860f00b6116422b850709fa024c4f78ab300ea17aa032caab06e22aca02dc4a105fe141c27140598a16103c152402f9562003c0ff8445084200bc00481ff053a2ab402e8167173500be556800f001207fc2228421053a16c425b8807156a0d8c43c8956801f0ecc1da8907001e0bdc559400f801e0d14559400f956600245f38aaf018e1fac162863f0cda025416183ab156a0ed41db83b3156224f40078a6b0da61164564810d0e0601740d987e8801f003c06e805d15622abc535866d0da60eac55a83b507661fec36c845901f22b24112811f162625e4377818f005d003e5578a6b0da62ad400481ff053a0cf40078ab70ff6137422d80830266149c111821f0ff21b6402d81bd15922712007c00f155e00240ff829d0a1e057c07d84b5010624043c9805900c9025619f8ab3183e2ab2034c06901260254561412595722994348412395720fc41874121899e114208bc117035607ec5448ab9156a2904126829d051218d40198ab102372ad41c8812109bd045e0208ab480bf017c5c841058402149c1ae40ff946a06fa07dc7ff1296086207cca29123d03c64a380f080c72ab40b0819b0a460c14031822081df2ac40cd8847109a2ad449e80de81d707ec57f40df956e2ac43fd818a81ab2ab425b82ec816b1e146f140a5956e2a8407489e480ff2ad420481b680f302041588521044d012e55b8ea31042012a024c3190091013607d8e411c89012633280fb0091012e332804996de043c088826b1935011614c8bce80130294369800914d601243bd8aad03360dec022404980962ae40048ab3068a012461f893f155a066c1b88b3b023a2adc03f8ab509da01e2025c00915660d14052873300962ab445688e5016a2cec0cb84b3009902d6052819b001202ec150828b1566239444587330da60d1455b80b5133218e40828ab5156203d449e891f06fe1d541a8404d819a2ad2025c0091566222c0528a6b00921b4c1a287d1187e012c02680d5155a066c59d88e5023a114c0dd87b717e1035602680a50092012c61f87d10012222c3998a6b0da62adc5218977122e233c10f859d155a047431887b713f61e72026c0a500122acc445834501aa013455640d5956e03fc05a88f91559033e10087af1849029602480d5155e2ab45598b3b019e00240cd834506e22adc03f8ab509da083403ccab5031a2adc52a8ab1077a161c3188875127a059403c84930e0607942c284d702da108a03fc009068a083415080bb03360a4c16082b5075621dc3e08427014a01fa06ac0cf15662ab455c88e50e72193a052c0a51571033e0048aaf01760ce455640cd866204fa064c68705dd02ae5a68823015502e60a9808d113502ae720879f004e037c08b407d8bda1a92033c5f703d60352032c5e90bb900ee2608110801301945588009156a00ec245406580122ad443a803b156230fc55680650671002600480670e7201f42028aad0f822adc3c78ab280fb019c00487c1156e2acc59d8aac80cf2ac401d817f001200ec5588067155a0ce403bc63512e5019e004803b155e1ccc3af8ab7088a0324556400995720024106807d00762ac4033840b111e126a033c07d006a00ec5588ab70b0e0ef44ac8aad0542126c4b185930b3e223443588270dde1abc13d400980fa2ae401d8ab10012071c5564009955e29ac39685550da6002433687c903822adc2c381a3077a1c0c24986a512b231ac3ae85850ea61d4449d806700ee1fdc4fb81cc814f0d2c170407d95722ac401d8c3f155a0ce40cd8635016e0c1c4b182370afd019631a8970807730fc55681951562019403e8065155a30fc558803b150a131c0b78ab280fb2ad434e813b098e21d43fd893d14aa066c55c820d014601e62c380790fdd00ee0248cdd199a0b4c03287fd0476048c2e4819510422ab40cd8c3f0542378c5588e631572033c106899903923ad47208c59156637e4646831b019a3a8c322807d16a21eac3d98035008a0ef40da82931a561ef40ec803b01de31141608e3109ca1044257852b096232140c9812480fb2ae40cd831b1d46033c75a81c9041a355419c8589050e306c05980b7058217bc5a684e5082212bc29582470962273c3b2819301d5019661f8aad032a2ac40328ab514aa24f43fd8875027606c40d4807d00ca2ad443a8ab1127a06545568c3f029e1a740cd820d035e028c03c407d95722a1453d8a81038a0ce44fb817b0ac612ec41f88330d1a0d4a03ccab30d4a247c12683bd08ae0e6a032cde300f2) (ReplayFast.packedGroup 6 0x2ad45208b7b00022abc53280570896115c038835d15b60e2c0cd8ab1156a29043fd84f9169e209c0c180230945015e557805700b22adc0058ab51482066c5bd8a8114f62134558893d0ff62d3c4bb80ef0b52244449186d9091a167442c4057950a299402c8ab700162ad45bd80ad195a067c3bf400b80be2a1400482a10336002c0ff8c5f0a2632241d78a27009e140a005c05f028e066c250805b1cc601647518ab700162aca027c2330a69002e5428017002a378c24780091a2a0a840cd8d5516f6004407f828309a63ad466e8e41098225dc00585db12c6298406283a700c2316430a8671183617bc0278201009200bc6fc864b040200240408d1505423554238896f1772273c05586a90faa34ac3b385f4809f2a146aa80091a2a002c1d385db0ce2306c2f7806118b229842608eb50962123c04082a116f62a0453d877f006614d47188527146e07c402b83f7044e098c11a8135199a37e46468765009d01860cd80ad0522067c29a405f80022a1402c8ab700b6112c22b8071010e004400a8a351566017c0328aaf14ca066c1b8848f16f60184056814106222004163819f020a2b0c358806707a50186000805900b6112c22b8071010e004400a8a351566017c55880610d562dec0008aaf01460e2c29a40618002016402d844b08ae01c40438011002a28d4559805f155e2adc532819b054201841ae8201071601242cf843a80cf0fa40d24065950a2abc532819b05421054030835d04020e2c0248a57155e167c21d405f950a066c1b88ab709823ad45588e63091e00240408d1505423a8c6aa8b7b08e22f9c5e584c90866015c62c89a5082a18542ed806114c219c415b835d183637e41cf805f104e0e2c69587d50d52378c055405f92c6105404082a10cfe05ec49e83d704f20f740488b930439016e542819b16f602ec54c876d1252067c55782c314ca2acc5578409002e004419880bb07fa17c42804059888e211a02bc96f03e2075c1fb4055801a005415d4053955a0b7c223878e809b1e7c75a84c10179012e31a86310511012631a87b90511011e55a8e2f0ae6019a01bc2c30f960a1a017c2c30f9a0a1a015c6350c6217f2014c3d5005201540444005803a00240ff829d017600bc0028ab50756144c2048c8901020d3c16b807f00ae0c8a002c005156623e4556400f955e17c4029852d070d00165598345003a07fc05d805b085a2ab40cd8045156200ac6fc8de3003a002468a800f18b2154c058805b100a1854338847119ba333464680050ffa1ddc2068b4d059619141cf8049156e275c5588ab3068a2ab40348e2f03fe02ec0cd8045085a3ad4751802f188a0a7472085730bee00dc0248ab7000a275c00e8aad09da066c559805b085a0d1400481ff053a026404b809b0a0e14ac43f8add008e112c0628b5b0b5d011e07c80470bf500de03289a5028a308c0b187e510460c645fc804d009613a45208977014900ae02f809d09c601641b88ac2800b2ac449e8049156e0074004805b15660d14556806909da00dc0ff80bb067a21d40d88be508d600ac2e08527043e29b42d580830d32001427e83d1043a036c47d4065955a066c1a2801d09c601641b88ac280bf141c295850301ea13f202dcaaf001e007402d85f112c614b41e48aac80b7258c55786d314d62a6c405859b07922ab2029caaf0be214b42cd404995660d14556819b021100de00e8037100a2abc179800f0de900de00e80091a2a003c62c8553016200bc62280d701b230e43628671042a0b2c66e88170abe1ddc18582e500a6067431f8aad199a01743d787b702c60a1401b868b05ae2ad47178de30f0a1784720857301fa1f945598df904be15cc47c831b1d6a3a8c2608811009100de029801d033a18fc3da800f0b3a00dc3ce4053955a167401b8129003a0f244b1800f0b3a00dc08c86310ce500de00e80bb00b500be017801d0176003c02d816b0c2e0f24556402f803a002402e801d155a0f240178065156601a40298ab0805f00bc1a28ab2805f024c042802f001e007455683c90c2e2ad427681ff193a250402f821f006e25ec04a4069803a02ec1d58877084e002405f819b0cc607fc14e83b906e2075a032c345156500de55a801d001207fc64e8aad053a066c032803680bf2ad42e980cf027214e201bc84d158d00be0428093155a007455a84ed00120a740ff819b00ca003c1e486170176016c225845708b200dc0428093156a0074004829d03fe2ab40cd80650176198c2938a4109fa00bc36986cf155e08cc41789ef09ca0cf404182491282125a017c52706d611342258ab509da017c01786d880bf29b44e584d700d22aca01bc037068a2aca01bc941018e086403a806f0be6033c10f8005158e0cdc0608aed02d200dc0e1822b00be1b5a067c67d1006243c1e240c7956a2ab41e4886500621684060821f0a3e243c40140c1958e0cdc57682c8812b2ad430b833d039e14e419a8643098902160498aad003a2ad42768009053a07fc0cd80650176198c1e480dd010a066c17b8ab2810b275c36480950896115c22c80850a4e290427e8a6d12ea2acc26b834500d1021636489d7003a002414e81ff155a066c03280bb0cc60f24007805b0f521764576816903020b243eb80e301ce2ac410c808513f201bc43d85f3155e177452e8a690df625ac559834507f9))) (q (q (ReplayFast.packedGroup 6 0x44c25a801b02f1003e002800f16a200746f18ab100ba00d43d9802718b22ab40cd86630076003c3d98535003a01cc0b4808303fe0a746448aad0a2a00d40cd800f0cc6009c4b187ab0f662ac402e82310466081c0388ab30b060924018802d0b0e1c6c2d0807e80772ad443a893d08e6028c5598df906960c840538045007614d401e8d2b04861bd4492843b01c2151405783850b421c6c352824b0086086201ec0050106345462c855301620b2c3388645007a19342388ea300ba398c3ea840d169a39040234027803a009c4cc8aac804f003c3d98534801f2ab40028083004e2ad4289801d0102021c02f8aaf006a066c33185151562258c24d8889111a08dc5358457001e2acc08a805680bf00d4002819b0cc607fc558823300bd009e0028ab10915007e01380c30fc9006604089a51346007c00c80788167066c54840458686001a01ece0f1c1a07fc041819b0cc600f402282c10a0e142c1cc403b999a09d2005c36705ce00ec005407b83e223d2010c221161e08aa00dc0210036159c2ee820100f500f600f80190079016e02d8ab48153002c4108110814b38c472080f6812f2abc695847881170a74045400384a2000c2b440338b6202041558201090a00cc012407984b601e4154405580260152005c00b012e040a031c00900c5027e5728ab880ef02ec03b8ab8808b07c4022409b817605ea049c1b915710146004805080b7016c00e408b801203aa043c00913e10176004805c80e7002440c406d801234542ed40418ce20adc1c94039813e2acc00e8039076602641d48ab500da2ab404d8093040216643bf8527034100e601c84d7010e01cc0a38aac8073021c1d48ab5013e0ecc0398ab300822adc01c853d0da60dcc2a287cb013201b40868719155a2ac40c284b708d6022c49e81508017002c64d409f876e124204ec9071511026e0cd8c248013002400e400b852e002c13540478016011a04cca651571025e005810e812b05f455c409391ca2ae2048c0e91571023627a8ab881170c0c55c408997aa2ae2042c97f157101d64b98ab880e3002c35f406987162ae2030c00b0bf5012e3a28ab8806f1d1c55c402b947a2ae2014ca811571005653d8ab88017002c0308015155e1d0c532888b0095005601481a703fe01840058aaf14ca17c44458963002a289c00e80370056262200ac963111600a400e800503fe00ac4958ab306960052030c01d088200a202bc61d015217ac6068190805300a400e800900b9012e3188068805300740418aad0536066c0ff800b155e01d40028083155a0a6c0cd81ff00162abc53285151116012c002888b01020a6c041834f03fe322428985150336002c056814104520184353865f0c620b1c558857f156618741978085089a01c42348029014e24e2014c05709c622a42b783ef0052249a042c96112b6222c5578a6512ee15342aa894d118e1e1c51e820480971f44025808512c617c4548898901162fd203acab510f229044bb860f18be212455882c301d2137c27c893d0ff60e845598807029612bc48f80df0e2e16a41a584930db21d040ab4057825a03ca01fcaaf0fa2258c2f8836110e6022c47b400b803a002c0cd8aac80172ac4002829d03fe012c5f3888b12fe015c143828914f62a0450c8a23144e00bc55980b7016613942578aed00160a74002808303fe093401f88190b6a2ad4117839100ea08aa005c2190b06002c55640758bda084201fc96302d2057c0e985ad156e275c4e889d3007e032403a408592fe2ac2041c009003901fe3148ad5043501c6559807106961f74556407592c60232038c96310f2001455881ff00e224f425f89330c6a145c556407197162aa2037c28d050e06ac2754069955e04c41a04067853a04da032c065000a2ae400e811d155e066c05d8bd50a690196558801d017600740028ab900ca01a455b806711c6193c0cd84b70195019e0028ab900ce2ad42f6809f090d01a6002806f000a2ae44bb801d01d2019c20489cd00fa1bbc034406f80822ad2034c5ed139a1a9424980ed1121019e0028ab900ce1d2c3a48069156a121c558406980ce00740028ab911c62adc03489630a5a0e942c38ab080cf001455c888b150a066c559806f00ce001400e81f1001216c40ed8ab680df2ad42188a41156e080c3c4406780d218c40028ab9155e019c53286c7029a1902034c06915962aba034c0051572222c542806510de049455b84b70336032a033c74314ca19ba032c345156501860568be717aa2aba019c0331571017e069849a809f07fc0278ab880b702040048aad05362adc33b852301d62c1c2f24057809625ca027c20103e200cc0124049946e2ae2019ca65155d008e4458ab8802b13540d3846d093e115c5484007802200540058ab909ca005c0cd8511156a007402c8147109a015c0048011002a2ae42728017156e07fc0ae8ab10a222ad414d8005000221d4051802300da001a011cab510ea2adc3fd82f9193a0734474815902d2013c115400b803a2a1402c819b16f62a0453d82a100162ad40118a9917ce07c4024802f00ae016c22b8ab1156e2d3c55a8ab70ff629044b180330236298401f852480b7002c55a80570336008c5f381f1054200bc0248059156e29045bd8a8114f6213455887fb169e25dc07785a9122200fa02bc93d1561008e02c8ab70016) (ReplayFast.packedGroup 5 0xc0568023155e01e45568005033e002c0238ab6800b2ac449e80048017007402b8aad05be066c25b8007088e009a002c0230bfe0124035818680070074056829d156a02045588037024e03c4001801d00ae02b4008800d00162ab42f58ab28007015c00d801d000602b40028aac80371ffc0a08aac8017007414e81fb03560a22002cab500462abc03c819b0cee017400380248007016c00e8ab1006e01141a58e411bc638c455a80ad0046002468a829d155e01e402a805f009e00946aa828d00da0b0c1628003068a2aca001ce6302861d7449a8177156637e4020896112b6306c41180b50bc2007c00d8a13064a1fa402181070202001475a804b025200ec015871d000601440054005803a208c00f8a13064a008c0048033000a2ab202acaad003a015c0cd814100aa07ec01c8ab2808b0d2c01180091a2a34a455780571aaa01141a28ab2808b050c3ea86a904b201ca01cc01d008a17aa01bc01d156a02040118087006e07ec0458ab700fa2ab201bcab1010e00e40118aaf00f200dc0308087010608640448aac806f2adc012803d006e124c3f480708113007455a80230012001433b4083803a2ad4004852303fa153c5564061803a2acc30e8aac8073007455a8023155e01e4204808903f607f40278061156e07b417e83cf07b20f741f1808f00720cc423b8907095a015c0414089803a02b414e8057010a0a240d680891565020e0cc8083175d021e043805702822ab2044c01d156a0d140664087810e2ab400e861d1565021e0fe81fb010e160c55940878ffe001c5564085803a004c00b81fb0139020e00e80ad058e0f32005cea30015015e556806500ae2ac2019cea3156e390400f8a1300162dbc001866b015100c600e803105a100160028032807f001401f8ab8809b00140264077800a01da03fc005022d01f6002812280f3001404c4075800a02aa039c005012501c6002809e804b0014012406b800a0252034c00501210186002808c80bf00142c0405d800a022202bc0050109012e00285788093001403a4047800a1dfa021c00500d1008e0028022807b00140254037800a00da01dc005009100ae002802a805300140144015800a005201ac00516f62ae2018c00503e500b600284fa804f01ac4154021927a026a00fce41003d006e06880a4800b0014558400f8172054c2d14005955a003c00e829d03fe0174002808307ee2acc0a0819b1642015431a80b712c6139411b80f90afe011410c824d0a2a2efc0ad8ab503a224f43fd809b0146161c03e8b3b0696029c24f84d30036149c4748159004208bc29a401b810607fc5df86d502b60b0c14e85ab00c2)) (q (ReplayFast.packedGroup 4 0x19c460d803503e22ac46f18b4d00020d2c1a1834500de398c0038005001a2adc7518aad0a2e02cc0088155104601340108e30801b0074001829d03e2001c0048081171a2ab2003c003003a2ac455a893d00ae002c000834b006a026c19c8aac800300740068ab7001e003455b8ea31bc600040038aac801f01fc0038aac8003000c00e80570012002c01889631a2a0a7403d8cdd0bb631640858d55008237e455986711836005401481f1049a004c00b808503560484008800100de398c0178eb5000a003c03a4011803a000c02b829d001607c400b806f001200c462c807b19ba042c68a8d55012e0284556400780060074005805703e2001a006caad00060074559805703e2066c02c81970735001e00380b28003000c00e80570c6a21cc00080668017000c00e8ab100ae07c403b82dd1559001600e8003053a00240f883b905820ad400c8521139d000e0018aaf0a6a00f4011803e80072ab400e8057015a145c55981fd155e01e401180030a4e080401681fb00722ab2001c01d00062adc5598057015a014a001c01d000601a45584003803a0014001802300120a7455780790fda08040234005803a000c14e8009156a02043f68023000a2adc02781fd03f62acc01c8aac800b0074001829d156a02040314003800601945564003803a) (ReplayFast.packedGroup 1 0x6007402b80091a2a0a74005807b19ba176c0188c59021635540208df91566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x48008804000000090008000000004000800004010000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x48008804000000090008000000004000800004010000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x48008804000000090008000000004000800004010000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 76, 86, 107, 122, 159, 172, 175, 206, 215, 219, 231, 234] 0x48008804000000090008000000004000800004010000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 53 ≠ false
    have hv : Q7.OrbitH7.ext p d 53 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

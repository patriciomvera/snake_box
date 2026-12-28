import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce35c648c7)) (.fork (leaf 0xbe16c2781f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x19222424809)) (.fork (leaf 0x1d22a453889) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17a2844e81d) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xea1cc32835) (leaf 0x114621440))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x17e2ec5b8b3)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1a23346288d)) (.fork (leaf 0xe61ac31843) (leaf 0x124818))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1e23bc758cf)) (.fork (leaf 0x16a2744a893) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba36c6689d)) (.fork (leaf 0xf61d439853) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xbe15c27847)) (.fork (leaf 0x1762dc59833) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b635469893)) (.fork (leaf 0xe21a432829) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023fc778bf)) (.fork (leaf 0x14227c4e891) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1d239c638a7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x11b806)) (leaf 0x1fa2f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c32863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1e23b4758e5)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x103e00260))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x14227c1081f)) (.fork (leaf 0x17a2b44682d) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234467891)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1dc33857) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0xda1a432845) (leaf 0x12681c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc69873)) (.fork (leaf 0x16e27c4b817) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x134838))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1ea35462895)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x109147) (leaf 0x6a054)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x12622c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xc05792f0)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 4 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2781f) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1d632c5586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1f23646a899)) (.fork (leaf 0xfe1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a233c668c9)) (.fork (leaf 0x1ce1a433847) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d639c71863)) (.fork (leaf 0xf21dc33857) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1da3ac668cb)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xea1b432863) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023c4778e9)) (.fork (leaf 0x13e2644b893) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xee1cc31833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e635c69893)) (.fork (leaf 0x102169) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x7)) (.fork (leaf 0x1422744c821) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de39c53867)) (.fork (leaf 0x102a03) (leaf 0x126645274))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xbc5712e0)) (leaf 0x37c3f8600bf16c2b84f03e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 3 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431843) (leaf 0x123816))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14224446889) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10a16f) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x620bc1682b)) (.fork (leaf 0x1762d459893) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234466851)) (.fork (leaf 0xf21a433865) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ea39462865)) (.fork (leaf 0x1021e43b869) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xb355f2bc)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c4784f)) (.fork (leaf 0xda19422825) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x2023846f8d1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba3544e895)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b435865) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x19224444809) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xc3d802fe)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 5 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1be17c2b84f) (leaf 0x120890))) (.fork (.fork (leaf 0x7a0e41a833) (leaf 0x1de3ac5586b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3582f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xda1341680d)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xee1bc34867) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ea1d432835) (leaf 0x115623444))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1ea3946a8c5)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1a23344684d)) (.fork (leaf 0x107163) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1aa2744c895) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ba3546689d)) (.fork (leaf 0xf61dc39863) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x2023f460881)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xfe1ec3985b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xb956b236)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 30] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 2 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c619c32863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11518f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1de1bc2782f) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xea1941a825)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233464851)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1be27c4b88f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x138840))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be3446788f)) (.fork (leaf 0x1ca1a432845) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1e638c69873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1e61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xe214427811) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61ec3584b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xd212423809) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c72869)) (.fork (leaf 0x18624c41803) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11e88c)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c851) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10f18d) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1101d9)) (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x1ce19c31827) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ca1d432863) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x16e27c4b893) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61cc31853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2dc53897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ea35469895)) (.fork (leaf 0x1d61ec3686b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x5702e)) (.fork (leaf 0x1822844e821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x11d80a)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d636c6588b)) (.fork (leaf 0xd619c31823) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1a625449883) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1021c434851) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xde14427847) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62d459893) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21a433849) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1021e434859) (leaf 0x1398c2))) (.fork (.fork (leaf 0x104159) (leaf 0xb5563234)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de37c678c7)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c728e3)) (.fork (leaf 0xf21d439865) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be35c4b857)) (.fork (leaf 0xe21b43284d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d239454869)) (.fork (leaf 0x11e23445883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11f88e)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 1 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [99, 111, 119] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfe17c2b84f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac658ab)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1340e80d)) (.fork (leaf 0x1722c454889) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21d432835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ba354668c5)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3446688d)) (.fork (leaf 0x2c43883906a0cc18c21022) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xee19c2b847)) (.fork (leaf 0x1e62dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21a432849) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f89d) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1ce38c53867)) (.fork (leaf 0xfa1ec3585b) (leaf 0x13a844))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xb8569236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 49 [51, 53, 57, 33, 17, 113] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d6334658c3)) (.fork (leaf 0xce19431843) (leaf 0x122894))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1de1bc3382f) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xda19416825)) (.fork (leaf 0x1da2b44682d) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1c2344668c9)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1be2844f81f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1da3a472865)) (.fork (leaf 0xee19c2b837) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ee3cc738e3)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a233c6384f)) (.fork (leaf 0xea1a432825) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x114197) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1e61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2dc4b837) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61ac3184b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x79072)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0x18622c41803) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xc157b2f4)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b232462889)) (.fork (leaf 0x1021842e851) (leaf 0x121812))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1b23544c859)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1d62ec558a3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e2344678cd)) (.fork (leaf 0xee1bc33863) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1de3ac678cb)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ca1b432863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x2023c4768d1)) (.fork (leaf 0x16e27c4c897) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6789f)) (.fork (leaf 0xee1cc29833) (leaf 0x10d613266))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x20238440861)) (.fork (leaf 0x1ee2e45b897) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03806c0900a) (leaf 0x1e636c69893)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x4e01c)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10817b) (leaf 0x13b846))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xbd5732e4)) (leaf 0x2023045f8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 9, 5, 29, 45, 77] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 3 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1d633c6588b)) (.fork (leaf 0xe61ac33863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a228448889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1021c437869) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x720dc1a833)) (.fork (leaf 0x1762d459833) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239c718c7)) (.fork (leaf 0x1021e43a869) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb4561234)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ca1b432825) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x2023846c8a1)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3282d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1d239c64869)) (.fork (leaf 0x19226444809) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xc4d82302)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 5 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xca58d240))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1d638c6586b)) (.fork (leaf 0x19a2744888d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21bc3382f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xde1a433827) (leaf 0x1288a0))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c718c3)) (.fork (leaf 0xf21dc39857) (leaf 0x1368bc))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1a233c668cb)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1da3344684d)) (.fork (leaf 0xea1a432863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x114a27)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1fa3746689d)) (.fork (leaf 0xf61dc39833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2e45a835) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a432829) (leaf 0x12c828))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x5)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1de39c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x125643484))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xba56d236)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [92, 94, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 2 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0xd619431843) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x14224447889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x10116f) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1c234466851)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da39462865)) (.fork (leaf 0x106a0b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xb255d2b8)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3446788f)) (.fork (leaf 0xea1b432845) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1da3345688d)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xb212422809) (leaf 0x640a813024043084)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x13224444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xc357f23c)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 5 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b633c668cb)) (.fork (leaf 0x10218428821) (leaf 0xce595242))) (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19e27c4888f) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1be36c698cb)) (.fork (leaf 0xde1ac2782f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1a233c64851)) (.fork (leaf 0xee19c23827) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x17e2844f88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1d239c728e3)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x1ca19431825) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61ec39863) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf61cc35863)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3646a895)) (.fork (leaf 0x1d61ec3786b) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x5d03a)) (.fork (leaf 0x15629451883) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xbf57723a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 10] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 4 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xe619c31823) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2644a893) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10960b414))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x20230440841)) (.fork (leaf 0x1762dc59893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b6354698c3)) (.fork (leaf 0xf21a433849) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1021e42c839) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xb6565234)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6384f)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17a2844e88d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ce394718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x17a2ec5a8b3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1b43284d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1322240c809)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1da3ac718ab)) (.fork (leaf 0x15623c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xc6d8623e)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfe17c2d81f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x13a2444688b) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622a452889) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be33c4784f)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17a2744a88d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1ee3cc5b8b3)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da374688cd)) (.fork (leaf 0xe61ac31823) (leaf 0x124898))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1aa2744a893) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b635469853)) (.fork (leaf 0x1d21c434865) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1822844f89d) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ee39c71867)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xb7d68236)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b6334658c3)) (.fork (leaf 0xe619c32863) (leaf 0x122814))) (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19e27c4780f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b634c6585b)) (.fork (leaf 0xde19c2782f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x7a0d416825)) (.fork (leaf 0x1da2f45682d) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1a233c48851)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1298a2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1dc2b837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1de3ac738e3)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1b434865) (leaf 0x12689c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be35c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023e440879)) (.fork (leaf 0x16e29c4b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61ec35863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x73066)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14622c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xc0d7a2f2)) (leaf 0x1c634c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 4 6 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1a232462889)) (.fork (leaf 0x10aa13) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x15a2744680d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f23646a859)) (.fork (leaf 0xde1ac3384f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d62b45588b) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0x1ce1a433827) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21dc2b837) (leaf 0x11762744c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1be36c678cb)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xda19431845) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2644b893) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61dc39863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e636c698c3)) (.fork (leaf 0x104169) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x87)) (.fork (leaf 0x1822844e891) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x104a07) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xbcd722e2)) (leaf 0x1161bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(prev h 3 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619431823) (leaf 0x123896))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1a224446889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1021c43786d) (leaf 0x107607262))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1622b41882d)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233448851)) (.fork (leaf 0xd219c32849) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021e43b839) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11a804)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x19e32c6384f)) (.fork (leaf 0x1ca1b432845) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1722844c889) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023846f8a1)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be35c63897)) (.fork (leaf 0xda1ac3284d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd214424809) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1f23a473869)) (.fork (leaf 0x15226444809) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xc4581300)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 5 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ce33c63847)) (.fork (leaf 0xfe17c2b81f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1d638c658ab)) (.fork (leaf 0x19a2344580d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23646a859)) (.fork (leaf 0xe21bc3384f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde1a433847) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc39867) (leaf 0x13683c))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1de39c678c7)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3346284d)) (.fork (leaf 0xda1a432863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ba3544e85d)) (.fork (leaf 0xf61dc39853) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1762cc49833) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21a432849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c460881)) (.fork (leaf 0x14227c48821) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0xfe1ec3585b) (leaf 0x125643274))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xb9d6c236)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [93, 73, 25] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 2 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d63346588b)) (.fork (leaf 0xe61ac32863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1da3ac728ad)) (.fork (leaf 0x12223c46889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x105e04262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2d459893) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1c234466891)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xeadce252))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1be2fc4f897) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea3b472865)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb1d5c2b6)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1be3446784f)) (.fork (leaf 0x1ca1a432825) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e634c59873)) (.fork (leaf 0x1b22644b889) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1141df)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1e23a4738c9)) (.fork (leaf 0x18628c41803) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xc2d7e23c)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19e334658c3)) (.fork (leaf 0x1021842c821) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19e2444788b) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3582f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10614b) (leaf 0xee15c1b817)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ce1bc33847) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1be2844f897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1e63ac718a3)) (.fork (leaf 0xee1cc33857) (leaf 0x13783e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1be36c6b8d3)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xca18c22825) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc31833) (leaf 0x10de14426))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2dc53837) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc35863) (leaf 0x12d82a))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x5b036)) (.fork (leaf 0x1c22844e821) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021fc3d86f) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x11d88a)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d636c6584b)) (.fork (leaf 0xe619c31843) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1da394668ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1021c428831) (leaf 0x10960b264))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762dc598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ae35469893)) (.fork (leaf 0xe21a433829) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x110a1f)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1021e434839) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xb5d64234)) (leaf 0x17a2ec4e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be33c6388f)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1422744a88d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c728e3)) (.fork (leaf 0xf21d439835) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee35c63857)) (.fork (leaf 0xe21b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1de3b4758ab)) (.fork (leaf 0x15623445883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xc658523e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 1 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe15c2781f) (leaf 0x120810))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2744688b) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1d22e454889) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1a433863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e6394718c3)) (.fork (leaf 0xfa1d432835) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x1da394668c5)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3446684d)) (.fork (leaf 0x103163) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1aa25449815) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1e61d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e635469893)) (.fork (leaf 0xf21a432829) (leaf 0xf15db256))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4e821) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb8d6a236)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 2 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d636c668cb)) (.fork (leaf 0xce19431823) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x11318f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xfe1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x15a29416825)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239462865)) (.fork (leaf 0x1ee1dc33857) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c688cf)) (.fork (leaf 0xd219422825) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1422644b889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1e61cc31833) (leaf 0x110619268))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ac3182b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c728a9)) (.fork (leaf 0x14624c41803) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x11e80c)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e821) (leaf 0x121892))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x1de1bc35867) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xbe15c0f817)) (.fork (leaf 0x1d62ec5588b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1a233c66891)) (.fork (leaf 0x1ce19c31847) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227c4b88f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e639c71863)) (.fork (leaf 0xfe1dc39857) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xea19431845) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1e61dc39833) (leaf 0x10d613424))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd219c32863)) (.fork (leaf 0x16e2cc53897) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1aa34c62895)) (.fork (leaf 0x1d61b435863) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x4f01e)) (.fork (leaf 0x14227448821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d86d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xbdd742e6)) (leaf 0x2023045e8b9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(prev h 3 7 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d636c658c3)) (.fork (leaf 0xd619c31843) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1c23746d89d)) (.fork (leaf 0x1021c436851) (leaf 0x1328b4))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xea1cc1a833)) (.fork (leaf 0x1e62d4598a3) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae354698c3)) (.fork (leaf 0x1d21a433865) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023e4748b9)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1d239c718a7)) (.fork (leaf 0x1021e43a859) (leaf 0x139842))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xb4d62234)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c6584f)) (.fork (leaf 0x1ca19422825) (leaf 0x12781e))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee37c6b857)) (.fork (leaf 0xda1ac2682d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14620c11803)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1d239c54869)) (.fork (leaf 0x1922a444809) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x11f80e)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 1 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1b232463889)) (.fork (leaf 0xfe17c2781f) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2b44888d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0xe21bc2782f) (leaf 0x130830))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde13c1780f)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1d639c718a3)) (.fork (leaf 0xf21dc39837) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1ba36c668cb)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1ca1a432863) (leaf 0x12589a))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023c4778ed)) (.fork (leaf 0x1aa2744a815) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e635c698c3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x85)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1de39c63867)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xbbd702de)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xd619431823) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1a224447889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x108a0f) (leaf 0x106605262))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d4598a3) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e234466891)) (.fork (leaf 0xe21a433865) (leaf 0x12a824))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da39452865)) (.fork (leaf 0x1021e43b875) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1de3446784f)) (.fork (leaf 0x1ca1d436865) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023846f8d9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be33c4f88f)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f23a4738c9)) (.fork (leaf 0x15224444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xc357f2fc)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 5 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d633c668cb)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xced96242))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be36c6985b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1422741081d)) (.fork (leaf 0x1da2f45688d) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234467891)) (.fork (leaf 0x1ce19c23827) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1be2844f88f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1da39471865)) (.fork (leaf 0xee1cc2b837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1da3ac728e3)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1be344678c7)) (.fork (leaf 0xea1b434865) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1be36c6789f)) (.fork (leaf 0xf61cc29833) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1d239434865)) (.fork (leaf 0x17e2dc4b837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea3746a895)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x105147) (leaf 0x6704e)) (.fork (leaf 0x16629451883) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xbfd782ee)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [50, 52, 114, 116] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(filled h 38 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 4 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da344668c5)) (.fork (leaf 0x1c61cc33863) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf61dc3a873) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xda19426845)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf21a433829) (leaf 0x12b826))) (.fork (.fork (leaf 0xca13422843) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4e899) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12263d272))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xb6d66234)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1de37c6788f)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ce394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43282d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15222414809)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1962ac45883) (leaf 0x13e84c))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc758723e)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2232212c8971122099220ec4230aed106e3478ad48833253c4ac8af0882f240c20b438187020e0c12f4417920e099220ac69315a90c0e181825e8823045408b8262881f22dc45d826087ff0df41bd825e87f7222c56f424b95c2239412588e887ef100420883f1916a24aa1eac35506b6098a1e8cf6b1ef50ba61748dc2878f0ba46e043bd85d236fa1ddc2e91b790e961748dba85370a6c66c43958536335a1c8c29b19a90e3e14d8cd287170a6c66842af855e332a1c3c2af19910e161578cc686ff0abc6624379855e330a158c2b119590dc61588caa86df0ac465443618562329a19fc2b119490cee0058c9c858f0b1c6254337858e312219ac2c7188d0cc61638c44855b0ab461542b38566306a196c2b318310ad615a8c0c854f0ad4605429f97fa0a7c1538bee86430a7c5f5431b95a6189216ecad105b9025656680948633249c5c9892a85eb20244e942f3880e041a178c37704bd0bbe16a834685db09a432288c10c75042e0858ad685d737546eb82d790160b5c56f42e99b6e00046dc42e78eea1ddc3bc877b04ca22ac4578af085cb074456c417395a20aac0b9402b95ae041c015810c85c7291456c806115bd0b7e4cc899b04c10b6e6118c2505b3193c57042b78cc22b6a158cca104d6328a157ccbf19820aae56d86fa854332bc5938cb0853733341378cce851b32346458c61163e318a005cc4f00160aec1638c87051a30ec6258c5b00160b1c1568c87051a32246378c7118c2318c62b8c4905b230e2146cc7918ee30c458c8c3280170b6c16f82c7189a0aec61f82b7185e0acc61082b105360a8415582af051a002c7bc8f771761002e0058bbe851b0a345e642af855e2f5a155c2ab17c90a861508bf485370a6c60242b18562304a16fcc4f18bd0b6e16382bb055a31cc63a8c6118c6313c62d8c4b187a0b666158c231626309214fc29f17b2099c5ed429f853e2f72163cc4104da310a15dc2ad056e30b2156c2bb058e0ab4153829f17fe30045fc8bed17de2fa45ee81a117b50b1e15a8c0e85770acc60e42b7856e0ad41588c10856f0acc60f42b5980e000c60442b3982a09a460b42b185360ab4601429b85420a6c5f942a185560a845f142ab855e0aac5ea42af855e0ac47bb8f75175d0ac60058bbc855f0a345e542ad85360a9c5f8429b85420a6c5f042a185560a845e942ab85560ab47ba8f7317590ab60058bba85570a345e442a785360a7c5ef429b85420a6c5e842a185420a9c7b98f7117550a9e0058bb885430a345e3429f85362f3c14f82a11ede3db45d342a180162ed214fc28d17850a6e14d829f1ee23dbc5d4429f80162eda14dcbc5051b2b445e0400b959a2eca004c00916ce002a13bc00916ca002a13ac00916c6002a139c00916c2002a138c00916aa002a003c009167a002a002c0051602001a137c00515fe001a136c00515fa001a001c00515f6001a000c00115f2000a135c00115ee000a134c00115ea000a133c00115e6000a132cad3159e2bb2131cad1159a2baa130cacf15a62ba212fcacd15a22b9a12ecac30015096e560800a84b32adc0054257956a002a12aca530015094e4ba800a84a325cc005424f92e2002a126c96f0015092e40a80068493204c00342479022001a122c80f000d090e406800684831f8c001423f8fc2000a11ec7df000508ee3ed800284731f5c00542298faa002a112c707000d08863828006843f1c0c003421d8e02001a10bc6fd000d084e3718002841b1b8400142078dba000a102c677000d080633a800683fb19c400341fb8cda001a0fcc66b000d07de33480068397199c00341c98c72000a0e3c635000d07163198006838718c400341c18c5e001a0ddc62d000d06e63158006836b17fc00141a58bfa000a0d0c5f90005067e00385f70009067600385f50009066600385f30009061600385f10009060e00385ef0009060600385ed000905fe00185eb000105f600185e9000105ee00185e7000105e600185e5000105de00185e3000105c600185e1000105be2ee800882db176c004416b8bae00220b3c5bd001105962dd800882c316e4004415f8b6a00220a3c5b3001105162d88008828716bc00441418a72002209fc537001104f629a8008827714cc004412f883a002208fc41b0011044e20c8008820b105c0044103882a002207ec2f5000903ce179800481df0bc400240e185de001206ec2ed0009036e175800481870ba400240c185ce001205fc2e5000902f6171800481770abc00040b9855a000205bc2ab000102d60c280048167060c00240b183020012057c17f000902ae0be8004815305ec00240a582f20012051c1770009027e09e8000813704ec000408b81860012043c0c10009021605f8004810702f400240818176001203fc0b9000901f605b800480f302d400240778166001203ac0b1000901ce043800080e3020c000406f81020002036c07f000101ae03e800080d301e4002406780ee001202bc075000900fe0398004806301c4002402f80de0012016c06d000900ae03480048053019c0024027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a4613586e48553001c154434986922b7a347c27715790d461a88ade868f0d1c56f400980122b12342ca6d15c91a063d18adc8cff29d4572467b94e22b9233bca6f15c904260848ad6820f041c56b456d8ada2b9233ac6b915ad19ce134863a8ce31aec56b466f8d6a2b5a336c6b715ad177e3cf8adc86df1e6c56e43358012177a012c0250052012215ac36f066a325464b8c8d19160a343368335192a0a346458c8d192e1b1c63c8c7d18ce313c15a466d95aa047463b8c7d18ce313c15a4335866a19b43378335189e0ad46348c51066217a416d832d054e17ec1908be7160e2fa2337c33518c6319c62782b48cdb31846338c4f056919ae49e83188cd30c34189825e8ccf2b94550873f0b79199606980d104bd198e56a87b10c9a106a330c925171e24aa04acad505b20252217c42f04bd04360868ad686972b7c1a3834b0592019c131465b94362e4450945fb8bf62fea292c5251e7d19462928f3c866b0cd464142db85b6309a2f4c5e9186908d651f8a1a846308c459482348c9f3c645238f1a8c83055c05a82328c7338a41ae8e2a8c6f35843be8d628c6b39e44848e7a8c6735843c18d628c630a9420686b3021118be4a08533124e20a4130462d8056098a315c83b061e249a314cd9d054a366a312ce29113238aa311c90b15e1147e3b38ada813f147c56f8a4a8137027c04d82e480c7018c3118ad68bbb10942ee826483b3076456c461982d22b6230bc90512022bc2307c2c1096611fa302ca7111722b82300c51d031a13b22ffc60910a10a9656e85ff054a2b622ffc7cd15ad127624e8ae48bfb00dc0d4434d869a2b7a19dc7150e2e098215dc42b09e611ea158c2670c010abe40f8a2910b10ab646088bd04c1044656b810b162e0442150ce2906da38aa14dc929172e2492005c2a10bfa0a6c15782b3197a0ac40058c4f055a315c19d828d18d5002e19d828d057631bc642800b193d17f62f88ce6854333e467b85fd054233a22fec2b319720e1c1ca83718be23392159c3710bfa0cd464282b3057631c22fecc9b066a320463b8c79193232345908c8a866b0acc6368c4f056b0a7c62942b3853e0ab462c429f866a17f42ff82b3056a17ec14f45ff85b630a22fec5e9186d17ee2fe85fb15ae2fdc3118bf88bfb2b7c56c8bf900ca2fda2fdcbf700c62fe22fccda9000e36aa2fbcde3000a37922facdf1107637ca2f9c5f315ae3abc2068eac8be73ab42048eae8b073c3c5198f108a4b149479d85831e7114962928ae4866f3d6c13b8f5c858f3d8c0048f6485770ab462e82c70bd20aec61d42ad866e17cc16d82ac8be717a461c42db98460b6c56a8093184917c666d8add0e3233722f7c09115c224f456a45ed95b2078c02a84288bd735841438d628bd330c40568c3283ab322c64686d70da20992024cad50c2a2b3402441d190522504303885081472b640e880a303a9179e308894108e5179613682628bc72504308882310a11786167830d057117763f988588bb727d44ee44c39de6130c77a45d7922a173a2eac8c70c8618ea122c81f14522862121c2450486173e57085cb173223aa2e5c8e315c116fe73c8e7b12262b822decae514da2e6453942f186e60bc22ddc07500f208ba2dcc08b010608ba2b8c57115c916de5728a9f131629b2060c39901820e7a2dac983130a09822d9cad70d6e16642d8c6c104c916be3488ad48b5b054c0ef81ae8b5720bc41a826080c7018c56c45a9896612d413145a58886110412f45a395be0d341a88b0d08122b5a2d0c8a9116609922cfcae10ff224e445f8a850b250bde002816702ca0bda2cecae111d22e24475459995ae1adc0e586b48b27239457045918da61b54578458f93ce278c4f089e504ca1b342c5c6cf15e1159677989e91de91556487891504c9152e50989908a8f08bc58882328a8b25444ae8af08a7b1b6436d8af08a77190c345453995b22b7c254851d092e0d1c0e880bf0146098a227c8d5089d14de39e873b0a6b208c130453391a614ca11ec23d0a67208c493452f91aa249a292cf391e762a2457045198f0a1dfc578451795ba1f1c39f87a08a271ed43ce451193d627bc578450d931e2634130450b884a214a282c34b15bd13f668a8d2a89f3257c49844e796de1aea087c10f15ad13964768ae0847b08f411f885088d72a5c23544bf897e2b52271cad903b62cb421444d793ae2e2c4ed44d38dd61b9225fc6970d1912f679182731e490ade7798ef513ea27dc13240ad815a0adc56b44bb9c9a398225cceb904e23aea253cf45094d12de3b88ada89571e8456e44a995be14741a5447188e23d3a253c4711e9912964f189e115e110264b3840915bd128e54d8a9515e112864138850893b15d459b856a892f2b6428e8428892b3bcc25b8ef488e721445c6884e88e33d2413a8f4a88df28c440f870f142d11b63a4874704c1117e468845e88d72a7457844698e8a1d0c130446795aa1ed434544658e1e286a231c98b13a62a8456d44619316287222fc8cf04c1076e0ed8ad888b7257c494445991262254578445784020992229cad50f6a10ea228cadd0e1e1e8a227c8d304c1113640f8a168893209c50b434f869e2b7a223c56f15c9111640d843f8fda214221dcad512821a2a17fc2ff05f2097a181c309060510e65438a6e886f1be4130442983aa2b62213c8891716) (ReplayFast.packedGroup 6 0x1aa2419c4f702b220cc0c981a8906713dc0ac82bf103206a2417c607056120b614986a89033064412f459987fa032c1f141c78b3219b40e387ea902f1c343848260902b18241584813829a05a40a44811829a203e0c48148901b2b843228a9310151e9633287a489a71c24269480b95c21fe43c0480395aa192435f841a8feb25f44bf82608fdf1c3c3d344b7896e2dd4362463f8fda18fa217c97d085d1fae4f289e704c90b6616c8ad48fcb078c02085728fc71c3c5158a1e885f1fc431f442d885a10ba3f0caa115b51f7e03c82628fbb00dc067818b0d251f6e16982b88fb305540d747d78f8e2b6a3eacae50b0207fc2b647d38f8a1ea435447d1831e0dba3e6c50102b21f2e0d38b3103511f060ef81e304c51e961fe83e28f470a4c28b47a18082078c0d6479f851e05340d4479d80721e460cb86928f130c5418b825e8f0b24fc57047839d1239b47278e588f032b8449c85928eff3b4c77447219da63b921ddcec91d4a0eea385ce7f1d211c1e72a8e6e8e0b395473447039c5e3912175c2eb1c311c067018e188bf3380c70f45f58bf217d237fcd671af51bf66b38d808b07160c6a846fb9a763542378cd3b1aad14962928d2a867f0cfc68346ef99da341a375c33f1a0118a66768d008c4f17dc3858e928bef17c43838e808be30e943828e6a874b0e943818e56874b0dfc3808e4686ff0cb43148e30865b0bac2fb8e1a85d70bac196837f074a3732175c2eb1c090cb62f8832d0dfe364a2f8c5d30dfa35f22e9c5d10df635a22e8c5830de2354a2c1c5830dde34f22c1c5250dd634b2292c38b0be2345a1c5c33f0716340a19fc379067e33ba019c00f001a099c02e82ff0065134620489688827293431342e188260b82026c41300990ee62e983b882eb174c0ba43d18ba2134204bc5d1012d0a7e14f872085b70a7c63e82db0b06324a1bcc29f06f20f4463f44bd897a149238cc4bd0e311c4638887188ee73bc478047719dde3c023b7cef11dfd1db67778efe8ed73b3c76f47699d9e3b723b3ce9d078d1d9673b8e8c8ec739d474647619cee3a2a3afce751d151d6e7268e628eab389471d474b9c4e38ea3a3ce271c791d0e1c88e0e85d3361c17447399b120ba239bcd5d1ae51cd66af8d748e4b34cc6a3400b8016348a391c00b1a411c8663e8378853f1c8414f8c548e43314463442c79ea60b1a1cacf51058d0e1e7a98f5686e33d447ab42b38566342a190c2b31a11002e159800b1a190ad61908cf085671c841b88395070e0ad41598cba8e430c8467a471f864233ca163cf55058d11c67a384708a4b3cdc29247199e6a1492328cf330ca11c4e7988650897b3c3425e47119e1612f22fdcf090bf517ce78385fa8bd33c142f443c79d560f1a1decea9077912e675384b90be63aca25cc4b91d7d1c2e73e87079cce1c1672987039c861c0671686299c2e17de1758e008723374c1c8438f9ba20e3a1c2cdcf070917d66e5837e85d70e942fa85f71b920bac6ec45f78bee379a2fac5f51be90ba66cc82e886c3365c1b043319b2a0cc22fccd9106590e9637f83a50bf2363c3148d9e8bf317e46d646ff9af21bf66b286fb9a9e1bc669c86ef9a521bae68985f199fe0e2e19f8cea86f3324416d433f8b0617c41c583791966323c19f45f18be2337a2c1cc7b07a3314463242a797d20a9a19bcbe7054d0b1e1e882c7066e3d82163c2c71ed10f461e88583066e3d7a2c1c2c71ecd12f625e8f210b063c5a25ec4bd1e5517ee2fd8f1f0b063c522fdc4bd1e5117a62f48f1d0b063c4a2f4c4bd1e4d0f1e1e385f31d6d0f1e25c8ec2877b0ef42f98eb4877b12e476043bb877617cc75843bb89723af21c8c39107760bac6f043bb8bee37ba1c8c5f51bf90e3e1c7839105d6377a1c8c5f71bd90e3e2fa8dfa870b0e141c782eb1bb90e3e2fb8dea870b17d46fc437f86fe0e141758dda870b17dc6f4437f8bea37da174c2e906fe18a46d3437f8bf236d21b0c3c706c218a46d243618bf236ca198c3bd066218a46d143318bf236c2196c3bb065a18a46d0432d8bf236ba190c32107220ad465b8384864317c467142db85b60e3c1bf836119690b6e2f88ce0854f0cc42f482db065a0a9c19085fa8c27184c373c04515a910367518ea1127e2b82204c409081a2b5a302c5810b121812311ce791cf616fc31145db8ffe176a31fc001105a20143f2463b84d218fc31d464784d2191c31d46e584ee2af2044c269011e0222305ca310899178600085e08bab182c41088568b2309a42ea44d384d6134a2c7c9e113c616442c7453b8a762b52371c2690c751b861cf8b4507411b7e39882ec8dbb0e8c58b839c8d1b2b543468b7108291b6e06d80f308fd061e13784b502c6077c0aa81868ae706ac59181ac8adf2b942b98b530add031613680c48db315cc572456b8ad62b922bac57515c91b563b78ada8d9f1dac56d46c58eda2b6a361c76915b51af600087e48d7709cc52b46b984ea2ae235bc00510311ad64428ade8bb309dc2ec40f981f22b52345c68b15a91ace3468ad48d531e8456e46a58f3a2b7233cc26d0cf11a8e4758ae08d3b239c57042b980020ae234dc8e915c1109e2138ade8d33222456f414984d6052220fc271083d1a5e134808881eb03d456a40f781ee2b5207dc0fb15a91a4e133803283af075c56c41d383a62b6203dc00300f5))) (q (ReplayFast.packedGroup 6 0x19844d689390812098449383191076202c41e8acd1586065456c4acd95ba202c41e82a515be2b6c4f18ad715b2065454d4acb95c222fc56a893d104e249a564c19515b12b1e56c8ac115352b16056864695870a942048ac195be2b6402c851d0a0a01a424b480b95c222fc0c88149101a151c0528aa7051e2b040498a85101520365708939117e2a1c40642d98f621934345409381260b62560c4f50062282c23d480d901a19142c984f50ff611ea55cc4f715712afe39f8aa114ed2af600183af04c52aee30c81489573010c0d44ab7906e173457088bf1272249a55ac00304c92ace40386bc95632b6402a829d03b50a5e3d78151052d2abe0308ad683b32b640eb8b0b03b12a9e0a68aa5851e08b254ec941124d2a6e0308538952f054423d4a9586d22bba544ca31143d0a5e14b822c827f044c09f8aee95072b7415289ef107929f62f68ad694e72b5c28b8ada88a72b54308845294df0a4c5374a7180ae00bc0d64a6f829a00c2255c4ab054a10a2536c10b00ee041a532cadf0c4a38ca283c4ef0a0d16c635f85b094bf207452cc9411251295e08c811b15dd019607e826280c701940318ade94ab021403f822a94a70a341bc896318ed240e386861f10291d9e56c816303be075a327c26f04c90ad619b8cfd15b233a40f382b51a0a3462206c40d0ecd0eee481840d077517a632785e88973103425c471f866e1c7a2fac8a10be90e1645083848ba70cdc15385d31b010e3e450838e8e8722843a14321866e0c82528c33705690cfe1538337067d0ace19b82b2874b0a9c4508337074a39a2196c33711420a9c19642eb854e0cdc45082ea8b070cdc15385828ba30cdc15385d08be30a9c45083370be10dfe153833711420dfc72246eb854e0cdc3754a4f854e0cdc2e98d7a8a4b0cdc153852487170cdc153838a86f30cdc1538378851b0cdc153828c8e4b002c39247118c9e1c4225ec64f09791c6632787188bf7193c2fd45f38c9e17ca3b5c9030ed51da64818768877b10341de43c7881a3a7c1e34a4d92063b2a525c9031d9903e656a80cb07ce03e2524c7fb15c1291e12f82f114830b4c1cc4031835200c40d747939442289c578478f8f261e3c1324a3d85aa0e6207dc0fb160603e251cc80511a528d646288c704c128be28a816905c9286656b80cb0219283e1d88a0b81ba098a503c043051e1f32502ca0f0d49280e39e8ada8c3b24f430e49fb9ac20a146b144518e7e11421d8c3a907622bba180c301060e097a4fccae50e7e2a8c34245a78b4e27be39f8ada93d332343638c8a93c72b7439f8add0a2e1f1c5bb879a93970a9c19b8cfd0a4927261ab835915dd26fe4ab893093730f541658350935b20a44d4c939124d03de56a80f7162203ea4d3c639134738744d0cdff1c0d2676481840d1da2385456f8e091c3a38e47258e5d1ce23a1c74c83bd1d9a3b644cb8ed51d9612e474a8e831cda3964724899b9c6638d431c8dff0e01265e3278eed12121dcc38c85f312eb11c438984a712e90a7e3e3873d053d26264c489958676284a4c4c81b104209824c3c81f143125f628e8529104e25de5148a1c8e47168c16b400b866e1c8c00581e719f5002e190800a92073b144c88ec6866f32bc0ad8cb0854f0a9c4818ad50c2a0cda450c8a115c125d67ac82c692e719643394971806e13d44b7c159035125b65348a6713a5014e02980350d251f660ef87d892d30fbc1f149679542262c53b49658812256c1d147e78fce1ff435e4963991a04746454247848e276a4aac05b00be2b5c4af8ade92970b541fc83a2838b24e40e2405d80ba25124a3c98114ed251601b8692928719d40dd866e90f321e456a493f95ae1afc32a86708c3b19342c945b395ae099430e85b292672b5c35f86550ce9014601a80510d25218628081590f9a11ec01d8860925f145427648f1945223c2492c85710b2185451981a88dc7196437146e5945a1b92124c85304922142491c94b15c1246e01d8692848f091c4e949198166098a157c2af10b1245e1b18262921b13bc57749099df63bf424a8ee11dcd1fa63f486bc83db343c0f68d10920b0aac36a42db9ac21e1c6b1429f8cb2147a146c29f051a0b6a18ec31d063e06a2481c337008a0a9a480ce071c3903d607c802f01e9079e68781e71a2123f673c83b51cf523ee13187c111ef00f40d548f59daa3b9a479c0910b5123c651988d48463024413d823091db0dc41ca48eb9a6e34fa474c2d70745239e0ac822c91cb043c060841091c7266446948e19ac21e2c6b145559cf2155473d48d582b21202272ca31142907f627281fd0b25234e3f686bc838b1fec0e248d186220c2c12f46998c3a1a62457c2611157000412f48a19b8a1fec6e3488f8962223a3bac77511410abe5b6885682731fe41574133991a322c099813904c522863bd8af0913f39c4743489b80be1f7209ec13d15dd224e76c8eeb1df5223e2578aee8ef31de4132488d9a7e3552445ca3110a52226518888790a62e1442a48858c8a19ca112c225043a1b52440ca290ff2071642881c510b121e630686c10b5d21d627a860090db184451d88508a0f141c27647bd95aa25243088ad50c9a1ef43454861857e097a325cae10c96202a067c0cd019e097a2d3c59b0b4e1a12424c6f70da9211e520883f944628720d5c1ab164a06c241ec36f16ee) (q (ReplayFast.packedGroup 6 0x20944714b2b8e4e2b6a3e9c7d315b9204e39886450ce51e760c488128c7f22f431f430986121e724a2c05b12890a5e26682968c7b1cac31e86530ce50a7e14f8ada907b20f456e442f917a10ba377c71f0ddd2c9e3e38adc919b1cac4664b23907220dc1304b21953e19fa58fc7f91452214258dca870cf52c6615c825e962f183442b4b1582b208aa589ce9907792c464c8898b0ad92c36518861110a11bb63768690961305e445b880715852c1e548868e960b15b434b8b01886210cc12f46038c060ac2466c64511992bfe20083e287e324f41f84acd8ff221b2086cad7021a2c2c087440d881a1da2040c15901012516064818b12892ad655a8acd15dd018e0318ad895fb20e441b8aea95f725e452287e295f33a0c57bca4d1d2a12e257ac7b515a118ae49c862a8247048c3638ad695e72b5420d8b690b5d2bb638787b50f4e2bae39e873b04c104ce010801f191a322c099812315aa27a456b4a9b836a249c49e8ae080ff01fc54d4ae9836a0c6449c8ae095cf1f1c56b4ae3951e1a3a569cadd05262b462ef8b810d492b3671486ab1c552b0e2da87f18fe21af255ace2b1c520d9c533c62515bd1c2e7148b4d1c550dae1b3836b15dd1aae44c836b15bd17be38583ba8a832b5c2038061021d02065a980810cc206d64618ae0810b2bbc28781e5085102062af85410b762d4c204808111862b82040c0850bde01fc040831904662b7c14981b515962b6a0dac5ef124e0204119829315862b2456e40858abe15045a9822d051e08bc0428adb05262b5456e84090b762b8449e866b124e2b7c0da8adb045a0a3c56a8add0b76190c39e867312e6299c204822d045e20b404282a50d5604220dacab517021cec2ef81b5106e0982565cadd0e7a2ad2564c83706752b0e56e85df0d4a2e0456d4abb953a14d64148534956b2b7435482a50f8e2b6456b806102112a6e042822e8db32b942b68b510db1133e4da84ce94df2b743e187ad0d5129ae56b895f0cdd29a638a898f1425294e4af893d1261279e40f8a33143927860d88b09035d047608e86d115a90bd652282f481f703ec56a4885881e221209bcae1118619aa098c88f026204dc2d449a981de098a4b6c22d010208ca486cadb1a9618dc6aa8d6a91bf2b546318a52912717cc5258892836700f40f181b28c3b2a1c30e48c9906e232449348cd919a1974339480d9ac2358c319878d15e1202e278890c8ff735c46a58d548f772b7c1a68b410a091e3e45f89a8805710244af802a8c5f0b6c47082648c3324f4493458f9ac21e3c6b141f5927a2b820f9c1f303ea2bba2aec0a70d2d150e06380c904bd0a5e265826313ea2ad212dca4b1db1096616a86dc813f05442c785610a9e15742a185cd15ba202c12c825b013e158c14b8619117e2b8214bc62f0f761984204826b15ba1fec14b809315c226b41308673015a0e7c32e8ada8ff72b74352881715761f823ddc19109ea120426584cd04c600f43cf462f917e2b8230cc6190c5e2a14570462f95ba2afc56d461992f6158c2ae854304b2163c534861904d620a4130815114ba13d423d880d0ff518662e68a6914c6249a2c7c5cd14c614ca12dca6b14c614cc493882908d909662ae85430b9a027c2b085630a9e202c12c8add0e7e2b6a12cc14f04b22b7456a8ac904b6250456588bf15c1096e0a487b10f761ed411980a509ea120453784cb04c5096656a8259127a2b8212cc96d15aa053454d8add159205241558ac304d61ec43d687bb0f7208b404982590c32237c465844f13ca279c4f0858f0b62096c3178ad693c32b5430385ae84b32b240a482ab04d60dbc3f086d514ee096422789e1036a24a24b6cacb117e2b82317c62f12d92a6e5428ae093c3102428f80ad13c210641cf48df86322b7c493883b1256102456482a504ba12944a98ad715b2237c54d4acb86322b7c493883b1256102456486a915b20a9446f853915b6018428b8ad691bf24ac49383190812237a561cad514d2283454e4abb95b206540a482ab15b62b7414f8661107a2b5c20482a514c6249c18c883b15be2b0c54d4a73820e2c740844a6392722b8204fc09f1315298639f8aa314ed18be16b86dc813f027c56a85cd14c2202c2a1855d0a9e158c2b08a6302a21f840a4826b089e2b745658a7305261ec4116809315b62b343174a7394e60aac135861913ae0b5c56d86dd100e2aec1304acd8ce602b432e8a5b15be19ac5704acb8e7e2b6a55dc65d0b222b82531c19515b1296e1cf8b410739027e04f8a6104d6113c56e8abf15b5237e41d8ac08ff72a9c0498ae10ff61e0204fc26b0b9a2984227880b0a8615742a785630ac2298c52d8acb013e1024330409f95c22a1c54281510a8e2b345708ad902a209ac227819502922aec56d82ab09ae276c4f189d705ae2b7c04f8ad711d20e8c03082610cba0d1c33988df0c552b360c884f5051e05242408031014a2aba565c5430aba2b84542815109ea11ea557c0e104c5299e5578ad891d3201c4744a6195c2299c53085cd1359299e405854f0ac615842ae8a6715ba1cfc56d4a6795ba06440a6814905562b2c4658a67159a275c16b86dd073a2b5c0568adb159f1f1c28f4acd82d22b62565ca770fc112a603084a890172b74405873f15b52ade48986b8901717345658151156e173457088bf04d62b742a1855d0ac6) (ReplayFast.packedGroup 6 0x1c825bcc713094d15e62bc857d15dd2dde2c48a8508f51ef632687bd13a606a2242c485117e2fda4cbc2930d4901be15c806f04bd0a9e5bb8bbf189e0a9a1c8cb77189e2efc1c847fb8ff6265a4cec7fb16ee26724e5cbbf189e272a381cb770e05174e6278bbf0ba51d6e5bb875a89772ddc25d433f989e0cfa1d2cb77189e2efc5bc83a485d7313c5df82ea8b07313c5df85828ba3313c5df85d08be32ddc5df8c4f16f217c2375cc4f0dd5293e6278bbf149d14966278bbf0a490a36627828c89fb2efc27e4725977e1c92005cbbf001634cc6a444718ff611c2253c7fb094d300e5bb8e4898032efc6984bff977e34ba5fecb771c952fde242815917ee1cfc56d4bf789b613544c58bf717f716242c0867697ef11ec5428abf15b5078614481e1035d2d7e19d8a1e93a7252430a868a86ff20c41bf477986761a92242cae50ef2230c26d84d509be13742948b0902b216045f7849d0faa080c56d848512f2166c5568b5f13b6277437c82d70572097c13382ac89cf139c33a49238a1a1be44e9477989b6135426f84e109ba14a43bc8adb17ee248c56f4bf995ca15e42c6857492472b943358375161205645dd858117de12743ea8203090a25e42cd8aad16be176c26b89dd0df21bdc16b8ad90572097c13382610c862d84371865315ae09943d28bf1124620744404bf789b6135426f84dd0c022b625f6c80913b9013e02786928ef3136c26a84df09ba2fb456f860115b11dde3bb877897eb24f44934bf3829e05225f8c03b10512fbe0ac858108f52fb64c6881a86ff24f44df413d88fe04f40afc47b02be11fa0a2cae50af215d40a28482865b2efc5bb8c4f065a1c0c5e9837e92eb1fec38c897497d7054c4f080b104652fa66b68d370df52f9e515870f14292f96418892897c72efc62786eb03ce13f25f0c27d15dd2f7e4a987aa8dfb1bf41984bdd9316199a5edc81710292f66514898114292f5e07e80b504c51016202833497ab02cc05781b096372b9445f8b1a97a7384c3858e148ff72b6c7a08aad1e8512a66ad87fa882b12a456f428588362dac20a4281850a0a041314bd1831e2b625dfcd251a4e1d0656e874115b52eee5dd8b08915338a44548e2a8ad72b945df856a9653120c594847e80af015c1314bb992922ee25e7c2cf04bd206612d8eea8327064c40c46ff8dfe17d25e6c7050bdd2f2e2c0823291bf10ac2c088d48717313c56b8c7912c60e2a1bccc4f06f2237a5e4c939178f0ab44934bc5949a388246ac4f511a92f0e412882b04c12f06049822c977f2d642b847318e5e1cc41304bbd88562c225ddc74115b91a761ea827b1391172e57085cb172e1a721bcc379051a27a463c4bb98c0e215a348c7150d212d0652485f687cb0f945a0464f875e243c3274bb7808a010c42b48a181421b82373c3311ad635fa30ec857124a1b9a2fbc61d15c112e60a7847a866f01f413142a796f212e419b88a1054e17dc74b433196f20cc21c8cb79072117d65bc85f486c32de41b0473996f21ce2174cb7905d10cb65bc832c85d72de4175437f96f20dfa5dac3cf07ae0e62327c64f04c50b1616282b89767262c5d8ca451439259621684f309d920a6069805b0d2514de204896500fa26a2039c8290a6d01be0378073073101f61d1807d07312ebe56a89490c221a2a21ccae5117e10e25d6c7b10f4d2eae101837d014e02225d4c157096a12025d3c6351cc923ae6b787fb0c6e23aa5d0c3750ae92e7656b80610221050e0a2814309012e66519899f132211ea451ce29114638aa2bfc57f0bb12e564e98b9d13a92e4e49c881d12591c8677b8ef90aca3b443904b739de63bd44fb8b728f6f38a471582a1122d1eae3d587b715e103fe04880fe845f08cc117829301261a2a5c7c8271272249a5c6ce290b4238aa5c5cadf0a4601841a34b898df21a425c2c8270f1d2e0e519882714291cb6396896696f7148c56f4b4595ca2d143424b3595ca260459a46d38d9a1b4c15b477b95b62a643bd86ce96f336341498d8a85670acc67e8d0496ef390471f88c315c12dce77982971de914a62948b7195be2912365cadf05920e8c077834e8d931b24365826496db22641b18ade96d3011414781b0805300a40d84b6787c60fb41f38aee80bb064c02e4b6595be0184200834696c707940f08aee96c3190c3394b5b99d21bbc68c8d1b03ce33ec3144619855a1862554c1b50c322b82004caa900112d5e556859b13a52d563f682ad0d791fbe3e387ee969f2bdc5a6ce831d0a18d4732870496970b8c1724b45917e2b82310c6210c3e0d1a5a1c6210c3e14125a0c3e915dd2cf604985ae96772b5432486bf0b5d2cd645f8b349673162433f4b379ac20a046b14b35950a19fa597c7c706dd2c2657285810db11cd639a8d591a952c1649c88bf1261292e41c8a1483f71acc0fd868a8cff2b9433b8b830cfd1dae71488b11c5518b656b82f107fa03043164769960a2b921e3c3c70ed50e161e3876886630cc41c2432186423472159c2b31a3d1dae525876a8c4f292c76d43bb897239fc74b43918776228415383370c4d0e3e1c788a107223842560c38f1c1929361c78e0a897312e452643bd9d360ef2294c52915b114e65608538958705f4561488582f6221251cc17d161104de1ba813688a3114456e405d8192017240dc81b147128be0ca8a2e91c7)))) (q (q (ReplayFast.packedGroup 6 0x156c365825e820b0584577409d813a2b944c58add0cce2b6a081c1e3007e15ca04ec22907f22b54294837515ba2b642878527161e209c2968717013a28cc27f8a1d1322262c4c6850d0faa280c5fc82690c862d8456d88d112e602b456b86cb189a1e94332829d020a043a04ec52915ba209c62581590b0214b438b8a6904522b6458785270a1e2b54605837507f22fbc4c88433086211e40f08a1d013a080c2a88adb11a20cdc1488c5718a1027656d815903c2160423c8bef086210cc4c88717104e2c3c293850f15aa0dd41fc893d0a5202740ac81e10b0211e45f7843108662644413837507f20bec3f2884b188e0f943d28ad714a61af43e68573065e0a441ab409d8c3a0a4c1488c510fda18fc5aa87e705ae314c577810311a20c441e083df0666027408989910b022ab42a986c715aa18544e9868d01261da42ae838907622b5a363c5730f820e9c26583a1083e276c05680a70dee2b5c36487c7100619c4618868c822715c41cc87a30d8d040e1fc834f01e60fe41b381130206215c1d087a50c2a2b5c2b987c70f821aa439385ba8c3b1c5c4138b0f15aa0fe449e85ad006206bc0d481bd189a1fb431f8b550c3a0b5c3de896d046608b41318bd706c60e84627834e820b041457746cb859e0ae219bc717104e16b401881af037a313431f8b550d960b5c19b4c578c7e2d5416b88e918a60d3c62ac11315dd1b1e0538ad687631b1c20f409d876202741d04c538b1a05841d14c518e2e2bac62682a51059313e03588d08f7b2b543d887bc989b1c5c575833b04d22d84371825f015a2b5c069810686af0d5c5b146bd80760c9c619834f04d20b5c35e833a989725e44bb4c498b1a15ec2b8457f852215fa623c58d098e13140b0856b04c60e7c01c85ba8f27289c3c984a51532276a619c58102b21404580847a985f163403e4c0b8a522f44413852c941b26444bc89898a022fba2dec0d1014e041a296ca13142e152c4bc846d94662fba180c43316020c045f843d1899613341314229941a2b7c4188ad50a5230ec1228ae513162ecc509884713ce28b45e8815915ba1c5c19d8a8d08da190c4a885bd09461eb44e98285035208a4416424595be30ec1fe88310a5209144c58a53142625dc4f38ad917a22fbc56e8433086229a433284cf15b509161ba8adf18760ff4418893d0a5226245e8824515ba2b6c1e8854b0a5926261ba8adf18760ff4418893d0a522b746228a6914322b6c4c48375106228642c08adb02b230ec49e83df01a2034c5808bef093a1f545dd847d146614045568665142e0ae419d82d716c21cb4605498987a214b42678ad8848b25e4122452d97de2eec5198501142e0cec6058b60899f056429489911312279c134873d16c22c04056805b020e0a940de882d035d0f4656f8a190b022b6c0ac852914d230ec1378c2f13222e645f7849d17762fe423e8a1709f605bc556833b0a561cb45b0852d05ae02b41e883a101fa133a617c6f7187626244f3873d08f22d844fb80ad09ae276455682d70731302e3298a97884a302a50cc979148a25da506cadf15aa294c56b48f395ca2c0458447e381ee2b5401e88f301f507f63fc8a8503f9138672d8e6d1c9e2d3226dc48515aa136c26a84df09c213746178add15b2146c28e8adf152e2b6428e8adf127220c456e851b0a1230bc2428ad509b6135426f84dd0a5230f454487e3141a2a341ba840912be2b5c0658c33053a046450c8111014e016c548849d04be0e4c15c4a97927220c45f787f914522a34493895f06ea2b5c60b8599128a21441f383ed008a2a5c56d4c4592be2a32376c6f90dd92a5e5f785730f3e2a5c5b183ff0b1a1272621c0a10219310602d80c9061130fe130861f05612a5e4bc8a96987b262c5444c3b931a206a544c70f15112a1e14e810a8e5b1bdc4fb89d48bc3178412f4039950e1cb2019c03900652a5e5428abe941b28344934a918b022a5a546c939104e24c2381ca91151a2bc2175c2eb065a1c0c61cc6391bfd30de1f685d8986b1c043814ab38fda2aca619c37507fa05145b34c3183720992617cae515ba262c3338ada94e729cc56b47139dc23b5c3908ee70e2530b600285b0875305440a44121814204841d480c48fd31ff43f44c1786ea0fac2cc4a89903e2a223f7c73f0fdd16ce60b85b28e273bf43894c278e7a309a615cadd0e1e1a92554c37515511f8e4bc87e29267295c08845b3926616ca0e1c1c30835246e02d8a29103e246a614c93d0d15309e32e8b60984b0cec60d4c238bf625d248dc91b0d26308630a8c1f92921fe442848ed897a19444764c1d91fa098c1d7ce79075e39ea60dca29103e287a607c1ff181d266e70a8adf1c1238744cd437f916a0dfa499c185033a1ffa2d9c9330b6530662a28930957b39e473d88fd157a155260bc18303321ffa371c6430dc530563fc859297d70a4c3da8bea96df06740cc85b10ce22dbc4994c139ac20a046b1461b9646256c49846038c360cec30182608fff1fac4ee84d70ffe304637b8264981f05340a44c0d86ea1272605c8870c1a17725bbc15916ed294e4188a5298132bcc2d786150351201e45c880711c5013e01a804e980f0bac3814c0593da27cc5784923924609825fbc6070d152efe30f882e890b121456e47138bf61c6438988ed88e2129c47645e187fe1782390cee11dce) (q (ReplayFast.packedGroup 6 0x2b642918adf103e285c38b80cf02622b64258848d091605b41fe86dd09120e6402a8ab109c604fc080807b006a097c1ee87da82632b5c09889490f8e0f3c41683cd088904c656a8131051e1f6c1ed81b08bfb04d41d943db806e097a1e6c6150361033e3e08b6307de01f2037cae50b0205640128add0846166c06783b308fa0dd41ed83cd0ade122c25984890fb61d040ff806f00fa00d43328ad70f8e20b456c87c103550f261ee8c450fb62b5c12f894512362b521dfc5b51439033e514852907660dd41ed87db15b2148c5968adf103e287412289830e2e0cec5758c0f0cca033c56b86e315a90ece49c8827124d0eae73c8e7b07560ecc577413595ca166c606413195aa05b41df83c90fc6122409a81308bbb09bc1314469933211a437182de8b5b2ce435e44898916122425a806488db209c224824508d915664bb846d1439121e6c1836088c31c9c3d886a8876b0ed423043e98b860fa42bf43cf91de0f2e19d83c195d61f1c1b7437d82b22f2a1a1cb7b15b10d0619d85b514350cf62cd825f07fe2902034c07d00d226a2199cd1917fd091650b8b9f142508de4c884870cfe162423c416f88462fba09dc37d143103ee322872a804b0094572898b15ba199c56d40899c66300a012c089004a2b74294881f1876266c0ac85810d920cec56c828f04d20ccc4c8898b17de04ec0b58375046e1f5424e84ff02de2b6c39e833d06862fe462283c107960f7c56b8a57048a043456280fa867b09a40b58375103e24e4622893115ae10240658945067a2c62199c81f0d922f4435e89e70bfa2c0211bcadd011230ec294881f14d205ac2e1816d06ea00944cd81590b022b6450386c9067609a45e8828f127231141ee83e1079e24c456b894516020ccc5f7847d13fa04ec11b8045007a221c44b885f15b61cf429685dd04de1cb41a08aad01860192296c6530c750d0656b88fb0822310a19ecad70b1a0e4c52b810c846f2b5c0d58bd5037e06f40858a57098a10420b5c9390631033631484fc811314a40448bd1104e14b2044cadf15ba009429480cd067a0d0404480cd107624e41ee8926811320ec2c0816b127215641ba83df061602244c8898b16221f54496408986ea312c0ac858115b20a3c50e86bd14662c042d6803108f2080c047808917560194116823715b602b456b87270efa2ab459386c497d307fc496c20304bd05ae41d83111272249a066cadf15ba0094147852902d6209c49c81590b022b642938b0f0a1e2f742ac8be907f2209c2968ad902b21c5c2c68b51125a09a4066850d16ce287451981e097d30dd44968203011e15ac116803915b524b62c08b010d7a1b2c4c587d504bd1566413892682d7009456e8adf15b22c3c5ee850f02da0a3c29488271272312c534852d0e2e05642c0892d066626444c5850d17de09a4493816b06ea0f84365825f03fe20442238adb055607342c68aad053e2b5c52b8b9c86671c5c4138a1d0d7a28cc2ac8b01006206bc199826905ae2d5419d492d88120f3c4964bdd8fba209c49c8926822707fc2af811297af1f046178b6296df01140218850866711ec23c854906651cae3958972952f1cac17641f39cf239ec60e83b3075607ca50cc0a70731280e4a48a9691df1cf43714201840223ba4cdc81f14311f9e1e88ef48f4b1cfc1b7455d8cca15723b4c4fd1a811b2632d86c79732285a35ec977143a28cc23d469789fa1bea346ce291c561dac4568af08ce328cc50b46559d06193e73c8e7b11fa1182316cbdd15c9187637b89f709ad154632a8b6e8a6317a4295c651094d133e7048e1c88c3245432743e5815a19c21ebce33180639621b1ce2906c638aa1d8c99b18050d5e5428c1486732b7c1648355069d0cde60980050c5d08a66a08228866702cc03242e1800a0752026c25b1e5e013216ec3311a8235fc114cd4b121a35545f4411f9afe0cc2046c08d0d2d01961d1807d00c904161678398813b318456a8ad718ee27a42c14025804a2b544138bf4809b3bac015cefb0be625d2012cad5127a14a404e83e1079e0f5c0b68add104e2a345348c4b02b20ec42e1852d0b022f4438b8ad9004a14a4413852d15b21c5c5e88c4b0b02170c0ac8ad502da0f5c1e783dd07c224f4587850f00561d042a681ff0ab6044c56d86cb17de11f43498a330c2a28744c6850d189a190c5b086e30b5e02b456b810d073e0a740968104805714a4413852d15b2143c587871717a216042e1815915aa05b41eb83cf07c224f40158a33143a11844c8898d0a1a111c321858d15b62bac4b98b6115ae02b40868333020d00ae29488270a5a2b642878b0f0e2e2f4462585810b8605645348ad502da0f5c1e783dd07c22fbc0f08479132215242198431045200ac16b8b5504c209a43218b010d26274c149833715b500ae294882714d20d3c5298c3b15ae133c56d402595be294c61d8ad704c2190c19c8bef08fa28cc28084fb08c214ac29882e1009a00ac56a864315ae05642c68adb15d62d84056810d06ae041c0df802503560a4c1448389083500ae223874103fe2d84056810d073203041cf82d7010e058408f82dd06ae2bbc008802b0c5a0a240248bd487632b74572898b0cce2b6a1c4c12d15dd0d5e1998ad486732b5c2678ada86670a940de829d105a2bbc0d8812d0c2a16ba114c3390746314c62a41138406) (ReplayFast.packedGroup 6 0xef25fbc4e10779195632a83bc8f7b086410a87bc85b70b6c0ea4aff81962bfa5f8cac11c412fb674283bc88ff11fc5c64be196de06a25eec28104551f8e32487e296732a1459c4bd5991a14f46454bcb9c2a2b7c7048b071c3a37fc31c8088977f136c09e4b2f95ae031c5974395953e2fb21b8c37107292eb63218592921b243408f4bab95aa252430382d8825f04bc5774b93851a18a25c8ce2116f738dc56246f3930a1cec37486f30d21228e3938bac8b1f022437688a30e02163c37f4b5b9dae3b9c77e85f3097a0e1c163852b0bd2125477b4b599bfe2c1a5aac6470bc12aee3218aba969f1c1c5a74b3992f62afa4abc95717252cbe053810e964f11b477d4b2595162a3c2a24b199ce63a1a583c5f901121bb43128e150e012b9e69b8d4b0be91a7634e82791391208e6b08d630bd62f8233cc265082e19e2301c1710c0515462a88ad69043208c0bf8b548fdf1ed43f7465382e2194a39cc821177d0e3e39c838e85d30ba41c747438e721d0a238c2e90e850e1e238838686e311c41b8475b97fa1d6a567cbfd1cbd2b165fe8e5c86430c8460042b3856630021b0cd8506c12b0e68d8bfe955b2ab456d40f981f22b52558cc0915a914de4ad8536950f2cbc56e45e58bca2b721e0c3c115b911862308adc94cb118456e435786ae2b822dec5bd15ad0f261e48adc947331245724a2f88c22b724e9c8bf14a5240e5228c3c83fb07f457048e397ee2b52442c9d315a91fde0bc8ac28a0710840c684f5125d03ee46080fa8533170c14c429792fe0a5a1f4c50307d100ce0648032850b0a1456a4647818e2eaa2ecc821120516b65178ad88ad7231447144d38e7625fc37c84d289c31384570407b822e078c02a807a8ab313142638410858714343fb413d827a009440f815f927226fa0a2cad714ae2a1c577413d95be2b64587855913162b944bc898d131e264456e83b3058600942948adb0ad62b6c56f8ad90a1e149c587855913162b944bc898d131e264456e83b3058600942948727027a0a644488ad70196100451c8885067614344838a1704ce28cc0a283810312053c0d7815f037a16b22b5c28f17de05642c08a330ad609a439e865d0c8e08b40ff88d117ba097c1c086ca8ad70cec5e18a16828b2b5c20081450bb104f656e872715be2b642878527161e15644c58ae512f226344c7899107660b0c01285290b8615ac56b80cb080228e4442833b06de285c1528a330216046408d8a57027a15e42628482910b05c44424a39905622145e149e78df227b2403c203011e08b22acc529004a2b74403865b14722b641348adf0766156416140f9850e09f452b80f8910b221432e8ada900f2b9440389e70b6d15665878529104e17f42ac4a4f854a042a520c0cb15ce1aa251cc7150e2e1fda50cc665020d27f66028ef493db2b6c32f8ace8d9316042b642c395ba009429489ed15aa209c0ac85810d921c5c161850d184e2b6a161c1590b021b2438b8a690fee0b0a4f6cae50b6e262c40389e78e920cec32d42c395aa309c56d42b985860ae24c0c4110215241e14986a4860f0c1c48349438fce3bea499c7c712850266068808d81320232496c18b0312097a2faca4f0be9246e51c833a920f062c5f848ed898e131413148e78f721eb425247e78fce3bca37ec9ed1de91b4e4188a128ba735ac37e458b9de63bd44f98ef5056e1b4c4f6858a8663174c19842d985b22b52427c8571722213a469c581160215b2448c95b1519204e2c088e68fef2f0c55982608f7f252451687be8fe72c045f747e3920e1a8a3edc4fd0de11efe3df8b068f8b209c4ad89308f3717cc2f488ec8c3724f430d44a78be6129a35bc7f70d6d0efe1df82448efb318c196472b835e2c0c0d642b5856a2ffa394c045110d1c2e5ad8bfe8ddb38d460143bf94521c5438b8bc3077d1a0615286808d7b1f040d6432f87d60cba350cad919fa079c196406980d20e8a166c2cd0db9194664681291915129e25e85e908e219441c384a7058d19fe203813a8ca705ec30c448389062c9423e46458f8a1aa231dc5890b2515ae2b5833b0bc9176656b80cb0a4e143c5878a5702160a941b7429989fe15f41f682990bb117f62198b0111a21f722f2c727165d04f608c811b027a10422d6ca57021515ae32c881289631fcc44888568713322c0958388891b1c5419d8bc311a5122e286865a89132b941ba856a88ff09bc3db446d9de63bd415b84cd09961792222c1d505d50f6e128825d0d421342015ceeb0ff61dcc76a8ed10aca00aa1e7cb1304b61fea1e6c83104890f263e3879a8687189c775431b80c60c6a14bc7290dd908de23f8b5908f1070e0e1868a83631634223413d82aa04f20c3c9f7052d05be56c8cfd03ce1742066cce915b233f40f380cc82db300c3858a64819f00dc56a4025804a2b6a037ce1d011100d61b780cb15cd00960128035019e05640b6852915b2148c56f881f00de262a07cc0f915dd05b62948991084608dc4f38342827f061c60e413192662b5a067c529130225dc40f834280df15642d64035804a2b9421185fd004a2b942118529006a2f44236403595ca05b40128add0846166c29481590b0201bc1d983750b8615bc3a0820303fe00d40128ae50846160403783b30b3615bc0ff820306ea2b6429183c915bd00d60b7847d1466140424584b30962))) (q (ReplayFast.packedGroup 6 0x1f5e1aa87d6967322fc59c4af389761d7a37ec64315e50d662e688b50cd50a2e3a086a483d30d6456b840700c2272452b828b053a07a437e8a7298630b5c4eb4bcb8812100414d4b1d85460cd254ac2cb06aa0d4a2f5c83d054a2c721b2c05d04bd09f66b08d630bd6304c13e836515290d6e45a835a920b1764304835d18611f5e16483508bb317643eb43638eea2412150c08917960d8c1508c130dfd31d65f486c8959b2524566487190e20ac2639cadb15d627b2078cae50e6610e2075c0f101d531c604880c481d703ac1154c6f95ca262c33340e781ce2b9456d898b0ccd31b63da87a683d707ac1314c6b80b21412634c05304c5319e057822a98cb1a040834b8184fe08aa58ec2550a711e4624a8ef68aef098c1ea805906a50d6e4ad866085072b54326845281cf039c3da870f0d4a177c5c08ada84ab028453940e78856039c12a8bc909d22c2212ac35b15ae2b5412a80cb00c2147414182bf0a8609ac38783231272209c1d987bb12520ab4441881485070d6c56b8ad504aa032c58e8adb0c8e101c0308a490a3a24e43c880b70a8628c413585ff124e0c644958073107a0a942bb863084ab10ac0738255179213a4584425586b62b5c56a8647080e10ac030851d17be095415f8c41028e2fa412f83a902ba1044141425595aa209c28e835b15ae191c5248061080e039c12a85cd12721e4405b814714622144309869304be09ac2ff83b2828f065c0a34791868e0d4c40e8899055d095632384070b0210ac030851d0db21e4462082548f23292428e8939104e28c447f8851016e184c3c84b97815202cc0ec432985560b92141c329065603da13fc28304fe098a3cec1ff0f392bee0f383328d3b2b5c03086ab06ce05122bbc0a10aee065429c41e98d3a07a44e4441f8236107a458c8b115e11e460ff82030f22097a0eec16303b92a6e36186cf17022b6a47fc34706a6207444c885890032b4c56d435b81ce0d6c56a880111fe17344138a9a91ff039c2158c669003160421587b51002173456d87c70bbe20f4386870915d620dc30c48018ada2b6c3e38afa882f197c20b8801155623fa5a1cb23126121b629a886c95f71d04354435b88560d6a51dc83115f50d6e1ad85cd01ce319a48ec59715dd0d6e215835a8faf205403187ba8bff2e5c46082ad0a6a17fa1adc0e706b62f242748b0886b70ecc07388c3117a2e5c460881706b62b6c14d83c90e762c8a23bcadb118222f440b829b00e60f221adc58115b6292428e8409123a257c06d8c670b8e17043eb83c915a6111c3938aeb0b1a099c51d8b3f06b611dc62e8263046227245a1881494772b6c63383c915d6319451d85fe98cb160456d85c70b821f5c1e48ad3088e1c9c575858d0c1220544288857168628cc1b386ab06da31746328aee98cf1f5c5844c658462098a202c59708092f260ff82030cd11f5e3a087d71079036e05e80db0b4511de2c08477057e0b042a3896d100e098c12f80a5032a05224d6c73b135a01cc5e44c5f89ee18020f4c1e9055131760ab8547016a120262dc19503fe05a41d44bdf817a036c1a940e781ce2e124b2cad70c8e097c04f8115014215023d5c0bd01b60d2237ec0a107a915de62d834688a31bf4779435b80b20d6c3dd40e781ce2b5438787b515b61cfc3524255857e25940a3c19504bd039e1ba8adb0e7e24e418785cd117e29243878a31104e00d41fc83e30652216412a40df95ae15dc2a38147028a0a8c08580e701be08b212ac82714621c3c4c58abf143e29ec12a8a4308a21c3c39f87c7151a2f7c3d3445195ae28c4387898b157e240c50f8a8114f6105412a8a43115a2bc43d587c308a1316e05b825f032e14e2612c81f16bf28a44bc8b5e8cf7264c40d46778cf62e9433b42418f621a9211fc241047e28725c8cd6b06c12dd619d848a91db3234645812911d9279e4c88a12844f089c10c8446836315ec0d848ed826623b41c444d593ba2dd44ec413d95b62aac4f34025804a135445a813c848b29345c84025904e13540128245146614a456e8a1d0482300e4608bbf8676300a50dca29103e28724d7c29311091b0645e88c10676152a26dcad50c1a1b04359424595b62efc26a852915ba22f4460833b09b609144bc88391646286c57589af1711136e41384da93b725b413144db8a522b745df88bd09aa230419d84db0a962fba1e6c33b079912de25b8ada89ab135426d85810856056423d8ad9177e309456e497f92fe1be44ed4c258a3a2b7c2948979117a230461248e395aa252447144db95ca22fc26d4c59837a042a1c5cad518c60e2a62bc01b0032007447d4c559c6e1d6a628c30715ad02766308ad515ae31dc04e89e9189f1bfc31b8ae6989b0a3406644db89b604f2624cae50846166c2234c4795ce160c31b86fe987b1fe45f746c78d8e284a003c68d000e2ad261bc7f910a130c63fc885a95730a3c55c42258a3e089436a4c2f86161b2a471c8e30559305e56f8e130c4a30d2112c1f7044930561828c16981b1edc1368b8c9817252430384729813207c5014c0595be385431c806e92df023412f4247851e25ba112c9db048e089413245878c5e000c60943878b0e30da163c387058d300e4138a1698030284087496987ce25a247bcc1d03e623da0fecaa103fa1ffa5ffc6590cdd0e261c48c8c865f010c1974bfd9d06) (q (ReplayFast.packedGroup 6 0x20241ce42298452047a295c52b094e1dfc3c885e892af0afc15d404f809e098a49dc8271539115e0e18456922f2b6413187c1014a0762482cad90f82098c0b181d891d71c5438b844e91cb1f941314669917e19aa1b2c66906c917de57088bf0bed229e453893915c1229e45388bf15c122c619d8240914f17344138926897313d425c489991ca2b5a443cad7022a300241ecadd0f521f0c354480b851208ca253cee11dae3b9c3908efd094d201e40e8b048fef2b7c29482e3068e1f865a3834889431fe4224ca2909410b9e224819797462852043c197114a0b9a041c08300ea0e7a03bc08700ee0e7a3e2cb23178d1e3e38f8ad919fa341457d47099a7e2b6c6ad88ea8dcb209c52c46b595aa193449e841a8d5b0a4c3a086a48d5713d40ac87c1031a1caa349ca33146206ba340cadf05aa0fe45c580a711a118862d58c3e8c270fe4304c2d500f916162c28b8084530de438f8d05066608a22facefb0bc317cc4ba45d986762b422e2c897162d080656a86490402106a2dbcad7022a310a2a1cd4d0be906fe4fe8ef2813f06fc62c408f811e027a29cc25f0f1220a2283cad718f2258c37544fd95aa252429d44f1884216a446a44ef9bfe305a0f6c1b5117e166c2ba41eb9a1e344456c81ed03d5131e05686ad020d11de1498b1488eb0a4c0ac81a887531cfc342439395ca232c2db438d9282232c3e24387873e102435a4331851e25c2184c7b914fe1b92165c81f146613d45d9412595ae16a44478055053a049408542c392762b8a14ac3790e3e3414199862909fa08a469b83311a9508c65e187f704c107a62cd82d50cfe19a20cbc775114e0b9a029c053061e20ec3c78ae50856014c1868313061e20ec3c78ae50c56230c2748c7482cb030c1a44161822a104406f82cb0691057e1fc805900be0bc40324113903a057a080c643175d014e0298c6f15b5039e45688b0819313c42e28295070d027e0ac8aa480e7024c351405380a62b5403987b5013e2b4456d409f8e1a1c2415685e080e710ac2e6887480a7014c039872715b501ce56d8053020224e4039809f1186249a04fc0530e7e160404f8ad70e8210ac073856d019213cc62081e915222d52064c0530e82160404f8ad7080e10ac039851d019228c449c873d0e76040403080e71252249c45e82ad102e099c304881515a62d54443888307520544282815d12da037a080cadb0b9a10ac2c080530e821cfc36c40df86da245a04fc09f06ea230c1d9409f80a6027c59540bf881e0b0a04fcadb00a6027c05f84090a3a10ac51889390b021d0439f89ad00e61cec39e84470ada06c445e82ad0b2e170440b85d90c12205456986210592037c27989051392317411883d481bf30dc443836d06ce1aac577823104c6136462e40c9832a065c1ff8053013e13ac2c080530e8210ac3f0856c817f24e44958476813f16043a0842b0b9a15b439f8ada80a7014c56a87b50e1e1a92029c0bf0a3a027c02988c301be201c56b8061071a05ac1a340bf813e201c56b806114e60a9441e409f900e101c56b40538202201c56b80df08ea10ac073893902ca131c04f881d0d96058405680a100a6150c18c829b04d622f4460888317b60ab2029c81d127214742158a3115ae160403084ef00a60c24349861310a622641a982c904c6055c26c847a813f131c0b2880715ae1604030842b01ce14741a380bf019220f41528a7301420e4c5aa8113013e111a277c42b0d9617042e3858115ae01845aa811312ca141c54883a903622ab427782ab14ae293c28f416195ae018453982a5107902fe28e880715ae01840b280bf098e171c080858108ea10ac07381610a722ca423d8a91015e02846348b548a73136426345078d962594089844682c32b5c539810d053a046c08b841102ae11ec23e81611015131e0b289390a3a04042158a3101be201c56b806101ce1c3c28384ed104e13cc27884c70a721b2c5c28ad700c231d424e8bf90d26165c1c981450c260d4c1b388528a7303245c286cb18e9131e53982a506dd131645a8956817f02fc20a4165900e101c56b4161898e05940b084c5082231c41314101900e2b5c21580e7032e06545aa40df900e2b5c030870f0802032c06f87af0d020634632810106ea10ac2e6851d0a0e2b5c08c811501961004030840516ce2fe4481853881bf0dd42e6851d157610ac27684f10a0e201c56b80cb08021c3c03080e715fe037c41480e302160a941b740df88560dcc1f3858115ae032c20085cd00c22d545f4815101bd2aee4038ad70856039c0cb819516a9201e41e87c715b51f8645f8b8e8d032b5c0308681021517ae28280bf817e0d1a23ac70f08e9178656a8abb08a511d623a87af0d4911d64bc8a2b08ea2b6c59c44758d4a1ed456a84750b9a30bc2f081e911860eca2f0c4750b9a1ed456a85e1185e17aa2ffc2d710fa0d1a194c2a5065107a656b8c410b82171c030842b01ce147408981b1147607a43dd45eb8ff22b5c030840715b6134c2ff816b0bd517863528195032e30bc56b842b01ce1ed45aa8ad488eb11d454288bf14ee1f8223ac6a5185e2b5c03085810856147414987b515aa11d42158197032a2c24073842b0406178223ac4ed09e611d44038939104e30dc3098693161210ac07381ff0bc11a4e06486928e272f343894c2f87922b6a1b9c373185d) (ReplayFast.packedGroup 6 0x2b5c32f895b0f8e19d22acc55914ad04be0a0812e8d1f117c53045b58b6a306a345c05502211a1618b89448cfb142428d8aee885b097c2168bf28bdb0dd45a245cb95be101c16a8b8a8b1f2b7c44b869889af26e41314395948a0e5207bc0cb01ed12464c582d9948a284a142c17902e209de4c58a451329085e54f8b2116fe1a12109c0890b1e2274714420d854a177a103c70d1029072e30a832b10ad031656a82070cd6297c434881d042e20bc15682d904261eb43dc84590cd21314062884515ca2d745748a4f15ae217c4338409146616040e581590b962b6c3a0854d133e2e641068a9906de237c3458ad9054a03842488515031a17b403e8904842f28040624213818a280456a80c50cfa0a2c10b4207850a2b5406282d90cd22b9446f820713e627dc33e87b90f5a1162103c0c513fe28b456a8669018a084c5728207118612742cd8aad15b60b6413b428595aa19a4062821315ca081c461849d0b362ab456d82d9146e267c4d282778b96135c22c86f70f5a19f2109cad50cd210ac572420795aa20745fa40c595aa0314109864304ee235c10386070a1909de56a881d17e9084e56a866915ca10ac06284f51326081c56a861508a6056427a8adb0cd6084c14987cb15b1081e56a894908e6081c56a89490cd22b9440e842b04ee2b4442d8ad502b213cc3348ae50b022074329866b117a072c5f48b1512ad09de56a84fd0cd622f456d833b1135084e47182131135031656a866915ca10ac40e894909ea1a4413b87b90cd6297c5748a4f151e1a3c433885f15ae162446c815911be2fbc2298285110a238c56d80e10df22d5c223857515b2171c0c681e10f9606b4108820903be078c0f287c1141e028406246918b962b5416c84590f5a1a4421282170e822b6c3e186a8818b048c06245cb89ea2b543348ae50856172c4f88adb0dee2a6452f886710be277a2e5c42504da192448884530b0205644c98ad9031a172c54588df17de03843e086b3135e15ca10bc66914be2ba4433885f042e2b6a348cad50c921b3414242d992ba297a0e5cad512920b643348ae50b0210ac56d87b9112a1eb452f8545153221a442f886715d20564149881d189208b41be80930f1a16bc10b842503961a2c37c8619105e1e543cb86c48d172e544ea89f30901085e37b8ae50b0210ac6248447155a1cb45ca88de840f003410b86910d162b5440e866915ca10ac599858102b60aec19586e904ce2fd4156820711362b6a374c2930f6a20ca348cad5103a194a345cad5103a099c30c8ad50cd22b940bf868b08562ccc0bf868b0022003456a84f30d2200ec0c984748d2305fc56a894903f619a4572881d04ce10ac568885b084a1bd456d8aeb0a1a1a42345ca45177d085e1338ad512921fe45a384fd0fea1ba45a384fd15aa25243fc847315b207ec345821709b60c1c56b42178fd625244cd8267103e085a345cad512922d1c0fd868b15b2099c27e87f50ff211cc40d8ad51292136c628481b8fd626cc46c881b16291ba640e842f087607ec42d8261112e10943f586e9136623645fa42178fea1fe442d8425042e1ba41308805062604d452289d8968f2b544a487f908e600ec4cd84f5002200340c9847496672b544a4847315a313d44c94a8f92922a3c51b87b90d1d264e5248c3c81fb037407e8478900f257c403413595ca10d42e6813490ab215442c491d8b1a2472492c15503be1caa028c05104bd1b2616b899310411b0e0c6892e840b1b2457241f9840a07e436148e191c22b6a302c5810c0a2b92190c3211a1e0acc5288ce916663442472c7b111c905860b08ade8f272e7c3c947f195921fc230dc8b50c35188615789248a730cec3104147828e14e2292c7b117d508a629282288bb3176456e42a185422b7a53fcc7515c9234e4698ae4847f08fc6014891916a2242301c1790c0525360b88a7e88ef1ec423b44758f6a11d23fbca450fed0c264a683088faf1f5c56f4113916a044a0d8c1b115c909061208adc956710f462d4a7585fa317a3f1c7e315c1129e5ad84a691471f1c45148b7916e2aca2efc5df15b9231653a8ae4898f0a9426345ff881217fa44dcad115b919ee188889a8627231433d405d86260172595c8bb184d20860bc882096432c84572401d803a00640f54ab18046007c0f5479f80861e7a3f8c71706761c5415687f0907f28fc41f441b88360a4c5584b29855a311258bca4518352c565228c248d67120435981ae876f0ed41db402d86a200b41a343a987522b92587cb4d07792bfe5458a8f15e12bee1ea8ae395be0d3c58783508cef19dc572471395ee1c4a55dc8a7123310ac43a4843867609845e188148cfb2114212884303f519b633e866c91cb1ed45f588e48d6700c448c424995aa09845e18607049216c43594aa580b210a253ecadd06760dbc15287c714f91e963d28adc95232b5c200806114d921565b5885480531f041318029085129fe415833b105d296645a8890949f257c14d45df8bbe2df41b74a17851e05641238b31034d065e0cb8a1686530ca44fecb3103a527be4c8842b148a261a3f0cadf0a4601843f08b8a8cc310241fc8660935b2b5c203810892eb2b6c3ba8727096d139638784e492e306040c185a08b472b7c20485a3161e0d3a4b2c40907fa24a23c8c2a515ba27bc1b742db988e0b6c37f45e985ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2b92008c01116f9054600781508dd3209437445d182f2253227cc81d12720ab427c42e99aee0de438f82b30f1e1744174848711462e6a4dfc81d137d2e963878a31032d2e8e2e68c14914733f456c8ad718f2258c5f140cd856a33f41908adb1736228c06648c3904e230a4d9c73513652e8624382e8936726cc1744b9f851a1c7a451c28d06f231e44518c62973735146a084a89333266419d4b8995b6352c31b8afa8ba3002c6a287348b131f1c51741f3864234dc0058d430e6907c62c48581118907be0f981ef03e20eaa2bdc0e10d650a1e14987ca80ef2b5c0508077021108ce2bd82870465150e2e885428427384c70e8adf042605b46ff4957928226921cac5a907a20e520e9c2e30a522b640e98b3112ad0ca656c82a505560ca210cc21915bd12e625c8364954f07fc55344e5978613920adc15b17122b6a2a1cc4f0a85289605b87f2811f00540068be9011d021e5218086846b289411a43358546165c2e483348a8f02d42a3452b9da23b5448485f3097a14ac1634b9580fe16ec0864b4d924a10423d4c7a90d6524ce3838b4c885b064c21647a981c211ea221c93315ad052e67e832100160ad46a2873515b22b546318379019a35042548487071e1d543ad8e371c4229345038dfe8293052c0ae844302911e9e39387a90f4d10e657282df087107ee56a861103f503de07b8ad482db30140b6808891172f0c44549458e5625140d6496f95ca0dd42e6857485e30bc44b7470195ae028403b810c8ddb02243768bd30e012e3e29182ee970f14a45b24b8195ca16046244b7d802a2df25bfc20317d22df615f8c3296ef2b7438789fc8e8b1d143714937929e24da2e2c9490b892c6e56e8aeb07912bd618285cd09d9157600a80130ab9125e030849693fb2bd456e40f195ca03c45d28b1a8b47168c56f47878f0e2b6a485ce79121639ea172c9fd05c91e4e27a8792954b385456f82dd0eaa30e45264a1f8582098a2fac25b0be926e629484288d3720c45d842ef95be0fe417742d195c2173c34d8a4916ed045656f840105a103fe08a80fe93671c2424340cf8f62033a4a2cc2115a915c62b88b5d088d1e760bc817113711e4e21589928a5f2504297474b8812257c53941cb9492072a055c153015608ca3a3c793143d1c2e38b86188d130ecc46088bd13651a1e56a86110f6a2b3427e8bc2880b149c202458f8f5a1ee4578443d887a1e7216ec7470e962f4c710420b841631dc146870b019a0b72105c20b18f20a3438580cd05b9025e40f88090dd2025a11ecb2b017d0866030851d068d082e1058c6306f21c2c06682dc84171d0456d8ad915ba1f1c3e882b505ba03341bc8c6115b22b6c11e820b15be257c15a82dd019a0de46308adb15ba1f1c56c883b051e1184522858f18ae086211ec94517d22b743a0800107920cec38a8aa515c1082e5bf8d4b056a34dc69f8d551aee047c6b58d6104160b74066837918c20a3c56d8add0f8e2b643a086a907922df438a86890d0e2e040008be9006e19ec01981a9146608f25c0c33b154a2b825bfcadb15ba1f1c230410584be0ffc082462986f218a25bec74117a20f2415a8c79189a0b725b8c7410d512dae030840114e520ce2e288970c1a20ca10ccd371a7e35dc56d8d4b1aaa047c19b8d6a842b085410c81a896b70b5c26a4b55817a03741d14b4b9a0a0cca5a3cad717fe09825a2cd77090d0b766bb82dc8dfb2b5449e86fc96671f243ba4a6195be00840118a6096430b245b8459f8126167a58fcc2915a9275e4eb8ba313a92bf656e87c70d512bee6ac8d6e95d3194419b406f95be384c312806e95a30c946ff4ac780f2022c1cf4aa582e20ab437147a78f861e9a4ecc30f13b129e61fc87d694c30fe448841db82ba076a34ac64d0d29297e41d88310b9523665f38afd11b10a5667e8ad919d20a52251c4a315e229e453b43f587ea2bba495c29b127a20e4156892a8fd71fac26a4a37948a20c450e49f3904e312a232ca2b08c927c64138b5e926f24dc49540b191821b8a055c0ab016206ba10bc21715c90b4656f82d11715248e4918ad893bf24f45958b231349248e29182e489af2b7c1ea852318d6135a04bcaab1656248a04ac0970129276641d8c4a93730cec49749b38676267a4d7cadf1c2a1edc3aa49a592522e6c493499f904e28a40cb42978e2a0a5a4abc52916950a560f38294925f291436944678c22119a488cadf05f62bea46cc70f18d9235e61887f6887f252421f46778b12160433b40b3946202ca461c44f153922de4138a9c89e713cc49747398e2e1ce244ecad903c62a9222dc81d08b5223e279848509d90ae615e82b890932b6c3c38848910b30b4131485b8e2a1f1242bc607163d0b1615e82c48e9f25b435945a3859e168a33ec827126108864188a4e843f087c110874e84ff09fc42b827f04f219f242bc67d10a709ec13148458a5229143dd451395ba1c3c2894833970e214a417c82717b11dce3b984a6842702241098e2a8beb3bac3b785f482a3054400b8be90b0225b240dcb0104be0ffc365c2bf0d9510762cd841c902b0ab40b5444197d2110424e41f78daa07dc28f47f58846223c24047958b12160457088bf0ced081e0b88535040d1bd65638ade8dd3263445b40b3904e1b3202bc0b300ad1b3638781968d33263441b8a1c8d232b942e48ba08ceb) (q (ReplayFast.packedGroup 6 0xdba3bbcd630f0e35823aec02300421eda0c0c18103062e320cec19d033e2e323a8c01900361eda3a5ca071bfd1bb63128b7a8bf337fc5ac85f9159d1ac65338af68d4f04cc23f44e3854a138a019c18b00650b0e3d98a2705851a56564891a8cc71454318c4350b5918063938a408bbb10bc522829713e205c440a45ad831a2bd22cacb8f15bd021e50e808710b1045615681148a230ab454644f38dda396217acd05176108764048a4513ba087417a44df861e173448c44d19492213a248c71d10a1122e1878600890b2914245446381122b3a21ccc171715097604483b111520972209c82712ad0f6e2ca840316390c6e5f88932834b381c0d2420596fe0812157c7690fb5028e5148adf189614a444e80a304c62c8453c8348824f30ec3cc412595ae16a40938124850704cc3db425d83aa311a0edcad707fa16f42428015125906ee0c7818d092100e645f80388373166c2118574834b29345d6418783be076a05ec8270179033e27a8ae5085626cc05c8bee817b2b8449e8063034a02f40da86951552249c20486b107b22b5c26382ed087102f657080bd0d621a9c17681ba817b2b840788ae1127a2b5c4b28063055e06e432681a50636104c4b587b108c6097448f8adb07b6018c3d88ae1127a2b5c4b281b9034a0a9414182af08c6097456d87c30ea6247c3df811310fe21ec4a889f314d230ec4a68261152e18f405e8431086619941fe826916022b1432c865d015a0dd4393805b021a041c1518a2f0d522b5414987af019e046c496829903562d8c0ef858d113102f60568c150eba1d64318874b07c21ad42c081290aea166c4eb81870a22120c13280bd0bb90f6e1ed871511350f6e26882a5152e233405683db09bd134613080bf0fda134412686a289bf29cc331448595be13cc4914463927a24c445e88c106760902194ca4514d10abe57083b30ca622f419d824085070a0c3bb85cd15c224f456b896500c60a942de87bf0372306c3d8842b09ea22c43a98adb17d621fc434887b12a20abc26f83df0f120ca426385ad08c61d445a842af927a13b4242894d1492072c1578215161122c649e8931117a230419d82408eef2b840d286190e2a09020d2c1a504810a0e570893d15ae259460d864d054a1ec4031804709ee22c418385bd1746173418285a517560a0c2768601090a2b7c0898241140a1c5431f82ad151a1e643a980ad017a1dda458c3b30ca622f419d82408eef1f042b94695836a24c20ddc93d126222f445841b9837606e434a475395ae0a940508a730c62048c35a40478086011c58f47518eee1d4c3a88b3313d6275a42ec85d10d224a260dc18f04811f8656f82d5080e1f8260bc49b093e0b9260acad7098e28ba562c4c700b62b623ccc33b0f322d8206ec7c90f861c0a05ec0bd01ba0e6a4dfc8cb137d1136519844c8327097c0c98330936726cc5724abf92f62afa4d3c8bf14ed24ce5bd89a7158917d638389331d120ef41c285f4879f3b44499870715ee3a2476a83ce8ecb382470a83b11c3a39645678e730eca0e147438e89180b18d47328e6c980713d44924c01943625e25ffc71514292fae56f830f0de92d4654d8aad0939206e703881a8d2b1ec434a49b1851e056427a81b3831a06ca1cdc39b16a20e824d5c9ab13622162285c7890a0507ee0fd850a937f25044df4be79c1217e2220c30308812f8e27a8bee8ee7189c7758772926724cc5704bdb816a319a004ca4300112a56291806108022a521abc94906ad2f6627a8030979b1b1419486ce8fcb063427b87e4979718542b94af589ee2bd2533ce6509c118262cd86088f6f1edc53348cf95ca233c4fc4bc798aa2d243ad46458f5a19125d6cb7b158a2d265e98e1c869b0d345a483488a6b2b844638bac822b14d43f48260802b2b7c00b801511a20452345cad7022e1a2a43bc4f508e9167657082ad0b3921be43b886f10b12efe1ba8ae115ba18b456d4ac38e820a941b7437986f22b0c67e862885cb0b9456c4bbd8e1e281c56c41eb8dfe07ac34b4b6d8fb6047c59f4a7994f22db442c46eb95ae31dc4f486ea9763079c199402b8c4e00aa49ac953126a24c25d7c1e70d2d29e656f82fb14f12afe54288bf157d28f60f485ca859b1f0416683ad8f820e9c1d68b628cff166c16a867e8c5720ec3158bcb036a22d42cd8a3c94d7018c5354ba18c521a5a5cdc2ad06312e0e156866a96fb0ffc5c0413b82d2127c09d825e85e701841794b6b8ff224e442c4b3f9a961a5a23ec481167e11f2596cadd0e7e0dba4d9cbe90f1d0a361468ac319fa2e4a392c72513652c5e005871f0e6a2e245d044a392f6128a19fcb9f067d2b1671c8ac4959f38e4567475b9c721d6a560ce37159d0b7656082dc949b2b0471149cb949a0b7240dca4d1c450d866b68360823f35b408f43218642350a159c2b31a851c7e1598d4480170acc00546f193961bc237dc9cb0df51bbe4e58d4086f30de437746b786f21c7a146c28d0ddd00a60148ad885e3199417843b5830a0ed435b44f3965a2b7c177816911a1110621084f285ff0bfc40d440b88822b9219ac40b0669065627a8b82829306540a4494d917e00e224bc49715b11b2e5b58ad685f30be436548a393162afa3c7cbbd15c9180e4bc8b16840f05dc103455d82ee180a273c4e715ad0dde1bb855c8e8b231c3a245718ae2) (ReplayFast.packedGroup 6 0x21e6308b1f0d6a070c2c58251010e3b440828e2b0ed611fc42080dd040104160448ac11ce21d8c3c183850eda178477d8eeb04b60ef42708c35188e19443278e831cda393c72c40878ff2028a042c0f50e4e090438b82ad14ca0a9449e8c1b0f622b5c20380610a02021418385bd0bd20bfc0a781870f42098c3a9867c810b19343d8804701ea1c9c4a6892b10761d4c19c87c10ae500ae56a805b15ae018420381050196221c4588ae5053219ec1ba8ce914a231e41468d77162e1c7c5c4848700662a9470a81e707161da44868bf1010a37fc7038bc712c6318c56d8d4b1e5e3c0c7328827127233f462383b10bf239c43b1812d03ce33a463c828d07161da44868d4b15b62b5c56a896318c633f462383b11cca3854528871f1712121c5f88dff1c0e17e47388783162e2a945e387631272209c02d8061080e032c443872711623cbc781899f12f22a4c51487f9052e25f416188810e2e063c5b5808701460ab415284b7015a150408b864f024e3b840158d4b15b6318c6238c350c9611fa015c4e1077a0f1c01583bb1c9e1c12096ced1025a3b847278131031e06242c08647032e23442fe825f146623c41678a1713262d941a78c53176e149c34e41319cca1e0c1c28e591cda0a3c62b87e70eda17d42f08c351df6060410d8eea825b0dd420385230b3619fc4a58015066a04ec1d681d8824f1d9c0b0410599d2294463c828d1aee2c5c38f8b89090e00cc5528e1503ce0e2c3b4890d17e202146ff8e07178e2b5c56a896318c62b6c6a588b11e5e3c0c7328e8f19fa311c1d885f91ce21d8c3c18b13078e1a24768825b0ff63b5457b84e1186a1d440c0864f1c9e2672042ca0715a900ce5708adb006622c402d81050109026e57285c30afa06e2042c81f06521c9c05e864d15ca04dc3d88ad7080e01841208c1b14ca1ad4471809b054a30ec09383e101a2034c19d80ad11a610145808acb0f7a2fe4095812d09fe0212082c05b15b61c9c019881f065202f43d88ad7080e0184300809b8e4e09045328717182a0ab4093403380662b8203dc581051e0564478857b17dd00ce02d88b115ca2b6c3938ad515ae05ac03084070196207c194829900662ab42c6859700f62b5c203806115b61c9c38b818f055a30ec19d85110dbe25744a880ad098e1504354811b14ae1ecc5b182730a1e0d8c0eb407b9136177c10684c70262143c3a68bcc806722c4572805b15b61c9c56b8061080e032c4cd80331272207c1948299148a026c02d8ad700c2101c06588870cf622c457283750e2e063c1568c3b067609a436f80ad0d96296c082839911320a8c1d6815d00f5026e2a586d3089a177c483820d098e16f45ce868b0dbe143404d892d06e60af4524841102aa1f2c02288710ba9026e33d8375080e01844928b4d05922d540328373004a08dc04d825e80f70d140eb403395ae018420380cb110e0bec02185010066063c49283d500f6287c19740338a02010c56b840700c2241c10687cb0b7a053c019416b948a016c4188329053605ac44188c1117a0ab411f833b056228cc0228a16817b20c405e421386ea0884570413f827e1c541e440f58e5e1c5412040bd84821c544a6405b95b6016c3d787271855016e7328e4f1c262b7c10a86251bfe352c56d863719d2294400587371aee11c43aa84bb01ea162463c828d0e3e2e242438bc516f639c43b1821315ae0ff44cd8ed115c21efc40f87b103ce22c457283750e4e3cbc781824108c20ca441e8cfd0e2e0a943e480bd17260ab428887691876049c4a8890d067602b40df8e0704d218f470e80891cb21e0c73683850b02016c56f881f0c9a291473d85bf0c46116441f8a2310aa0fec50188db136a087c35d405b9d060ef412d876f0bc23bec7758ee10b3606e421e8bb5148e016c60b4223991a322c32886d70c9d085656f8adb01ea16241098ad7060e22c457283750e4e306c1e7821507c203441808204842b03d43d88ae10c9a22c45728adb0e4e084c2c48adf0a02306c0238461054a0f3c56b830707fa00443e682150ae6088c1bb8c330602097c1608c0f0f8206dc536421b8caa096a107cc5711fa0ebc60e864f0f82249444b81ab14661ca207ac0f515be207c5708adb0e4e0ca409fc4f90e2e0f2207ace651c9e33a45288c6306f235dc58b871f1712121c2c18dff139612ec7098bc515be18945bd8e710ec6266c76881e707161da44868e071c3a02243c183851cb22b541098ad701960ff42db896318f22b844588ae506ea2b6c6a58f2f1e0633f462384ef09c21c141de825b0ff63b541dd8e791cf624542c0828f16e617d47708b810372086c10783c301ea04fa2c1ca0715a90f3e5228c0084272b6c39382130f5e30aa109cadf15b633f46bb8ce914a2079c41883291d1e1c9c6a588b11e5e3c0c7328ae11c9e088456b8c79051a1c7c58b8b89090e2e4c3b4890d05ba1bb425d8e710ec6253456a8c6312c6311c2c18e09042639643c18b13078e0f3c3938adf10620ca44a68922879f13bc4cd83ce929b09045fa87170559248e5038ad483b324b40ec46ed9c262b7c5f886ec92371c5c38a88148bd30b24530438795be17a41c349198f8e2d1a458cadb00722b82028c8d100a122a62948693143900ce01982fe82db382470e816c913b16045d4487f8c4a301a43dc50108fa1e842d44809831e))) (q (ReplayFast.packedGroup 6 0x2b94399839283bb1f040ee826284531db472c81bf1cda0b1c5fe8228843f264421189f88403080448485f3030e087c163425183ce2d2a122c18706e108fe0ed8e6d081a07a411f42419cda06041eb40fb83ce03ea11fc76d16260132113ced5044d08a64498186844f3b4410089090be6061c1b8821f897a08163b88205092a3b8210dced5040108562f88e85054d083e74183ba840b096c3b7420184b63bb20f4ce731d11076e738876283b339c4744400b80161cd20e1cf2d16f106fe797871083733cbc38c41879e5e2de20b5c0930ce5058652d838682ab0814572414f8b920f6a0a5c4f5089905261ab8ae0827f0bec54a413b8bd22b7a07ac0f515b904c63228adc825b07fc0a4411982321bc2093c8350ab9046e18d86ec82330de43774117974a06ac0d38bd10ce1041627a87890d8503ee19f833281e325e45108a3f143903a625d876080b737fc02d40cf80c60b92066c7511869031e2e8850c817b2b5c4af8b4680f71bec2e940399bfe2b7c7098625048900ae5708adb005600e2037c507175d00ae56d872700561ebc615405d8e3a179a02dce0700dd00ae572805d00b62b6c03d8ae50056063402e805b01d210d42cd8ad7188213dc5728ab90f3e0ffc113407b8056145431880c715c1016e5708939005613d402d8adf103e03a403d8a290ff22dbc50b407b80ba01ec015818d01d2033c281405b95b603a403d802b15ca017416a84350b3614540c684f50a06137c570893900b62b5c0f48169029e12b439584b30f820284315407b80ba12547328e4f1aee37fc6748a510016352c56d86370e6e11c408b8e1315be18943aa84bb00562b9457080f118f20a3438f8b89090e2f145bd8e710ec603a456b89630b9a207449c87271d1e06340f38f2f0632033446088bd121a381c67e806f01ba39645898e6d078e02f419d8c63120e041410784ef1d061c1457b85ef0c4e3b5c3b78eed1212308c03d80fa822f2b9402e8adb15c200ac2e681171272016a08bcae115ae24e4413840700c20b5401585cd0b82171c2cd8515031a249c0da88c1117a096403e83ad08520cec10640fb9dee3b443bf405d95c2017456d40f18b9a207452740c79272016a02ec05d018e24e402dc0fb0e4e0f2402d885a818f01740158ae509be2b7c393813e80bb017456d407b9236180a02ecae100ba281c074405d9bfe079c393802b19d231e40748ad712c6033402e8adf00f6045c7038d7714a20a3438f84a9090e384c5f8806f01ba002c39a84710c4a1d545e380a31d1e2c4c1e380c712720c644608cfd103a0a6c4ae8951107a3b840c68f2f1cca177405e80f11da2318c14987b304b6041410781bf1dd61dbc27784e11c9e1c4a067c331019d01760748ad7005601740638ae5085621d418689b2818f031c57041179aee2432082cc471a950336146876919fa2e4a063c07b018e06d41d940c780f6209c49c802b09d213740c680e918062b942e085c70e4e3a3c56b896318f23b840f38ce91e5e35dc73280c7104e24e44b240c7820a031c41e83b3125233f446088bd06761a94120836f120e083406687b318c61f2447b84870452049c31285dd12a23b440df811709d213742e085c716ba2b5c0c68061092e29cc05087c1075a0b145ef82c9097214fc1d141179c262fc40a5875f081a1db47278b7b022d041601580e915ca01ec39384dd09d216dc08285dd1c9e35dc6748a5118f20a3438f8ad712c602f463186ef0952121c1748ed1104e24e40c68c030b82171c5ae8e8f1dc2079c7978e65107a0ecc4948cfd118222f44a8895d045203c419d82dd05261ecc10684bb11f623dc0df875f058a10343b6812d09d213742e38b5d15ae06340308b9d05e6125c5ef81190236029c0f28579097104b63768116824f2b5c56f810500c2095208bce711d0e2c4c12d8eeb1df6308c77b8ee71daa2bdc7418e6d1cb201bc3a58e06820b063460184f515ae2b7c10c82cf00c20b241a587c1165e1cac0a7836480f72b84572802b15ae03a449c80cb07fa16dc0c684f5104e01ec51487f916de285a03dc93909ea10ac413824700f61e4c5b740f1940a18fc3bc40e981d22b9439980f115c103a65708ad5005603a43c985f681d300ac27a8ae1031a041401580e915be2b545d5881d0b9a03d430c4105885616043de86d881d303a4572873301e22b82074cadb15aa03d43d8889b15aa00ac508871709be186457040e58e620902015c0b3005503767328783010e39c2051ce650ec639c472781a4810f2b045a48ace80b71c5c2f2402b80562b6c39383c915fa1ecc3e9805b11622b9457088270e2e1c5456d87c70e4e03ec15685110a1a24d4246866112c220fc3818af10eea0b5c4ba8a99015a1b541cd89c1156d021664686d7191500ae0158ae080cb352c56d83b10112097462381990d4d00ce0c4818680572b6c3938ad7006600ac70a8ce914a231e4146871f171235dc24381e719fa2e4c3b4890d17e219343d88b17154a016c20380611a9622c47978ae51e06399407a82411836299449e8717054a1f2415680851bfe1efc41385110766381c554875303b638745e38ee1010e0a9402d8ad700c2101c1d985bd104e1c5c49e864d11622b9436580cb053217f40568b9d0d160bb43cc80e90232039408d850d091a1fb40d582d7014618ec0ef81e50f8224745aa80650905) (q (ReplayFast.packedGroup 6 0x1c243a18d3f1e06262c203873f03ce056455080611dc23854768810b15c225244d38d770a26121c6748a7113962f1431482bd07761f9c5b68e09160e396c1a280a301ba39b41c28bf70eda206477d85f3097a0b1c2988ef71dce3b547278705041e39ec32788dd0dae106a087c2a5105a01d652a8075021d095e2a986dc83ef2b7456a81f70f221c5c38a823d15c107de56b8ad915aa2b7c56e81a3003a04744c584070b021cfc0ac8aa100c2042c5708949134e2a0453d8b2b0dd20cec2ec8ad30f4a196c0d784750f9214a451f87c10c2a14f40b285af0ace2f020d1cdff18c21adc69b800b05662b6463c8adf15ba2b5456b811d19fa0bd438487431a7e262c39f81e715423b8470a8ed1146613fc27d8d7714de144c2438ce913962f143148b6d068a381c70e81a3054a0a8c14e86a91a9601943dc83bb1cb607dc56a8ad715b22b7456f898b023a1cfc0d187910e2a1c5c15286a914de28cc55080610d1e117c56a87b91282209c498883f143a1064294825711f22f320fbce65014603741d58e6d17ee0e1440c877103ee269c53d8ad51e06262c6ff8ee11c2a34dc6308827107e28745218af117aa1a341388823074a083c72782c283ef3b44770881907563c0c7288705041e209c76a8a1d1dce24242f984bd058e14c477b8ef516e626f40fb41a395ae2b6456a8add15be262c13e801d023a1cfc203815900c2041c0568ae1117e25245b08a3315be209c0ca8a1d03460cec2468529082208ec36487c114f20d3213ec941104e0654299852f0675047656f84070b02018420b41098b7601fc084407580f201d4115401d95ba116456b898b15b200740c5818d031e06240ca865b0a52113421a401d904e2b5456e873f0f2a37fc56f8d7715b2079c69b8513056a34fc67e8c6119d218a45b68e071c2a1adc1598709090e2fc408e800b08e20b741a28a6f15ae101c4c58aa100c231e47708ed1082e3c0c41f801d0032007c47e813313f60a0c3b08ae7086a0f8457089a7160a2a0453d84191cca03741c28d4b0776396c5fb8e6d1032393c1d787050302111200ecadd104e262c56a8ad915be2b5c03084070e7e1e5420b883f128238546ff8d7703ce34dc28982b51a7e33f46308ce90c522db47038e1d0d6e0acc3848487001611c416e8bf1068a29bc0ac8aa118f23b84768842907be0f8406880d316022b844d38b05150229ec20c8e650146352c03283bb01ba396c5fb83851cda20643b8845d104e20fc7818dff15b22b7c56b806118f2385469b8a3309fe28742948a43108a17ac19a86230d1a09f4727801c88bb1fcc24080e10f821acc2b9882d03961f241278af088b318b4570445195ae295405089ac889b0f7c0688665144a2d92222c20f058510d65c28ae0834728cc0d189b9143910a65c28ae0882f209c4a0873f02b22b7c28e84f509be2aec2158165082e14cc2978bc90f820cec569896c882f06bc255415782ae287a208c8a90851055e0ab864108f9002e159800a880b29ec5408af08107020c23b43fb95aa252432486bf08350ade5b982b712da0a4c26d41af85261ed40d742f38ea20bca1edcb7d15c9047663c8ad71a6e37fc7038e1d0bf2021c573828301123234645826f023a2e321ddcc7907762b5a1e7ced10236381c44f8e1d1626080440c8ed50ee22be40df8e6d058e39640c380890be61d444a142839bfe381c70e8282877b05643a741b98e4224240dc428385062d621ddc2bd06c90a0e04482830a850d9669b8c6115aa30d41b2819d04de2cdc222410182022b521d7cee11c9e2b847688d3718c22b5423683370c9e1db45fe88191df61e6c77b8ee71daa083c3828365186a0bac137819d03a906660cc847e871721f44398930833306640ea43659a6e30d43ae87510f6e304c1b2438796f624cc3ae875118261b9a1b2c133065900767708ed118c22b54382820f1daa14ac4848ee70f363bdc22887e717aa00741c8436398c21bac56a435787221dca1a5c49309321202179c2f318690cfe19f8ae085e734dc23682b7003a0bca0f5cd3711fa0ebc19f81ea868b31545e3863913410af669b8c610c521a5c15e8ad4867f1ddc59b8abc8073393c01c43338b9a2e0a197c2ad0a590c6e76a8b1304010c6659f836085870e441614297852e3962186c215010a0b6e63c82db15ad0c060428ae882db31e456b8c6115aa227c0ec8e6d1cb205b4111854285b7083c10a86510c9d0af616d8185057901ee0ea807a85e71a5c47086fe85db384c43f8ade85d3075437d42d98ca2304a161c771094d0af669b86ff15d2150a033c067069908361068adc854f2b5c1fe85b6852f05b402d421795ca232c4c5821684e7117422a87ca84bb058c25a84ac84b73b4472c8e6d17fa089c40c820f0ee21c140df8c3506e21bfc0c386970be60074593425992b622d420b40098f9e258400442559e0617ca122c83105b106e62fd81b9048908fe76a8200844f3b4411342019da2080211bcb73047d08360158ae1116a08341d941658f561b6c0b28236841b00ac5708255041a137c0898ade841b00ac5708a5900562b8410688b50765083612c802b15b62aac57088cd0e4e209c374833b032e28b4511825b129e25643ba820d0f4e1b2c381861715e202b435c877b136e26f4509425b95c200ac45a8a8c84b300ac570811315bd08fe1eb823e84ab) (ReplayFast.packedGroup 6 0x226c4138a490921009e56e815915ae2b7c203801d15ca160456c806115aa009c56d8bbf01a2034c58080a507d2140400882fb16fe0bfc23e8155125a012c0d88c0f0b921e840f0815d0066272407e40a5803a2b9456f8ad9004a009c26f8f0315b62b7456a81e71bfe012c67483e11c2a2b7c56b8d4b1aee00147038e1d18c21adc69b800b08e200bc5528bc5068a2b6c56a8e6518f23b445708e4f19fa0eec15e80651cb61c1c382876501ba2fb4113820f1cf239ec47e833f122a11fc186409581ba1ac418d406d8f6e2ad413c880a80971ed4387889a804f2b6400e8ae515ba2b540138adb16ee2b5c2c08827012a012c5bf855b040607fc133886115c21ab438a8618809722dc4138b770a0205645728ae10ca622f419d8ad310261f2c036832b0095025656a8ad915ca209c554803f002214040ac80951322263c53f82670c322b8204acad5116e209c5bb8adf080e2b640308ae10ca622f419d8ad300921f2a025c03b0fe50106280815900821e843e6818f15a500fe56f840705fa10ac5f183230829009e56f8d7715aa250456c801d15ca2b7474781e702b22b5c01284070b02018456d804b19d2009c0128adf15b2007456e8adb00962b544a08ae502b22b5c203858100c2147421588df031a24ec5f184f5104e06d452487ab03c201cc2e085c709d210545cb81410206098c50780a114b615340a183bd06d62b4c5008858804f1b944138aa9014a009c56a87170e2a1864570402785ce2b4c51987cb004e02542ad854d04062fa456188f117de2d5406a80b9059e168c22881cb01b2314c36e803f15c225c41b383b9076d02560ac8ae50b02204c4b6806d01aa025406b410f927606d42b840a59e0633f47688d4b000a00bc6ff8adf18c21adc69b800b08e22a9470a8bc5068a028c2068e071c3a2b6c63c8ad50776019435880dd1626089a039cae508561e3c5e484ec80972b5457280b30f6a114c215893b17c6226c0e48a490e3a178c40b402f9a6e31e41468d3f1a96355456d8c610d6e0acc3848ad715aa2e441b083010df5001669b8c79051a34fc6aa8ad718c2012c373811f000a304c32886fa80532b9406880d317d2234a012cad915ba007457280a5005e173405980250316099c1f083dd15aa2b7c56b84010b022b6c0148ae0804b2b7400e8ae5014a00bc2e680b302b2209c1f083dd15aa25042e485c315be2b5c200858115b2018456d8ae10dd222d45468b2b12b20cec44d8ad3032e1eb43dc80751466288c20c86170f9609d430a81750406204c049806b0d4616bc0868a490256009423c812f0a0900be56a8adf15ae029400e8ae5005e2b8449e8ad9060e2b6c5bf84df15ba2b8445a8b2b0dd22a34413833b12b2226c56981970f5a1ee44098a231096185c039402f823a029400e8ae515ae2b640878d7715be137c78181e702b233a456e840115aa37fc57086350dd204a441d830b06222fa456d8b2b06760f4c569819711a6204c519806b0f9633f4727810d005e05ca094cad515b22b5c0528129021e062c1338adf003a2b9426f8ae1023a2b74200858115b600a6374815915be2b5c0308b2b15d60cec2868b7506de2b4c0ca8529054a01d43ec85eb005104a656a8add15be029456c801d15ca043c26f8ae1116a2a344ac88270dd2252431a8dff023a2b5c6bb8f0303ce056467484010b02018456d8b2b0676226c56981970f5a1ee403a8a331446185c3e586151c9e05d41018813012601ac67e85af021a04a40b9417582b228cc3e589490b022b7c58087f311e2264c07081cb0d461acc049892d17b602dc06f834e82e7318435b8d37056631e414687250e12121c55284bb15be38545e28d3f1a9635541c3876115b6007456b8ee11da218a41dd82bd16da0ec472d870716322ff41c28819044e1dc410781bf058e061c2f98efb0fce11b409989fb030217c208ec10f15ba029400e8ad715b22b5457083df15ca034c0688adb15be137c3748b2b0676226c3dc87ad15a6252458081590802160403083d9078a22d4546882714fe1f542ba8959032e0ae45198a230afe1fcc0a1844d13261f2c30b80b70a4e1f8c0e586a3069e0db42d0809306d609bc4298476821f2b545bb8ada81fb14140e68108815334dc3ed8318814b104c56a404b851a34fc6308ad51aaa1b9c08f877705d1007600e8ada80672b7c1ea826301862b8a00ecad515b22b7400e80330c5a2b82024c0a50cb500ce56f804915ae262c280873f02b201842038033031e2cc4289865b15a602940d3403395ae2b7c20385010e7e05640308033054a2a0c354882d035e11d418e81bd009500ce56f8ad7080e00442c085010e7e05640308ae1170a0c1c09d85bd0a262dfc12f87a1021200cc13140a58a520c9c18f850480970c9c282404985fa2aea00ecadd003a18b4570401d803a2b7439f815915b22b7c56b80610b02101c07e8ad715be2b7456c84070b02007439f815900c22b540c5818d031e06245988ad30f22262c289810b0cb6074c41381971466069c0178049009605d40b980a9014a12042b3837c81fb03f40878a6c81fb2b5c56f8add15b2101c2c0873f02b2018456a81a303ee047415287910d521c5c38a81af118606f43e0837502ca03f41648256823b2b7c56c801d03ee352c73281a31bfe318435b8d3700160acc63c8add15aa2b5c08e8cfd05ea)))) (q (q (ReplayFast.packedGroup 6 0xf2458d80958e821744409869f167901ee5708a590039000e00182f280cb1854032407380622b5400e8ae1170a262c4a48adf15b62a843a28add0c5a1cfc3e387a30ac6153c2b088bf165a0df440980d1091a0cec424809305ae1ff43f6887907f20e8c2eb82648063007456f8ad900621d0404a8ae515ba2b6c3e3807b06de063c0ac8ae100e6029656f8ad515ba1d0456d87c706de1c5438b8949014a0fe410181ff11a2063c14980b1104e0024288833b0a1a254c00087ed104220fc5f4862105ae163c02f8ae3068e2a644598529143a089451986f707f61682052c0b10f8901ce28e84f500e5025656c8adf00622b8456a801d170a0fe456d874102622e144c58add1292056456f87c70f4618b4550874515fa1e943e881ff0406209c2ab856909be22fc06889a7091a0cec3dc88d114f60b5c11d88e900fa2b8c31080ef01ce1f045218693143900c66ff801d1dc2385456c8ed118c21adc69b800b05662b5406a8e6515ba05640f3803115ca1e3c58485811e0633f41288d3f0e121d0c57089491c9e0254409809301a621e467480a50c5202a43ed8aa5178a12ec6a586971aee2db401f8e070146037472c83851cda1db40df82c7030e17cc77d881917fa2fdc32781eb019902567278ad515c225246ff8c610d6e34dc00582b315b22b7406a80310f1e2c244c88cfd04a21c243a18d3f1e062b942c081e702b200747328ee11c2a2b7c768829305220a2426d8d77090e2a945e284bb0206122455685970b1a2b6c6a58095156a2b4c57e8d5519d22dec38b87150e7a18a40ed8aeb0d2e2db4410803f1c0e045416b80dd0c5e0e1412d83ab0c9e143c07e4103876622f4460833b100103f602c8369069902ae08a876d0c5e06fc37f82c7186a061c5fb88928063007456e80fd15c22b6c56c873f0f8e1f4456a89490c5a1e8c409809310f21cfc4c58aa106fa22fc2c087450fde1f1c0ac8849006228cc3d28715091a0cec5e182430476287413285cf139a07e2018c96d15aa02ac0188885083503f656c8add15be2b845c284df0c5a2b6a06cc73f0791035e049881281ab00744488ae081a7119c56a40d18dd21d1439f87c706760dba04ecc771c2a2b7c04e8364814b2b544a48ad91de60adc2258b3b10061854143409595b62b544a48add0c221ed4518822f09fa2bf4032873b0492210c3c386f7097e2a6a03dc74115fa2b6a032c825087d00fe70a811f12020a82013ce6d0ea20f5a012c94915c1007670a8adf15b200940138d4b003a2b9456b803f1aee2b5456e8adb09be1604203815900ca0c1c5bf8b95009633a4002802f15c2393c08d8c610d6e34dc1598c79051a1c945528bf1068a04ec31c8f0303ce39947708ed100821f9c1318c1304de33f415e816d07621d9472c876d1cda06fc16381870be63bec40c8bf717fa01ec60340858d6e34dc159870915f60b6407d407b810a1552032cadb15ba2b540258e151bfe00745728ad715b200fc6bb8c610d6e34dc1598c7915be137c56a806519fa0bd43848487178a002c2388aa51e0600946a58adb03ce39947708ed119d2082c1dd82bd068a381c05183b101ba396c1c28bf71cda206410087711daa06fc16381870be63bec7798ef513ee27d426681d5181a01ec4fd88e116e5019670a8dff15be2b6401280271a9600745728ad7007e35dc56a8add15b6137c2c0840702b22e540258ce9000a381c70e8c610d6e34dc0058471005e2a945e2834501463c0c0f38e6518f23b847688cfd0776019406e838517ee20643b881bf058e061c2f98efb0fce1d445708ed1004a2b7c63086b71a6e002c00e8ae515ae2b6401f8d771bfe11c40138ad515ba2b6c26f8581080e05645ca804b19d200bc5528e15178a352c00283450146381c70e808901ba0e1404a85c90b863c0c0f38e6518f23b841dd8e5b17ee39b440c82010ee23b540df82c7030e17cc77d8ef31dea130c5b988ed13ee13344708abd074a083a04ace151bfe2b7c56c8025004e352c00e8ae515ae00fc6bb8ad515ba2b6c26f8581080e05645ca804b19d200147038e1d18c21adc69b800b08e200bc5528bc5068a028c78181e71cca31e47708ed119fa0eec0328e5b01ba39b41c28bf71032089c3b881bf058e061c2f98efb0fce2dcc3a8865111c201ee7278214807f2b7c56c8ad7080e2b7400e8ae500f62b5456d803f00c22b845bb88270766194c45e833b15a61f341958a0d009101ee56c8adf003a2b9456e8e8f004a352c56d81e718f22b5c70a8ed118c21adc69b800b05662b546ff803319d20a340178709071e2a945e280a51e0601ec1058d7719fa0d1470380a307760af420683b1012901ee56f8ad9004e352c69b8c7915aa007456e8adb006633a41468d3f1aaa38546ff802f178a318435b82b30e12002c1c78aa502b22b5c2038ae50b022e540688c55068a1d743a8819d0f6e304c137807a81a32b6400e8ae50b022b5c56f8025080e05640138b9515aa2b740528f031a9634dc63c8adb006633a41468d3f1aaa38546ff802f178a3a3c7328ee11da235dc0028e07014638742068ae11c9e0e1c1e78e791cf6245423f8236814b2b7c56c8025004e2b5400e8add15b600cc572815915ae101c2c080610a3a10ac46f818d09ea24ec0b28073036a13a420a8b970206098c5ca854d0e0100ce4a08ae5016618443da842b17c6) (q (ReplayFast.packedGroup 6 0x2b7456a85810856237c1ba847b01c2017414983bd0d66155c041405d95aa2b640178ae100060c4c56d804d00a22b5c56e894907fa0634215879311be0dd4522881f0b8a1764024c2cb117e1cfc55086430a5a164402e82d10a6a243c52e804880bb02b40ac858108f6038439f8aa107420e7c16b85570e5a0ef4132882d13ea1d644ea405195ba000c481404d95aa26fc00140498c3a0992017cad51282000c40e802f15ca160456e8a9d02b2013456c815915aa000c40e8add005e2b944a0842b031a2f8c56d8a4915c20314024404d865229145708653117a0ab419d85d103421b1c42e84d08093188442a8a0115a500c602e89fc805f2b54001866915c1003663c8ad718c21adc69b82b315aa1c2457d808501f61ddc170400395b22b54001800d005e00c4572804915ba012c56d4049806601cc56d403395ca10f40ac84230b02312436c83db0102062c43d403180062b6400687e115ad00be0068ae115b2000c56a8add005e00c456d862c806314040ac84230c1e2b6c2c0850102b201cc03d402f8fc22b5a006cad915be000c291804915ca1604211843d005e0b542cd800d07f201342b7820311a20bbc016806a801b01245728ad515ba003457089490dca0ecc45e88c1067600cc56d402f95c22964006cad900060124572843d03ce108c2c08c610d6e34dc0058dff1aee11c45708adf0a4638547688ad515ae00bc56c8ad700060124572843d15aa104c00a800d03162fa41ed402f9cca00c433f82d5080e172c56d859b1e0620ec468825d17ea3a3c0da8b77088e01f46a58ce9041626bc67e802f00ca0eec7038bc5010e03743588bc703b60e145fb823e801b019c56c8ad70092000c56a8adf15ca104c21e80150cca0144006820307b5019e56a804900062b6456f8ae50846104c21e8ad7002a1994291840100c205642c0806715aa2b7456d8ae10e2e1c5411e406780d216a4033816300d901a656b840115222e54152874106dd019e2d480d104c5019670a8dff000a381c70e8c791a6e3184150808902661bea024c06715aa2b640018ae100922b74054815915b6278c052873f0f461d1438b8715031e0cec51a846917f6169c03281e303be013456f83f905aa148c034806b0c5901a61a6806906ea18b2032c69300ca06aa035c3f905aa148c211843d07fe09740af86091296282c241406780920e3456a404995b22b7c0018ae10152148c56b8061002a01240f180710cca0b5434080670a81012656c800315aa2b7c5708add01522b5c00a8049009a2b6c035862c80e3062404a406b887a19fc12f404995be2b740548ad70802005403081590a4622e40668049125a063c3c88adb1522041c39f821f154616a403580710c0a12040cd822c80932b7c2918add01522b5c0308015019a22e4200804901a61e4438b8adb16561cfc10f8aa306760b7c302856b119e0b5c5b2831111a22fa41c0808d0b52034448240d395be2b5c20080610a462a4408381dd0bd6029c46840d18f56120a024c8b900922b72066c8b915ba1994024c43d00922b6c4fc879116562662055c6111111022669b8c6106f234fc6aa8dff15be2b5401f80890df606740cc40a9917e0eca052c7c70f4902560b481d680ff13ec3fa406d85aa166c256404d95be148c02f831105dd01260b482e4806328f456f400380062b944c58add15c2199c56d401d95ba2b9455083a911d60362001cadb15b22b5400e800300620104570894915be01cc036846d066e013426f850102b216041fc813b0c9e01ec67e80491a962b7c00186391c2a318435b8d37056600c467483791aee1c943aa8709090e34fc56c81e70c522db45f88c551cca013426f8f031dc23b4434b86ff0762382456080dd03b60e14727822880932b740ac8b2b0dd20cec1e08ad3105617443e6819700c60cac5cc804880f72b743e385170e7e1e8c404896d11c901ce56e87c70a021d045bf8afd0fa200ec23a406d89b621e414980d6809b2b8456a801d127a2b741d986e5117a230419d8adb00672b5456e83c107922b4c303809480632b8456f8ad915ba014c059400395c201cc5728031003a2b6456d80330b9a2b743e38159000602945b8400380e62b940198adb15ba056456f807b07f22b842c080030b7625b42dc807e8007393c768807b00e62b9401880331aee318435b8d3705662b5456d85cd15ba00740258ce906f21c242438adf001637fc2388aa51c2a2f1456c81e71a7e2b8467e862916da0d140518e071a96355434b803f01ba0e140ac8f030b92170c73289490b023b8400180a91cf239ec0f5837d02ce245403682b7186a0132041cac7010501363b68bf7009901fe03f839b05262b4c56582d70e2e0cec286882081533b4403d807315ca00c40198d7718c21adc69b82b315aa2b6c2e68add003a012c67483790e12121c56f800b1bfe11c45528e15178a2b640f38d3f15c233f43148b6d068a028c7038d4b1aaa1a5c01f80dd070a05643e38f031cca25242c08ee105262b4c416880309b61c5c38a873d056e11fc28680aa80073b847688e591cda2ff440c82010ee23b540df820f058e1c140c385f31df6000c3f3403395b62b54570894900e62b94018801d15b22b7437288270766194c45e815900660cec56980a90b022b7c28e8b5d09b213a42758be30792036c3a083bc81530b9c51987cb0c2a) (ReplayFast.packedGroup 6 0xb040f085090a36050c1c1838115de10b409683f3039a073c084826280ab0dfc570404f860e2dfa026c2610b561fa2024ca4515ca16042b68b1108561b4a018cadb15aa012c56e400d95aa000c00689d315c10036002800315b22b74006803115aa2b5c5708949103e0c1c2808313176606ec13b884d04d214ec23a832b0fe618b456d403195b200340028add15c200c43318adb0c5900c65708add00622644215866715b500c656c818d000a00c4001800d15ae0c1c570831315ba262c0278ad7001a2b5456c8003000a2b74570818d0a02056401887a1148a01341fe898b12921d2432188c70cee2b6c46a847b1542199c524832b0bda012443b860d0875013e19d8adb15c214040ac873f0cce160415d8b7f0582265c1de404d931622e454f821d03e223541ca85db04da099456d8127012d00c6001890315b900360018ad50cd22b82002c00315aa0014006803115ca160456e8adb0f8e1ce4570821318921d041b78715165100e65228a1d1386271414f850c80630034001880715c1003656c80050062003456e800315aa016c570803915c2000c1bf8ad480732b942cd843d0b02108c09b844700ca014404d8ad700720ff41018741093a2b6c1ee83e1009e28cc478889d096616a4092804d00aa019c088404f903e291419482e70d32063c38b833b055a14b45b08c09015a09bc19e80c1009d019e15287d080cb2b940ac84230b02207c5fa8653117a0cec5228ac3032e052c24288f10696174424780ce80bb1ba419d819680b72b545bb8ada80632b8456d8add0c5a000c56e800d15c22b540028adb084600c400182ca8063264c018405195ae0ff4380807d05a61992026c1590f82098c359805509c620b201cc521066900c645f89490e7e207c5828a6f12a200c45168a230a8a11ac53d8a770a6a0b7c2e88869177100c64a4881f181621544338a1d14ba14d416f400d95ae00140018ad915aa108428a8ae112920034572858102b2063427a88df0f262f8c44e84af007204d456d859b103a19ac3298965026e00c408781ed117a07843a085c70b8229f42788a0f114100e65728ab3084213141ac8503020a0c5418b838314fd00365708add000a000c56c8ad50cd22b6c31684210b022acc4538375083a080c082400580062b54002800d15c22b7439c802f903e0ca4594400d800a00bc0018ad900722b74572800d15b500e656a80050006274c57040258f8e1542006c7c715aa17342158bbb15fa063443b861506de10ac5008be314920094239400595b6352c69b8c610072000c522881f15b200bc56b804d15ba00344c88a1d146233a41bc8d3f03ce2b946bb800519fa18a45b686b7001637fc23882b30e12121c4e58e07149a2f1c56a8ae10652279c38b8051014639942e185c9144628b47818c791da20af458380dd070a18fc2888aeb12ba29bc3118e4f00b9014611e8ada800b318435b8d37001637fc56b804d15b235dc23882b30072000c522881f001a264450e8a3119d20de4384848713962b840f38f0318f2016c56d8d4b000a381c5268bc70146393c0288b5919fa0af202dcad7009a2b940068431005e10cc332899115aa2b844a481590006207c5228ad915ba16041fe8adb1556025c10e82670c0e049c5808be9096208bc053837704ca1e2c08680930cae1b4433c400d95c2318435b8d37001637fc56b804d15ca00bc56c8d7708e2079c0018039103e29147818add18f23b847688ad500ca399456d8d4b001a121c4e5805b0b92170c194846f19d233f400282bd1c0e2c1c5268bc701ba028c1c280691c9e017473c8e7b11fa24545b9876d037e019c163405b98c21adc69b800b1bfe2b5c0268ae5005e2b646bb847100ca0dd46a5800d090e272c56d8ae103ce000c01c8f0315ba160463c86d9093a2ab40368ad51292207c52286110f6a1c3c518805b015614ec4c38863018d01b6674820b1c0e393c5268bc7014601445ac8cfd057901ae27d847b09020384260826280d3252440f8d611ac61ddc31988e10f1a30242128a33145a288c4c98c1917720ab202ecee11da234dc72c8e6d17fa206410087711daa06fc10782c700ba1c12028ce651dc23b4469b8c6115aa037472c83851cda014473c8e7b11fa0cfc48a8b730eda06fc1b88067830e17cc77d881917ee088c35040519dc23b4469b8c6115aa2ff440c82270ee2083c0df870506e2061c2f98efb1de63bd44fb84cb13ea0142032cad500060dfc570405d830e17cc77d8ef31dea130c26589f509920e242c386a080b7207c5228ad50c221ed45188b0d1492120c39681fa80732b64001802f15ae0134572858118f23b843128dff1da2318435b8d3700160acc56a85cd08562b844a4815903ce13d446f84df17c6264c40f8d771c2603842e284710eaa2c3467483790e12121c01c8bc518aa016c56a800306fe2b8202dce650f1e25bc2cb81db15b6352c1058aad1c0e016c06e83851c9e39647368cfd057a13bc5fb870510321dc402e861508e612c44ff85870c3a0b6c2aa81d51daa0e440dc405d840607fc1ba83fd031a06b40a387cb0f8202dc1488209042204845eb404d809a262c001881f148a2b5456d8aa115c2252456e8285143a1cfc4238329146a28b44d38a7b14de3062028c58703aa1a82026cae115ba2b6c3168ad900a2063400182cb02b22b5c017804d07fa))) (q (q (ReplayFast.packedGroup 6 0x13c56e88270ff228a40e880330c322344288840915b202c403383cb00be22aa027cad716ca20a45e740318ff207440c68add1282209c2508bf512f218543298619117a0cec0ca8030801b2b64025800d15ca137c56f400d95aa2b740278ae100061fe44a08a2902720744006404f95aa2b84001800500962b7409a8adb0e8210bc40e894110661fe4514813912f2180c5228b5f03a21c54460852d0a22217c3f5404b95ba2b840018b3915b501260f38ba0800b2b6456e800515ca012439983930055012656e800515ca000c56d8b3915c100fe5728a9f12f62a1445c88c4806726145ff400595b62b54570800515ba2eac56c802b01ea08f2003c02b15b100160018ad515c2001c56f8033000e2b7c00180050b9a266a019c7f91452302c4a4813915ba003640f86530dca2e0c43387150b69001e56e8ad515c2252400187f9145200140068adb000e2b5c00285cd15aa000c4bc8ad900c22b645148ae10ff2252402d802907f2209c1ee8b6b12fa23fc4f9899f17fe03c43dd88ad05ae290c1568054801b0ecc41384a103a222f446082ad159a18540068bff09d6136456d803186762bac56981a902b5001e56c8adb104e000c00285cd009203c457087f915aa28a442a894911022a3c0348b5312f225dc52180330a522ffc6bb8c610d6e34dc1598cfd04a21c242438e4f001637fc23889cb097634fc0f3804b19d218a45b680a300b638545e287db070e1f1c770802913d23c0c1fc85c30b9239946a58697007e0f7402782ad151a24d4031805900c223bc118893f0c9e31dc04e82d7138e26ec4e687230b4200c413785190a6e2a6c2c680ad000e0e6c5458ab680932b6c4138ad5000a000c5148ae116a6307c5c080490d06145a034cadd15aa2b840018005082625e42e6806911222b82034cad915ae28a43fc894900b600a40308adb0dd22b5c20983f914522cac11e8aeb00ba0d0419d826b107614a41b78347054a0b3c1cb8a1880b721bc50d404f87ba019a019c62f114a2032014c71710562852002c00315b600140148add00660dd45c0404d97fe0ab2019cae1157d009648c8ad6800b001456f881f00062b545708949110229144cd8adb00661e3a002cadb1aee016c56a800315ba2b84012802915b2001426f8f02800b2b74014804d00b601a46a58ad903ce34dc56a8ad713d2000c570804f19d231dc63086fb0232047c35b82b3000a12a41b08dff1c9e06940058743139612ec0518375147239944a487f912f228a47708e15007e209c00484a1151e074467e8615013a1e3c5848159091211544cf8bff01e209cc2cb8bd1055a0a441448945126a2ad40f7806c804b252456b8979103e291409c8833004a21943f5406d901a00c2034cae100b6296456b405b800628a40148add15aa016c56c806115c21fe4034883b183e215430389d9148614a4187899b107603c456a89490f8e25e45148a8f133e2ffc28882ad12a61abc477848d05ae271c4e6834d0a3e2a6c3cb851910061682034c02915b2000c56e8ae115aa018402d840112f2019c01484df15b1019e4a487f91452209c4be81d111fe2ffc15682d711de08c202dc02915b2000c56e8ae1009e2b544a487f900c2100402689791452209c4be84a116d6074430a84df133627cc4cf8bff01e2290c5e882ad0a22093c02a82d70bfe0d341ef8a790b022c240ac8455172a1af202acae10ff220843f88aeb0c8629bc57f8780809f134c343404d95ba0134001873f15aa29bc18489791452250441389f3105e2ffc0788a430e2e113c45184a31262093c4d5404d8052137c56c404995c222fc0a4403b83d613ba019cae112f622fc0fe40319cb239b40f48bfd078e1c14107835680532b74001803100521e3a018c68915c100a65c28ae080231fe456a89410f6a134c080886c801b25244c1898504c22f0c42b400595aa2b5c4f48c7718c234fc07d8ad880072b5456c8005001a2b94280801100522b74001874104062dfc56d892d007611d457e400395b600c456a8ad9000600140068ae5005201240278add0066010402a8a450b9a01345704055948a1f1c572801102b216042b7847d00ca2ab4569882d0e2e2bac4c688050bb618745ab84d50b620aac3ab83d11022139c18382f0809f2b54001800d00522b9456e8a450b021e3c36c8ae1009b20c43608a52809308845704029801a2b9400280110a02000c56c8ad515ae00a41018b7f009e2b744968267007611d414581f515c21c545cd402995ae00c40068ae5000a004456c800315aa2b7402a806707d20c1c1ba83fd15c200a42e685c9009a2644219854916020bc41bb80a701260e7c06083ad0092063c122404d800a0034572803113120b042c0815908fa00a456c806715b62b5c57083fd0a022b541f0893d172a01043e0806504c62b4c05a818f179608ba024c5010b0215cc4728046805300345728ad9000a019c0018ad700620c1c522837515b62b841fe8add002214040ac858115aa016c2448029162223cc024879d04d20ddc0538715031e24f4156833b01260434026880508361b4436b8c1116ad019e56c8005001a2b94018800315aa2b6c56e8831148a0104570866b0ca622f419d8ad300ca10ac4f3406582b216044b6815713110156001805515a9016e56b830715ca0fa4008850102b216043f2842b057606342d6856f0ada) (ReplayFast.packedGroup 6 0x2b5c56a89d315c100260058009013a000c4bc800515c22b7405382fb0051002e04e8009000625e40028ae100162b7c17d802915b9002e56a8ae100922b6a004c09d0012000c56d8b3515c10026004800b15c22b7456c826f002202740a9801f00461f0400d8adf00c2000c00289f3133e21145e88327064a15ca00dc09d000625e40028ad5148a10bc4978501079a2f4432181af008e15ca008cad515c224f456d809d000625e4515870f0f6a134c3668465046a292c1568b23006620dc52186fd0c86025c576825304961f0c57f400995c202740018add0d12393c002800b15c2016431c8ad5013a000c4bc8adb15ae2b740268ad91aee012470a808507ae2cdc6308c7713d2004469b8ab101460abc37386b705661c2418c811b010e399473681e90e4a2a94033826f00d20f1c67e8b3900363b840398d4b15aa0274001897915b60134674800913d22b8449e8e4f166e2ac41378d3718c2016c382820f104e20fc48585bf00821552034cad515b60024570893d013a000c4bc8bfd121616fc2aa8827107e01062c784da80372b5456d8ad7013a0014005800312f2021c1ba805907f201243e3801b04de0b542cd859500822b8c4a5839900c616c41ae80ad13ca0ed433787fd139e247c49088ef1329016656d8ad500922b7a020c37507f20b542cd85950732018c1f2400b95b62b545bb8ad515c224f404e800315b6002c4bc8005014e2b7456c804115562cac45a837f07ee1a5402c8005013a002c0018adb15c22cd456c8add15aa01041bf80a7127a0fdc5958695060e2b4c0308339015501664ef893707e21be439d895900b2226c47388d712fd0166005806106de0a9421c404195ba2b8404e800312f200a4570800b014e2b7456c80a51dc2101c0308ad515b602740018b3918c233a449e8b3512f200141838cfd0c5202a470a833900b201a41f0809917a21c5438b82ad008227cc4be85110fee21142ff82cf07aa2b443f88be901420bc4321873d0dc604340a68123083501067328c610d6e027469b82b319d20de43848adb1aee121c0f382af0102393c08d889f0e4a0b745798005014e18e448083d71cda2ff41e38073041e01043828c13186a1bfc59f409995c22b6c04e8003000a2cd456980aa80d3002c0538ae115b22b74052809d00062b6c59a80a900c2101c002833916720dd4183804100d2098c53f8be901322c02055c581008201a40ac826317d225b2054cad515c224f456d809d000625e45228831085e1a6c1e6879d0652289c32188c10e7a16741c58931003a093426a895d0949029604e800315b62cd4005800515aa1f8452f80a5148a10bc32983cc814f2b54570893d013a000c56d8b3512f22b7c5228831085e2b7451b813706fe0f343ce80f10652289c32188c10e7a194c1fe859d0ce624c4056895d12a2007460c84a512261b845ad83a0814b0dd41fe813f05aa148c3048576811b35dc040cb3f023d007656e87c30f5a1aa2005cae100162b5c56a809d15b6000c040808d15b9002e005809d00062b6c4bc801d15ad002e0058add013a000c4bc802915c1002e0058ee10b362b5c56d800506ea029416a83f90c260f541cc80ad15b22b7429189110f8e29ac1a940a595b62b5456f804915c1002e0058ae115aa2b5c0438ada810b2b546308ce9013a31dc56b89e9052a02a2005cad515b62ddc570809d000625e456e8029014a2b8472780a7015638546308ad515ae27a463b809d1a6e33a408c80050c72399435b82b300221c2456d800b15b233f414a816f027601640f38361071e2a9408d8af3113e02c463b8ad515ae27a4630809d052a33a42678d77010902c61eb8e6d17fa0f1c039820f00821c146098d7700b6352a055cad500922b6a054c085099d01661fc8adb013a000c4bc80051cf239ec47e8abd183a24541ea84d71222060c02c82d7108a1faa053cae115b6027400188bf150a228c56e40a595be2b6c56a804915c102265898088814733f41b1409d95aa2b7456d809d15c2028c38b87150479028e56e8adb15aa1ec444d409d95ba00ac56c4089878e01ce044807281372f9c27940739da201ca034c43106f60be202fc05f174e01a204bcad5127a115c37e4073843608140368073058d020e5b98082812b384c14b4073830e01c403984951dc223d2046c8b515ae256c49e867516562d0c37985b0809b1f1c46c402994520ecc41380290099021656c8cfd010902261a1877100da0b1c0c3856500e1021e56e8b2b0c3605dc0bf8715163502160f38ae6810701c40c34081830a067c12c407d81b22b7203dcad9173e0bd2039cefd04a901c677d825480db3c0c0df40698eb6076a033c4bb03b5017e3ad876080b70bac176405598ba000a027c34d15bd012e290814e80932b5c56e87c712be294c46088bd06760f2c44d81770c3e19b429c403390722b8449e8b230c861672018c02b15b1004607d8ad8801b2b6467e8048800b2b540028ae115ba2eac0068adb165603d405f400d800a2b740158ad8800f001c56e4005800a1d0456a80031282012c57281ff04062b6c56e8ae10ff200cc56c8ae100062b6c56e8011001a2b545148030806728a4413803303a22dac53782ad0a22013c56f889510ce2c941df86430b25013e4bc8add104e1fe451481d100661864468851116d621ac56c89410942185450a897d17a2)) (q (ReplayFast.packedGroup 6 0x230419d82e6814f000c51988f1007a16a200dc18d003502964d8800281472b7c0bd8171102901c67708070814300245198a16813f1024494408f811e2b8202ccadb0c5a2b82002c0050b9a0162023c70f008d015602b80548057165c0158690812b10cc01587d4804f009c04a409985320016002800880e32064036c76d00da01c404c82c6813b33f402b81f2813733f402b8d37064102660e1802b030d00a60158028811300ac044406d805601b204bc02b1701023e5c28ae4810f00ac2b7403195aa14040ac803081071c6c5b4407f95b61f1c32c86c480fb0a6456e8035150e043456b840307e601fc5774073854a1f1c56b8401019601844c0402b80562b8201ec03d142d0156024843d04bd00ae015898b15ba0024059828f15b2015462b803d17a2065450b4055803a2b7401580b302b200240248ad9117e2a342048827051e01f456b8b850196160402a85670ad2158c56d8073010628cc4788a1717de038401b8be901720f8c07580e3016a1f7c0864083803a07fc2b38ad915ae00ac00480cb1316065c5d98a1d17a22b7c29482e30cf6234403a8be9068e17ac05b8263172e120a02ac01d02b200ac004804915b2262c413828f0b02204c1be896d0b3e01540cb8bb3143a2f4456f852905c6245c2fe87ab090603cc061804e80ab01242c08a33142e00dc58087f311e20154557407d95ba2b6456d802b104e22fc5468961126a0ecc4038adf003a0024550873f0f8e01f428b818f0e2a1c5c024867b1602020c11c898b12ce20fc202408591a2097c00082c506760a0432c816b0455020e36a86c50556196460788ae80b3015c55980490a1500fe2c0842b02a2064400d402b802e2b8445f83b28037000c147801a803b00ac00e40258e0e2c3a00bcadd15b2016400b8ae50b9a0c5c18a89b2802f015c01f801700b20124572401780b22b942e68025001e005c4d9402580b22b9404185cd010e00942d2849d0b1a00fc1f383ed0b2e2d8c1f5878500b22b942e6808f010a00fc57087f9031a28ec224815916d1023e43a8ade804b00fc0428ae100b204d457285cd0106099c33d86850fba2b7c56b806312aa10bc40f8427085612745228adb155a1f1c01281c712fd021e01f805915ca1734041859915ae021c3e38ada810f016457285cd0f1e016457285cd007e020c2cc808515c2063456d808704ce19ec3ee8adf00c610bc05e84d30661021e02c8ae515b61d0456b8ae1010a04d42e680830816097c2d28aad00020f24504808f12be0cec460852d0cb2110c043408f80b22b942e68a09104e000456d874115c2021409a8adf0a3a0fe41b9848b14ea0b3c1a88a3312f20cec5b581c5044a230429686f70b41021e4bc87fe810b016457285cd010600fc02b828f031a237c0ac84f50b0210ac26f804917f206cc56d896f17761f540208adf0f12165c276808515c20f2438b871509f1021628480c915ae032c1fe855912d205145b3809f04fe2c2c154405995b62b8445f808500b2262a042c085007e021c40384df15bd021e56b86470b4a021c45f8072810f010406582a70d56137c56f8902810b00fc3428ad70cf62b7c4038ae0810706d41ba8ae51316016456d403f800e000c002803f15c100162e6800480e72a14550807280ef2b7c203821880e71cfc4a34069938a274450e405b95b62aac21b8c7280b32b9455083a880af00ac00e402d95c600b44d4404d89ea091a024c581011d011e5e88c5715b1010e057854680070074001404191be03845f1400595b201040048adf000a10ac53a404195aa001c1bf8ae0803b007456f800715c20dfc56a401d95ba010c56a8ae1127a010400380090b9a269400e88c910720392021c005001201042158a7515b1010600382168067046c5e98b7a8063010c06583eb051e26242c080ff01ee069c16080570901008e4808e65004500ae1068ad8804f026c61c83d68047008c0c18026805339b47278ae11d1e019c0f4840d1626022440c8af90ee239e473d88fd00da245404182c6804f39947278ae1113e0764013864e8047393c0d289011c9e2b8444f81d90482155200dc4f502b21ea446a401186be107a005cb19180a07a2003cadd00162b9456d800700062afc570400b95c200240058add15b200ac0018ad515b6004402989fd09a62b7c386833280232b6c56c800900162b742e68005031a006c56f82fd003a004456187410abe15341e48ad700c2101c03b86f4802300240058add15b6173456c800500362b7c00e8ad30a3a0bf40c684f7005617042e3858102b20784008837d13c20b043eb835505920bdc0f283f4803b002456a871514221c2a00dc00900162b7456c802b000610bc2e68ad50cd6230458a401182b22b74569889b12da00240028ad5052614945ec826280170024002842b00162b7c17e887515b1002e570802315b6080c0028ad903fe2b5456e80310006160409b8009031a11042158a4512f2002c3a0801d06060044447801b057e29fa011c0090f1e2b84008c00915b20634002842b15aa22fc008888f1682000c56e8abf15b50046004800515aa0c14334400b95aa2b5c005895f0aea2ab4008401b800a099c183801a803f2bac197826080372914418897915aa10bc49e8be50036194c5c1895106761be43a3401b9062257414d401195ae16cc3e38adc801700240028a7515be) (ReplayFast.packedGroup 6 0xadd00b22b84004800115aa104c003400180062b640028a0712722b74000818d009a0114250400595ba000456c805315be28ec001cad9001a002400e8003000a0124215800b007e2b8449c8be3032602dc05c80bb02b2160400d80910456022c03c800f15ae01dc262881d12ca0e82007c009003a160400680050856006c0ac800b0006024411580790116010446f80a50072012401f8ae112722f8c0c980b7017202ec1ad845b073a2b7c2a68874801b000456e4005800a000456e400595b20034005801d0006003c56b8c410009003e5708add00a62b7c0048220801b2b740068adf00122b8449c8a4501462a24286898f040e068442e888a801b0004570805315b1002e147800280132b7400b8000800b10ac0528b7f00c9000602c8005104a26340008ad900ae00240058adf148a287451880a10b0200dc581815900922fa44b6892d160200a2005cae1000a20943f6898d02fa05fc56c805700120a3c0058013001e07fc0c4814d0b022c045f9815102ba139401488fb140e28741648529148a00345b788590356037c0db8349009e0052006c93915c1002e56c80050002002402b800b0cf6012412f400b95c200140bc817f055a24e44128926800b00241478005104e0082002c00500162b8456d8d7700ae352c69b809b001200443878bbd056a37fc3848725090e272c00c80571a6e0ad44468ce915c21b9c08f833f001a318c7278b2b1cca2bca00cc0191cca18d472780228033393c0d2806680232b640f3800500162b6c6bb817115d6352c02b8d3719fa00245438c7900f62234008811f01020094037401180322b8456d862d1aee026c56c80571a6e33f463c807b0e12121c3928ad7001200d413482dd003e3994595801115be384c522899b0c4a182c0168bf10062268c01340259726318c2898ce880470694074401f80ae34dc6bb809b19fa31e403d87250e12121c16e8e4f00ce00443764005801600640048005019600bc56b4005801600645708adb0c5a35dc0b88aeb1a9605ec56c80571a6e026c67e80090166007c67482b5140e079c384888d1bfe121c0178c791726023440d8005104e002414780210021001656f8e131336189408989011da23994153846316e6008c1c28005005639b47278bfd00760092015ce4f07ad008656c8009008e00f40cb401195b2015c004828f15c22b6c316858102e205ec28884090166056456b806100ea09a400c867b16020264413802b0066015c2c08269001219ec580802b06ea056456b806100ea02645038ae11182209c49c8bd10052008427d804303fe2a9c407809506fa021c0b582ab07862ab426386d515ae018402b8233050205141d38010808719ec0ac88d104be0dcc1628a490f82020c4284033832e0dbc4cf88f1054a01ac2ac810a805f2b6402b8159001605c456d8aeb00120a3c57088c1003218b42c0826912e600bc32c8a870f8e024c56f8047096e0dd4553867b16020212002cad91da200140384029946628a4478857b0fe5009e231805e8017016404d8ad900ae34dc19d8827032e28c415a8709013a00245148a071bfe1d0c050803702b20a3c0f380051dc200f46748ed1146633f4570858100921fcc58088f11c9e038401c8c130e82082c5a28adb1a9635dc16e881b006600a419d8827032e28c415a809b15b2015c69b8709001228a401e858102b2028401b8a3300921fcc58088f101c20a3c01c8b451c9e281c6ff820b103600cc04e874305ba2fa405b80b91aee352c56d87411826292402281e7000a3b846748ed119fa2b841e4893915ae31e44278b930d2e1bfc5f3802700be002c1c2804306522e1c53440439aee2b6402b8c130012352c69b8cfd15b60cec1e48c7917261a5c37f8ad712c616046ff804515c209841b782b1038211b40368819004a13bc196807318c603b45ed40299d1e0f2456b8c7912c62e4c34b86ff17ce009c02f80290016399404484130efa2d3a01ec009146628c401e40398086276a016c00913de2c0401b80a0804300241478ae113262f8200ccae111820eca00ac939104e027a002c08f00ae02ac04c8003009210f4211858115c22b74016808f00ae02ac56d858115c22b74001828f02b22aac3748005003200840488a5512da08ac2c28741050209ec03c80a9002a0cec03f82a6802b01f4001400595c2023c00180570dd202ac56d8005087a108c2c08add051e056405380ad007220ec415881f15be19ec02a8381002a0ae456b87c70cbe04f402d84b7081e2a1c023816b17b900e6002805715b602b4555809908461604001828f02b2065c034805d008e27b445d8b2b0cba01ac56b86cf009605ac07c822a805b166c1ba809700561d0402880a7005a207c211843d0006015c024859b06ea160404c802b012e1d04028802d148a00141478159032e1c5c02385a90906292401c8ad7059a045c49c8b6e805b2b7c29188d112960b541fc825d0059014656d8057051e056400c802101220144309822b0b0a1f1c56f808b00f22b1c40f8a45073a05841f7849b093e018c5b187d103ad02b63748aeb0e7a20ac02e40ab80b22b72054cadb019600d456b807f0675023e047800300ae0a3c0ac8581104e02a4048822b011601e405581b515c222d43708409053502ae53189268153209c5708939124e1604211801b15c2029c4138add117a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088008002000000040000400000000000020009000000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088008002000000040000400000000000020009000000460200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088008002000000040000400000000000020009000000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 84, 87, 101, 154, 174, 205, 219, 231, 235, 250] 0x400088008002000000040000400000000000020009000000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j10.mp hpred)

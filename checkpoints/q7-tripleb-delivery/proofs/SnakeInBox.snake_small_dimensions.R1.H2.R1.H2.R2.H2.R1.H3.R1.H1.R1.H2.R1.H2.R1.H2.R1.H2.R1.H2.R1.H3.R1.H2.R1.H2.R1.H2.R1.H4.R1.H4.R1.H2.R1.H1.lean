import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021f43a83d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x17e27c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xe45c1380)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1f23a473869)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xca58d240)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xde13c1780f)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3a473867)) (.fork (leaf 0x19a2b44888d) (leaf 0x126645274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xba56d236)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023fc70881)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xf25dd256)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x17627c4d893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0xd95ab248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e29c4782f) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1338b6)) (leaf 0x1be35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e639c718a3)) (.fork (leaf 0x19226444809) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x102145) (leaf 0xb255d2b8)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1c22844f891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xeadce252)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1da3345686d)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xd1d9c336)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0dc17827)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x153876))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14224447889) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xc357f23c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x610a212422843084)) (.fork (leaf 0x1722a453889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xfadee25c)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x17a2d44e895)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x11161b434)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e639c728e3)) (.fork (leaf 0x18622c41803) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e899) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe75c738c)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xce595242)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x102dfe3fa)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ce38c63867)) (.fork (leaf 0x19e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5602c)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x12d82a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x13a2544681d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xdc5b1360)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023f44087d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b7))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10e615428)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 5 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x101147) (leaf 0xb6565234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x2023f4768dd)) (.fork (leaf 0x15629451883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xee5d53a8)) (leaf 0x1a233c658c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xd5da4246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x15587a))) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x10960b264)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a22c448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xc6d8623e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x18620c21803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12f82e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1be2fc5089f) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x10615d) (leaf 0xe25bd24e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1ea3945a8a5)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x114621440)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 101, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x2023846f8d9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1de39c678c7)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xe65c5250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x121812)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x101dfc260)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44680d) (leaf 0x128649276))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1ba2744d895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xdb5af24a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xea1cc32863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x10d613266)) (leaf 0x1ee35c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 23 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d239452865)) (.fork (leaf 0x15623445883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x110a1f)) (.fork (leaf 0x1822844e891) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xecdd2254)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644a889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x123896)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c4578ab) (leaf 0x154878))) (.fork (.fork (leaf 0x10116f) (leaf 0x107607262)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16224446889) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1d22a452889) (leaf 0x168eca592))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xfbdf03de)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1be2844f897) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x14227c4e89b)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e6394718c3)) (.fork (leaf 0x13224444809) (leaf 0x138840))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738e3)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14227c4e821) (leaf 0x1478de))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1298a2)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da394668ad)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x122894)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x103e003fe)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de39c53867)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xc157b2f4)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf8dea25a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x144e82502))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xdd5b3364)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1da3345688d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x110619268)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb8569236)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xf05d9256)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c4748b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x124898)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xba16c2684b)) (.fork (leaf 0x15e2ac5382f) (leaf 0x185703604))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10a60d264)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1a625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc8589310)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x13e26c4781f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xe35bf37c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x17e2ec578ab)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x115623444)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 87 [85, 83, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 14 5 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1288a0)) (leaf 0x1da3346584d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d239c54869)) (.fork (leaf 0x1aa2644a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xcb58f240)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13a2540e815)) (.fork (leaf 0x1121ab) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x1ba354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x15a2744680d) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023f460881)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x12c8a8)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x17627c4d81b) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12581a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x20238440861)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x10ce12266)) (leaf 0x1ee35c63857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(bitC h 20 1 2 (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3a4728a5)) (.fork (leaf 0x11e23445883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb355f2bc)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1c22844e899) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x12a824)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xee19c1b827)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x106605262)) (leaf 0x1be3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1a224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x640a813024043084)) (.fork (leaf 0x1622a452889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xde1b43584b) (leaf 0xfb5ef3dc)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x14227c4b88f) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdfdb836e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ea3545a895)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x13583a)) (leaf 0x3b03e0700d91ac3504c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 13 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1d239c728e3)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822844f89d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe7dc838e)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xcf597242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1da2b45288d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1035ff3fc)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x15e27c4788b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc05792f0)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5a034)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf7de825a)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x144681286))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xdcdb2362)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bb))) (.fork (.fork (leaf 0x102175) (leaf 0x1348b8)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 8 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19a2444688b) (leaf 0x13a844))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11b806)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1c629c51883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x12b826)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x114a27)) (.fork (leaf 0x13e2744d893) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xd65a5348)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xbe15c27847)) (.fork (leaf 0x17e2c45782f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0x109e0c264)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x12e25449883) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc758730c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc568ab) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfe5f525e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1be2844f81f) (leaf 0x14968b514))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xe2dbe37a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1622bc568ab)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x114e22442)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846c8a1)) (.fork (leaf 0x12622c41803) (leaf 0x1378be))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1a233c668cb)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842e859) (leaf 0xe6dc6250)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1d239454869)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcd593242)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x1025fd3f8)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d239c53867)) (.fork (leaf 0x19e2444788b) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x11d80a)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x7)) (.fork (leaf 0x1ca2d452825) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xf55e3258)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1f63dc798d3)) (.fork (leaf 0x1422744a81d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xdbdb035e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c440871)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b3))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10de14266)) (leaf 0x1c23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 23 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1ca31452865)) (.fork (leaf 0x19623c45883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xb5563234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023f47d8ed)) (.fork (leaf 0x14227448821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1de39c6786f)) (.fork (leaf 0x1b22644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xd4da2246)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1021c437831) (leaf 0x1328b4)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16228448889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x12620c09803)) (.fork (leaf 0x1d22c454889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf225c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1be2844f88f) (leaf 0x148689510))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xe0dba372)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2d4568a5)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x113e2043e)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 10 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e639471863)) (.fork (leaf 0x19224444809) (leaf 0x11de34270))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1c22844f899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xe9dcc252)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xd159b244)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda19416825)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1318b2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1ee39c63867)) (.fork (leaf 0x19e27c4780f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0x11e88c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x79072)) (.fork (leaf 0x15229c52889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12e82c)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1f63cc59873)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x145683504))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xdedb624c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1be33c4f88f)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x110e1a268)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15a2744888d) (leaf 0x125643484))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb956b236)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda19422825) (leaf 0xf15db256)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x142854))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xd85a9248)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbe16c2784b)) (.fork (leaf 0x1de2bc5582f) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10ae0e264)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x120890)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x13a2340e80d)) (.fork (leaf 0x1762bc558a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xe3dc037e)) (leaf 0x19a32c6284d))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x104a07) (leaf 0x1368bc)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021f43683d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x128820)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1d239c64869)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcad8e240)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x10f1ab) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x1b235469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbbd702de)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2023fc60881)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12c828)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f63d479873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xd9dac248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1b23542c855)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15787e))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x10c611266)) (leaf 0x1ee37c6b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e639c71863)) (.fork (leaf 0x1922a444809) (leaf 0x11f637270))) (.fork (.fork (leaf 0x103145) (leaf 0xb2d5e2ba)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1822844e899) (leaf 0x148860))) (.fork (.fork (leaf 0xe619431823) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde19c17827)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x105e04406)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16224447889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xc357f2fc)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2402803004003004)) (.fork (leaf 0x1d22a453889) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xfb5ef25c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1e634c59873)) (.fork (leaf 0x14227c4d897) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ba3544e895)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x111e1c436)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 24 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4e891) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe7dc8250)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xced96242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1035ff260)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce38c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xbfd782ee)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xf75e725a)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xdcdb224a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b9))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x134838)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x12363f272))) (.fork (.fork (leaf 0x104147) (leaf 0xb6d66234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15629c51883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeedd63aa)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xd5da4346)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc588af) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10960b414)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc758723e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12222408809)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12f8ae)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2844f81f) (leaf 0x14968b288))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de39c578a7)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0x106a0b) (leaf 0x114e2226a)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 25 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846f8a1)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13783e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee39c6b8c7)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14685c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0xe65c5388)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1d239464869)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x121892)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee15c1b817)) (.fork (leaf 0x1da2b4558a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1025fd260)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1d239c63867)) (.fork (leaf 0x13e2444788b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xbdd742e6)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x85)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf4de2258)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ba2844e895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xdbdb024a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x10d613424)) (leaf 0x3d86f0d81ae34863096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1da39452865)) (.fork (leaf 0x15623c45883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb4d62234)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1141fb)) (.fork (leaf 0x1c22844e891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de39c678af)) (.fork (leaf 0x1722644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xd45a1246)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622bc5582f) (leaf 0x1548f8))) (.fork (.fork (leaf 0x108a0f) (leaf 0x132834)) (leaf 0x1ee37c6c8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1a224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11f80e)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x11620c05803)) (.fork (leaf 0x1722c454889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfc5f13e0)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x17e2844f88f) (leaf 0x148689288))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2ec4f89b)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x113e2026a)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 10 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(pinD h 25 0 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e6394718a3)) (.fork (leaf 0x15224444809) (leaf 0x1388c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0d5a2b2)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x112a23)) (.fork (leaf 0x1822844f899) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xd0d9a244)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x131832)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x11e80c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x6a054)) (.fork (leaf 0x1111a7) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xf95eb25a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x145683286))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x12681c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x10313d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc56831) (leaf 0x63e))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x110619430)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 41 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 1 (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44688b) (leaf 0x125643274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb8d6a236)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x2023fc7e881)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xf0dda256)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x13e2744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xd7da8248)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10a60d418)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a473869)) (.fork (leaf 0x1a625c49883) (leaf 0x13466127c))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x120810)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1458da))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xe3dc024e)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x17a2ec5a8b3)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x102a03) (leaf 0x13683c)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1021fc3785f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1be35c678c7)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xe5dc4250)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16a2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcbd9031e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1131ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ee3a473867)) (.fork (leaf 0x19a2744680d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbcd722e2)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023e478881)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xf3de0258)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1422744d895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x12589a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xda1ac32863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x10ce12422)) (leaf 0x1ae31c4b857))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623445883) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11a804)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1422744c821) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1e23bc678af)) (.fork (leaf 0x1b22644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc558a7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x106e06262)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x14224446889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1722a452889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0xfbdf025c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17e2844f897) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xe05b924c)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c4f897)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x1358ba)) (leaf 0x1101d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ce39471863)) (.fork (leaf 0x18628c41803) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ea3cc728e3)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844f89d) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x129822)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x122814)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15a2944682d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x103e00260)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf85e925a)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1f63cc718d3)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xdd5b324a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1622bc56891) (leaf 0x2bd))) (.fork (.fork (leaf 0x105175) (leaf 0x10fe18268)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb7d68236)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1c62ac51883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x12b8a6)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023c4778d1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124818)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee19c2b847)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x109e0c416)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e23a4738c9)) (.fork (leaf 0x13625449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xc7d8830e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x15222414809)) (.fork (leaf 0x15e2b45588b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xfedf625e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xe35bf24e)) (leaf 0x1a23346588d))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x17a2ec568ab)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x11562326a)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 25 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14622c41803) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1b235c6a8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea3945a875)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe75c7250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xcdd94242)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xba16c0e81b)) (.fork (leaf 0x1da2b45582d) (leaf 0x1518f2))) (.fork (.fork (leaf 0x10216d) (leaf 0x102dfe260)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c71867)) (.fork (leaf 0x15e27c4888f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x11d88a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x15e2a4538a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f63dc79873)) (.fork (leaf 0x1422744681d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xdc5b124a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023e440879)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21d432855) (leaf 0x10de14426)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(bitC h 53 0 0 (by decide)),(inc h 23 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19626c45883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xb5d64234)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14e29451883) (leaf 0x149862))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d5254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1de39c5786f)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xd55a3246)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2c4578a7) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x108e0a264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a228448889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xc658523e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14620c11803)) (.fork (leaf 0x1d22e454889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xfcdf23e2)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4781f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x10215d) (leaf 0x12781e)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1da394568a5)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x11462126a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 10 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(pinD h 14 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e639c718c3)) (.fork (leaf 0x15226444809) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f891) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xea5cd252)) (leaf 0x1da3746684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xd1d9c244)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x15a29416825)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x105603262)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ce31c53867)) (.fork (leaf 0x12223c46889) (leaf 0x12de54278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc2d7e23c)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2102202402803004)) (.fork (leaf 0x1622a453889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12e8ac)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e638c69873)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xdf5b724c)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de33c5788f)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x110e1a432)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 9 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 13 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19a2744888d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb9d6c236)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x2023fc78881)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xf1ddc256)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xbe1742d81b) (leaf 0xd8daa248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10ae0e41a)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc9d8c240)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1762bc5588b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0xe45c124e)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1f63cc5d8b3)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x116e2626c)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 13] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e9e7aa8b1e9f4b3d5458e4fa39eaa2c6a7d0cf6916253e7e7a98ac09f3b3d4c55f4f9b9ea62af27cccf5315753e5e7af8a9e9eb33d645474f959eb22a327adcf5b15013d3e7ad8a7e9ec729c47b18f4f14c53e4e7b18a5e9f2325341174f8f9292087a7c6c94901f93e2e4a480fa9f1325340464f87929a016a7c2c8ff0926188a7c1c9170dae21827c0c2fd05893dfe16c82c69efb154c2e74f7b8ba615142d04f798a3e14844b44f778d7a21c441a4f758d7a21c43774f73988a1b646234f71984e3cbc6144f6f829e254a7b6c94d1e9a044a73dc07500e13d2e54b8a991e8b12544aa4f478116255a7aacb171e5a2c627a8cb35166e3d362ab89530222255a7a4cb25133e2c9a7abcb431e6a2d127b3cb051606266456d4f6b81a62bba7b4cf6915fe2bbc7ae8f691ec23d4c57f8f6b15622b045698f691ea63d7c57f8f6b16022b9c5748adb159e2afc7b38aae9ebb2b144cb8ac69ed72bbc553898915513da67b48f6b1ea62b0c7b08ab51eba2a947ac8a951eae3d247a68f511eaa3d1c7a28dd91bae28927a2cf4514653d1e7a38a409eab3d545254f519ea229627a6cf4d14d13d267a48a789eaf3d5c5434f6b9ea63d847af8f591eb62b5c56c8ac715822ac45598aa915422a3c5408f6b1e9e3d2c5308a6314ba294473d8a4e9ed729c427b8a6c9ed33d4c7b08f5f15d62bb456d8f6515a62b045598f67953e2a5c4c28a989ecb2b6c5628991158d3d8e7b18a4d1e52293a7b1cf4b14a13d4e55b8f3315713d867af8f5d15453d7e7af8f611ea63d3c7a58a7314ea29b45308a6314ba294473c8a4e9ec33d6c5414f5f9eb22a427aecf5d1eb63d5c5424f5d9eb22a4a7adca7b1e6229f27acca891e562a2a7abcf491ea629da7a4cf4d1e92299a7a6cf511e9a295a7a8cf551ea229227aacf551eae375c6ea8a229eaf3d145184f559e8e28fa7a9cf491e9e29927a4cf4d1e9229527a6cf511e9a291a7a8cf511ea637546e98a209ea73d145174f519e8e28f27a7cf491e96294a7a4cf4d1e9229127a6cf4d1e9e374c6e88a1e9e9f3d145164f4d9e8e28ea7a5cf4914863d2c7a68dcf1b9a286a7a6cf4514513d2e7a38a369e933d247a58dd11b9e28727a5cf4514553d2651c8f47929a28d27a2c949144d3d0e00489d300153d0600489d100153cfe00489cf00153cf600489cd00153cee00489c500153ce600489b100153cde0028979000d3cd60028977000d3cce0028975000d3cc60028973000d3cbe000897100053cb6000896f00053cae000896d00053ca6000896b00053c9e4a7894b12c93c964a6894912c53c8e4a5894f12c13c864a4894d12bd3c7e005894700113c76005894500113c6e005894300113c66005894100113c5e005893f00113c56005893d00113c4e005893b00113c4649b800a9e1f24d40054f0d9262002a785c92f00153c26496800a9e0f247c0054f05923a002a781c8b900153c0645b800a9dff20340054efd9016002a77dc80900153be637680069def1bac0034ef58dd2001a779c6e7000d3bc637280069ddf1b8c0034eed8dc2001a775c6df000d3ba636e80069dcf1b6c0034ee58d5a000a771c6ab00053b8635480029dbf1a9c0014edd8d4a000a76dc6a300053b6634f800a9daf1a740054ed58d36002a769c56f000d3b462b680069d9f15ac0034ecd8ad2001a765c567000d3b262b280069d8f158c0034ec58ac2001a761c55f000d3b062ae80069d7f14dc0014ebd8a6a000a75dc53300053ae629880029d6f14bc0014eb58966001a759c4b1000d3ac625780069d5f12b40034ead8956001a755c4a9000d3aa625380069d4f12940034ea58946001a751c4a1000d3a8623e80029d3f11ec0014e9d88f2000a74dc47700053a6623a80029d2f11c40034e9588de001a749c46d000d3a4623580069d1f11a40034e8d88ce001a745c465000d3a2623180069d0f11840034e8588be001a741c42f00053a0621680029cff10ac0014e7d8852000a73dc427000539e621280029cef001c21180049ceb001c21080049ce7001c20f80049ce3001c20e80049cdf001c20d80049cdb001c20c80049cd7000c20b80009cd3000c20a80009ccf000c20980009ccb000c20880009cc7000c20780009cc3000c20680009cbf10240044e5d880e002272dc4030011396620080089caf0ffc0044e5587f20022729c3f7001139461fa80089c9f0ebc0044e4d875a0022725c30d0011392618580089c8f08ec0024e4584720012721c2370009390611a80049c7f083c0004e3d841a000271dc20b000138e610380089c6f08140044e3584060022719c201001138c60ff80089c5f047c0024e2d823a0012715c11b000938a608c80049c4f045c0024e2581d60002711c0e90001388607380009c3f03940004e1d81c6000270dc09b0009386604c80049c2f025c0024e15812a0012709c0930009384604880049c1f01bc0004e0d80da0002705c06b0001382603480009c0f019c0004e0580ca0002701c0630009380603080049bff017c0024dfd805e00026fdc02d000137e601580009bef00a40004df5804e00026f9c025000137c60028023000d37be0028021000d37b6002801f000d37ae002801d000d37a6002801b000d379e00080170005379600080150005378e00080130005378600080110005377e000800f00053776000800d0005) (q (ReplayFast.packedGroup 6 0x39764a889532032426c40390251fe63fd47a68e5d04be40c475f8eab207a4114823906d20223c9c369906f0af23c8c2438954a10f25640f390251fe640247fa90311e9a097c4aa81990306124c243848d12b63fa480582f3113225544a89047210e404479386d90a8a417c14e859910d20abc2f585ed1d9e2454488861f11f2417480e909ca147226480a90a3021e0e6c0a950a392a2254c80c90a31342079c0a98959115a3afc75590a6a14725744a89019204a40b47fa8f4d1d7e3aac85150ab9bea00cc01a8951203200e46fb905b203542a64ac81e72059429e82290a320821af479350a586320efa851d04512a21af4793906f20be15e476f8f23090e2552850cce7055e33a284fcd551aae220c4428f26a13b145c407503d9126227c450836d072a208c81e509b92a6043c1cd8152a1333c9c35d87a0a12f23a44ff88eea12b32e466750939a463cec69250859b4a4212848c3250771423e18c83ba9dbf1b4c76f8866a11b417c8208866a1174104823507d9bea37dc83e82c4a1131b34793503d9d7e145c28a90732079411e822904720da41ac82f8f26a0fb201c83e50879eda41dc4335043a08636ba842d0431b5940f681e907aa0a7414c4ad505590de21b44b4507d806a254444c907ca0ff15cc2aa8ffca0bb24544888968a0fb41f482e8035006e00e47988f2920fd3e263488699205a255a83fc95120fe3d1c06c8f88a0ff40644aa8545202d420e841850aa0ef3bcc77b87229d7f19ec25c84d89edb3b9c77487229f133e244a890452032255480b8487091a14fc79386b11e453e2626484cb20ce420e4ed850ca0fb0bfc83e507592a60d441a581529bd712344aa507d92a638046f9907d0736054c7f9819b12ad41f67988037007237cc6fb89531bea416c01a89511132411435e905d20fa3c9c06c8f471c0237ac6f48f291bbe377483a908312b2408c0f381f12082417c8378f89206e023c8238019022a3db40a983a510ce3afc83b50759e6200dc83a895d007237cc6fb8df520b600d44a88899208a1af482e907d1e4e03647a38e011bd637a47948ddf1bba40947fa907f20a9420e82289510cf61a54820905f20de40dc2bc904720ee219c840c7410e6e1c9a82ad02d20a941fe7a6904512a219ec82f906f0af241dc43386d31e46121c4aa50779dbe3c8c2438954a0fb12344aa5075806a254444c90751be637dc4a98df5006600dc82e80351c0200e483e905b12a603647a389510cf612e434a84d9206e41dc1cd81530336255a83bd05b208e254433d89531de2410482f895720d6066c83b507d92b2079c4ab507b8cf612e483984d91d56145428b8f2712d21b34488887d10d541e6188836aa0ef0e940a94ef1a0b6411c7558f311bda3f9c7938ef11ee941d66f98df712a6380401a80331bea00e406c905d1e8e00dc6f58de91e52377c6ee90251fe60e6c1d2907520b6254433d84b909b23aac44c89510cf63d3482d8f31208a41b4793905f20d61b4c83785791e46121c4aa5075a012065c82ad0551f1141ce49289150d2624e281ed07112d240f443f8868a0e341ac430887f122a25a2837c9510b3a3b242cd505fa0be2542836c6cd1de641ae4318a1910cd41a67678ecb0b31419e26484cb0a1541068208950a0cb201c22d9036a0c712d423f506185b6256a82fced11d9a166282ec035006637d401c89511bee416c80d868512a9416e3fc82c6a0b34054811901aa0af17ec29c50559eda023c1d58114a0a70a244d9828aa0a33c9c7f386f10d621ca2827c5750d1a17542e7504d92a60e8c7f9504b91660daa824c75713be1d52823c7350e761c9a822c725141a1c8a821cda91e7e36aa820cec11d86166281ac45b206940fe30486071e4540f64888843203a25a444985ed1175409e3bd9026a07719944ff866aa0731d744498726a06f14144f48506a06b1a4425c8504a06719ec25c84d6a0631fe4163502f9d423c8a816c95903024022815ceb50f9540a675b859aa04f1de4791502582ae254a811c68512a940867588ecb1e4d407e2e389f50b9140763ad875d12d1406e26b89e909a940663428954a02f25442cd89f50b313bc67598fe71e4e3bc439150158ff20b1a809cbd303562f52808c74f141a1d32807c6c111f620c2806c1c312b13f6e7ed895aa0173fa47c15009837e2562803c319063e3e0c4ae50059e4e3f9c3658754a00701e424b895aa003254c087839b1edd3ffe1cd839d0b8d3ff679686030a7e14e27fdc9530aaa171a7fcc2ad05523c927fbc2ab07be0a727fac8ab115a3fce0a889529fe325543ad875d0c32188447c88f512d2189c7f7c6251fcd3fb63a88a090ea93fae47f890105093fa640f88211e453f9e3af87591e4d3f9677288151e453f8e220875f0e513f8618983c09fbf0c947eec3e707713f663e78fd89fb73f243ce8fd98fa63c9a7ebc555104214e27eac9530ba227cc2e54fd392ae0fa4043819c9fa30fa41dc4fcf8d7e21c44194fcd8ede1dcc7914fcb92ae069c4d281a29f93256c3cc8ef10f393f1e1e686189f8b09147bf4fc39b96376a7b8cf7118653f067b88c309f7f3dc46174fbd9ee230b27ddcf7118553d5e7ab8b4e9f733d5c5a64fb79eae2d2a7dacf5716913ece7ab8b469ea33d445a04fb19ea22cfa7d7cf5116793eb67a88b3a9f573d4459c4f559eaa2c8a7d4cf551641) (ReplayFast.packedGroup 6 0x11244a84fa79f4e46945868b030a322c128d2d1a51eb22bbc7ae8f5915de46948e1917515c22b247cc91591e963e547a791711f26296c4be8a5c9ebb2b6c56f8f5d22e9470e56280a5158d47064ac866313f2199a867c9590cf6433a8dfc13312a146f612582511e4146ee05980b11e4146e633a849309b546de4a981091edd46d62218ebea367254c082815b204946c65c285db170d46be18e8f20a35b3d0c20551ab9e521bcc22c84309efb254c2e98f7ca353254c7ea91170bae3c9a8b8d17114dd3d667ac8af6a2cb45946cf51a7a2ca36728d2cf5915f13d2e7a58a9aa2b3456455551a392ae02240f99160a343256c36087f30f31467e2e48952a33b256c17386c10f41466e64b8267193146661c088ad06220dca8cbcce70faa33a28cac4470e55464e2f481751e4e464679b8f24a31f30347b28c0aa31b2f845e08bc8a317325c3b08c98a3131f644b45187858a263c16751858d2219828c1c95b1ff246064ad82d90519452e7f3914b1e4d45fe0aa8952a2fb23e447a8968a2f70b2c4dc82c4a2f30dcc4dd836aa2ef1f443e689689fbb3f744ae4f6387de45827d0c2d305ea0b3a7b5c3a306e93d9634a895903da255a7a9c959039640f27b0c18b03123c827afc54312a93da67468e950e453e7679484309f3f255431089f10c393d564aa88fd1ea3150c30c4f579c4a38fc7904f4985560a9c4b35173a2e63d247ab8f511f522ccc7aa8f9f1f3a3da47af8f611ea62c4c5818b15158a3d947b58ac7160a131c54c4f6b953e2acc7b58ac7160a138c5544f6b95822abc55f8ad515ce3dac57d4f9d9f3a2b3c7d08f6715c53e7e7d08f671f3e2b9c57e8f6916293d265a88b5aa2e72dbc5b6917316ba3d245af51739f522cbc7d88fb91eb72d445ac4fa99f523d6c7ac8afd22e63e7c5744f5b96223d6457b8aef161e2c144cd8b029eb345cc5728ae31eca45d67cd8acaa2e73e6c7ce8ad09f373e6c8b991751eb23d6c8b88f62a2eb3d2c54e5173a2b22ab28b8ca6b08ba29b28b7cc191e72306a8b6cc531e6e31528b5cc610dea318a8b4cd17100e34628b3cd71113635ba8b2cd9b21fe36627cbcdbb1e8236f28b1cdc31e8637127cfcf9d15aa3e7c8ac8f6115613e767ce91631e963e5a8b1d159155d45860ce8956a2bf255447e915d8a9618628adc10702b605528accaa71e8e2aa28abcb03160a14b42938f26a2ab32446528ca7192e326464589c11905454e2238949009545467938f331e49453e114824b042145362a985cca2971aec39651498fde1fa44b451478eae1d44776914588a23c9a89dc7632275450e2468622a283187c4aa513f8a96187a85dc2e305b242ec26d513d9aaa0d6c6ab513b8ece3c9a89ccef71dde20ca89bc777091211fa89ac4e709b544ce7a68f47033944c687e912f896a12dc791512d891e3cac3bb849920c544ae4aa88ff0c3544a64aa8ec51d82186a893c9551d2e3c9c7648ecf0c3544964a985cb222e3a5c793512392b6446c508879ea24320d45028836a23f3aa47598506a23b4454313901ca2371e5c4ad51198c2e255288bc95321be3b0c2e551158c5618bc7f3511384d609a4792511181023c92887cbd317aa18cc4aa510d99ce33a485087e112b5442e4ae88e5142223b2884c1a712ad441e1de895ca20b0a6c721829ea20716744a8510192a63b0476485c8a1ff243c4aa50fd8a123a9487dc5131e4d43e647d881111dd43de086819ca1eb029c0558f20a1e70cbc1968f20a1e30dec1c28966a1df1dac3b68f269d4b14247528504a1db07040e389af0cd943ae3cc895aa1d30f2c18c83c0a1cf14a42958968a1cb21cc437886d10e23c9c291852512d1438e6aa88751aad43863ee87e31e4d437e2e38952a1bb0dcc4df836ca1b720741b650d997a606cc5ea50d78912135a86ac5f50be225a2869c5f30bf225a2868ce291e49433e4ac85790c0e198a866cda107e2368a862c9590cf64312865cfe71e4e1ac4395505987324162864c5cf13b61732863c67b0cc543164ac857509721a4481d50c392a63fd41d290c19342054a85fc6cd20d642f643b887d12d142ee247895aa1732e2c5d050b78a2a41f628b905c9bef37d46fb907d0589416611682629bd72774287507d806a254401b803300723cc46fb8df51132408c83e90171bd615144aa4deb92a222646f59058a0fb41f44ab50b592b215d433550b3864a0e641b550b18f42256a857c8af1cb942b636b88ab2021429e192909d87360daa6f5d0151bd6411435e8f26a0db3b747718724a07b07044ac503186ba259a778c5150bd61a82830c953204a268c7f9507b90ca28244345069a0d22542814cebb2051422e2bc90678a8214e272fc4c90996142272ec36b138e0dba83cc39920f1421e27284f709bd426e48b8fe910c940667518eab0a15428e6c18f3d1b0942ae49289389be726ac0e0507da0fa00d401b80331c0200e46fb8df31bea3ca4855895312a23cc4851895112a640644038f312136421c4a889532032426c4038f31097239740f989a103ce07dc0f18153207622b412f8579072a397c7518e991fd23c8c37886d30e9a1d5c2728fe71d7e1c448464e5f92a212e481d88071cbe41cc2bc8f310a16419c28285150a2e0bcc8458893113e22844b4905d06da3cfc411896720f621fc43586d31e46122483082c6a1173aac798908b1de1))) (q (ReplayFast.packedGroup 6 0x335a964cc9d19614b1e8b58c86a58b31cc643516d98e632328b7d16f22d949a65ec8beaa4db2f645f85271a4ce2f127ddcbb117893ede5d88bca9f473e8c5d05265a4ca2df27decb6316f949d69328b76a4f32d8c5bb5277a4ee49e46765277a4e649dc66c5273a4e649d46625273a31e49cc659518f9ee6463c64f4f73a2d63dcc644516ba2d63ef47db8fbb187945ae8b58c749f7b49bc7de9271180549be935926f17d949ae935926d17b549ae933926b178d499e93392691765499e7d1926717453e8e7d58fa317193eae9328fab16f139ee7958e7aa4cb3ecc9328b649de31a0c79c8ef0a5873cac053807502fe01c28a8c26b0eca1da41349150a32717840b89192a0af15f440a8f2d0aaa150c82b50638ef6121c7958605093e418a845cf2d1036181c84552c1916a161a95fc91b0ab54af649487e6a5770fcc1eb52b987fa08ca95bc3fd03f94ad61fe817aa5670fec1ea52b187f60e3a8b2c3fb05dd3e5e1fd8220a2cf0fec0ec4f9b87f603fa7d4cfa91f3545667d48af322b2459c5854fb39f523ecc7cb8af4a147428c8b2527ba4f6459293fd0a324fd4abe93d927ea55b354c6b052ab9aa23582954cd531abd4a9e6a88d5ea54b34e46a352a39a723512950cd071e9d4a7e6728cf8a53b338c67c529b99ca33da94ccce319ed4a5e65c8cd0a52b32ec6675293992632a2948cc9519514a3e64a8caaa51b3e9463f4f7197ee3dc2945cbf91ee14a265e88be2a50f2ea45de5173a2e62e62942d173172d3e6e5798fb29f533ea47cd8acc9f532b245704fc39b663f0a7d3cdb11f853ec66d98db69f7336c46db5283a5062e027add28316fd45ce941917317053ed67da8b66a5074a0c7ad8fb91f623e9c7d48b30a5073ed45b552819f6a2da27e1cdb51f85410e6d39042a2cb365c8b2527f9b2a45928d3cd93234d49f66c891a6a14735b4851527b9ad6428a8b8cd6922e145a66b391709f2735947c94f4f9a2a3d3a7cacd131f29424e688909322d23472849d0931a5149e666a9277998249d665792739936463e6428f73a2d631c27d2cc431f493eb66208fac9f5f30fc7d7516d98763eda8b5cfbb22d645b461c8f73189145b68b68c56a2d745ac6324f7198123dc27e0cc071f813efe6028fbea2df30047de4fbba4e23eec8b78bff231e303a8b7d16f183949c65f4926f97ae49b65e1926b975e49a65cf926797123e8e5ba8faba4ca2d827d9cb0922b149968b392651f663eac5948b071f4549965a88b52a2cf2bc47cbcac915b93e6652e8f98a2c7296c7cc4fc39f86458c7cb8dc0a2c7458c6e44fc39f86459c7cb8dbea2cf458c6e350a3a14636048b38d76a147428c6c55171a2e235fc8b38d74a2e3428c6c44f939f2635f48b38d729f27428c6c34f4f9e9e45a46904f4fa12634b27cacf9522d2347a7cad0931a553d2e7a591691a353d2e8498d269f4b3e947a58f7318a13d2e8b68c5e9f4b45ac6364fad9f5a3e947b98c4e9f4b45b462e4fada2d631aa7d7cfaf1f5a3dcc6264fada2da316a7d7d16b18d13ede7db8faf1ee6312a7d7d16d18b13ede8b58c669ee33dc47db918f182d3ede8b78c249f833f047db918f18293ede8b78c229f7f3efc7db918f18253ede8b78c209f7b3ef47db918f18213ede8b78c1e9f6b3ed47db8fa7165a3eba7dacb5116ad45668ac8fb51f5a3e94595515996a22d527cccf9922b23d2c7ca8f4f1f2645c2931c54d12a949866bc88ad1af5497e40d85430c0647c2861c8ab21854626796810901d944366738ce9221a46228cec2dd2339497616e895b11f6467292dcf2b090a11fa8a6c9530ba6453292cc8070595453e797914ea4af3cb418b80f301d94956795809d010601c289bcf2b226d494e79584b5226d42964ae83cb2149419e7969066a1cb3cac0438070a1f343e44ae50e790da21bc87390e49e773cec3eb880ea4a33cac03a8070a1573cb408580ec9e873d0c85550d7897a435a927c807058949367959062a00f0c4480350739e8641ca7bdcf7b12a1492e7b281faa4933f444ae4f759e6e3dd27ebcf2d1fad3f7e7ef895ca48f2c1428c8b02a48b0a7c4db82a0a4870a8c4c3829ca48313644f184dea47f255431089e50c3d48f634b8f431162201449c5029a052254283fc82120fd413e8278952a07740ec4ac523b8b96254a91cc5d112a548de1dc895ca46b0efc4ae52338c3a2552918c61b12a948be3108954a45b3ce4350522b8b9a254a914c5cf12a5489e2d18950a44b0a144ad52239e5e1aba79ecf3d1175488679f8920a43f3cdc3774f419e82101290ec66712b1486e3318958a4331e6c4ad52179e9a253c2ac52159e5e0842909c79d12b548467988472a41f3cec407520d9e5a03b2905c28712b54826144895aa40f0a344ad52059e760c3a901c28b12b5480679a8570a3ff3cac03851fd9e5200c28fdc15312a547e609d8950a3ef04d44a851f5826e25428f9c13912a147c67968538a3df06844ab51ed8346255a8f5c19f12ad47a679c8208a3cf06944ab51e58b3e25428f1c59912a147862d08950a3bf166c4a851dd9e8224ca8edc8e912b94766476895ca3af23944ae51d58cd225628e9c61912a94746477895ca39f23ac4ae51cd91ce25728e5c3bb12b947260e28958a38f3cac23f51c58cd625628bac66512b1470e33089589ebb3d0c2054f59913243fc41851a5808e) (q (ReplayFast.packedGroup 6 0x45ce3398954a91323ec35c8830a927201c1625285a2c64a14a498b71292252248b954939eb645caa48d40d16b9523e69788171a61458e5929263164d3e667cc844722c5523668687f91a15522e6dc8fc2a9133ed49415487a3622d7aa42c0af2785520e4ad84910fc6446a750cea11d3e1412a40c88d11163c9a724ce4b1c920a7aa3fc753222e3f9a921c2270552490aa3ec6b10d92488aa21d44310d151ee16e82d0a8f31524a3bc6b7106151d611682f9054551ce01d91fca8e33d142499202a8df25542a492311da620caa36c513087e4e3ca35c9e109b151a628a851712d1519e4ad86c3092643aaa32c9e32161518e7a2849320a55186793845121f937de6fb804f23f9517e17c88071fce4f8c992545d92aa39bc739854926463b4c8a0545b87360dd2a2cc72b0e5a111c44d91bea8af1a14221901aa8ab254444c854b202d514e28a868109bd514634086872039513e344900c9d97474c7659232a73b2554342939ca89b00fc8fe501fa03e254aa25c6d31e4551264a985d30aa6467aa23cec5233d51164028f790ffa435686a9210a7a301f49e854439dda2182a20c3db287f0f0c1e0543d8a3a146c4b4543b87020db2a1cc24d286f0be48c353c19fce4f0479353e19fce4f829ddccb5199a337c9dd54359fce3c9c35e872ca86720448ed53dfa7be1cb2a18c3e707813dee4a885d30a8a3dec4ec9226a85f01ec9e8542d86ee259aa15c95903ce4022a14cea71d62141aa13c8ff246550962e98f26a8473cb479154218d66488aa0fceab1d46141aa0ecd4b1ab1506e5c2816f170d50668d88b7324f1505e1e88f40a82b331c8acccdb19dd3d9e4aa923113da48ca7d4cfa91ece4562a09cc77191550465c285ef170d503e4ad8077055a414aa06cb8502c62e1aa05cce7057633a2a04c9511e4a4bc40209346a80f254c2a988691da248a2a02cd3d1a95500e4aa895b1d5a124489554019f723e9a9ffcb850bd22e1a870cce721c233a29fecea91d46484a756ceb51d5a484a9fdd0b11d5e43aa9fcc6b524454fde0be817f1e414fd63a88a070ea54fce2288750a7e314fc79153ef9d8a3b4c83553ed970a17845c353eb986a1b1461b53e98d8220ea9f3cbd30c5a2f529f2c53b23e14f8e40384511fd94eee94f92d32542340c9518f9527754f86793914b0d764f7e4ec872aa7bb201c22d8750a7b71524439882ea7b3122c79153d7a3e23c8a9eacecd22814f4e66f8cf2a7a301cc8ff53cf99e6340a9e6c24d26ed4f2e4ac81ef20114f2602b9302a78f3a347428506a05b07a481653c59fce3c9c3658756a7870b7416353c18d7a1ca29dfc5431e454ef68ef8e8f23c14eee9538d3727664ee66a093b79a9a356a9dac303230d4ece9579169208649f47dc90851f4d4ec62a591e2a75f3a2c74a8506a57f4afc2c253ad859626f416353ab8ae615dc79153a9976a2f229d3c5f723c54e963938a010e514e8e24591c6a7430e6c1b5539f88b642b29cec54523a54e6e24391c6a73302bc16e82caa72f20c47668838a72b10d47ce53938a1e279c28453918d8242663928e910e593f6e4ad8fdb1fb2124484c538f887e144c26e538d870243729c5c511093a142a9c4c3811ed54e1e4ad86c1121a43aa9c2c44311321c929c1c49f238d4e061c98374a6ff1fc4221937aa6fb144c810537b89261a1426b5379889e48ec7498508a6ef0e8c1b553758d82152c7ac534b8cf64d2a9b9c95707de043c8d153719d2a3a4426c536fa3a63ab48a0536d8a22123426d536ba6224c8a9b4c38712a2152c44e8836a6cf4ce414d536592b624348d050bb85c2144485d53638ce642d29b0d23707d2255a9afc7110e1220e29aec0a9015a3c829adc8ad06dd4d6645683a30e994d5e41b93111d1a3a4c8f15355a3de26848f65353830e061496d5351a61245fa9a7c181262d4d36339934b8aea19b29a4c8ad06dd4c2e1e5930aa68f25448fb899d23f14d164ad82190552481a9a1c8ad07321d32926c81706d944d6244913524994d064868954a67f470c4fb921ca67b10e47ce533b8afe15f479153399e8e022428253378d1e1a4c82a53359d4a142474a9310a24b1d343a88ee922494cce8538952a66315ec2bc8f22a65f10ec7ce532d82164832976d1bb25d94cae7538eb10a154ca648686c11065419e2bc9066a64f123c28884daa64b3c9c7f386cd0ead4c8e41c88370d7a4c862a48f269de720dc7798830a63f204c40a8f22a63b1adc911531b92b612449198eb524254c661bf836ca62f02bc973531582ca05ac7fc531382fa4622988c87110e63c9a92dc49924b54c3e7b281e724394c364ab91e713164422860c95321823fca985d0ff23994b8612280ad25c146be18d91aea613078c0fa8966a60f3d1c24f829ca60b084c90a5303807602b48fe53018456485297fc95d07d248dc97ec187030a3c8297dc21524294be6347866f24394bde0ad815f1ff14bd60e581d324394bce084920ca5e3056c0af8f24a5df02d4976c2fd05a14bae1e583c0a5d31c6c38f8830a5cf079c0e581c6a5cb255c08281ad23dd4b8e4a8804302be47d2970c03d23f94b7e26091c6a5bb0bac3f9895aa5b7094c12a8f20a5b3206440d8f22a5af206496ac6d124453b967728ee110c14b4e6798cf521424b4666d8cbd198d3d2e6998d0f1e954b3e6758cfca59b330c66e52cb9986) (ReplayFast.packedGroup 6 0x19d4a2755df8cea1a2480653dd85f24f729f1c2f927c5577625c868f0a2a1422999c57526654da61bf9368a6c74d8c4ac53618bfe25743009360a5f34be44ac52d78ef24b5a96fc5fd09164b7aaedc95d11f6204447355d9862a08ac97d5319848a4c62aebd0ff07a5564e02a9592a60b090c1939304a2271d9488987692a0140c621d9030aa5f0d84a9755d5863608548a7532d86524cb2909d21312b5574e0bf80b721c94cfe99f8958aba317ec29f857923e1573e2fe849909064b7aae6d0ff1186441aae5c6c512920872a4dd49b170d3ef69408fbca3a3245c8e855c9816a0b2aae3c9510886226480b55c5864e0ca479055c38bfe4732ae0c1c921e156fe9109468ab7b124cadb55bb887e1caaadcd0f3242956de360890d0f4556d629f91d2ab6725743b88917286556c64aa84932b5f1a148af55ad86fe0db2ad5cd031f2956a622d90deab4f015c8fe55a581723c82ad1d3110a9220caad0c54323e144264ab81e702124422acfc8710d9e2192aced4431e4d566e48591dca4733a4c7439238ab333d948045597830250c2acad2a12545564e04f9472ab233eac7d190b9281a2dc27c7c6c51f1d563e677958da9ee33fc8495355a6aa255aac5c4db13aa1372a12c5d72849522e69d8d3d1a9e4ab495790432916421493e94b1a96245a2ac4c90723b94f3e66f93cf1f29561e64b89c119314b3e9678f4aab0b1c1c637558388b61d42ac0d55f12a555fe5e48bdca95b254422194acaafb02dc96d557ba2d24ee6a7a93b8a2b7456c4a9557991fa20e2abbd0d92026259a915c9530aa622ac8cf89f9245555d62a38830aae723f4a5b542d86fa50b2ab8c3e921d155be408931110d155b611492faa6030c9c98050318aee46aa87bc95707de43da89ecd551aae44f4818556b97a653745ea556992a2072c8fb5567810a47faab2c09d013e3c82a97c35f1e4a220ca97556399e6356c6818d4d1f2a5586a7a8d40aabf0e8c7b7555d8cee556e44a91dcaab33d1caa75557900e0a8aaaac95501e603dc4a8867323a5554e931882eaaa33d34906554f853e26d414e554d81e603d4419554ba3e63804868554992b6481c4c1920aa18f256499890c6aa773994730953b12b1551e36c822d2a8b21ac4f98864aa87022414f554191f62044a9c553f8cea2552a9ec6750926135aa99c951070e54caa9dc6732662486aa9cc83313de20e2a9bc7e3262254d679882b51e4954ce02291beaa6323fc8e9552f9e623c9aa96c8fd11e154ae4a991fb12fe45faa94c8ab1f0551de79192d928ed549e70e918912ad5476a8e8954aa4b204448b88f0aa372044a8d552392aa03d447e91d2aa43498c8fa551f8ce619e48fb551d8bfe457a817c10324193a0e7418ee3205d546e48b902711e154668c58ca0aa2f1cb484c8ef51e4d54560c18956aa2725740c08fd0aa231fe4167550f970a2e1c0b881751e495436044829aa1f7144487d550ba37e38ac8fb550988b61422982c22b2609391e7238f24a69b1a449a65507810e4942847c95d0796423aa82c4bb09b5540e261857b08ae4cbaa25c95311563feca2590109eb31adc7ac55019e6a3c9aa7fd2d926394eee3f687f712d1519e4ad88ff28cd4ece3629497244551964ad9465243149869308d4f255a52c49d9548f89724712a46d261291a523c6538cb719424eea7dad16316e6254c4a88b5f281a3ed45bd8b8ea9fb49849d9527ba4c249ea950d48d25413d2ea47948d1e953e4e9308f92a12752348495281a2c64a028b7d3eb22dd45ae8b193eb1f3245ac6464fafa7d63eba935d1631f3249ac5f84fada7d63eb2946d3eb25193d6e8b18f5aa9f7458c7da52659f32458c9325283a2c64a0a939cf9927d6458c9398cd69ee7458c9f58f991ee54b1e7cc916327d64b1a938d1631f3249c28c7cf9922c64fac8c78cb0a4eb3e648b19274a4df458c7cc926ea9f33e648b1926b17d53e8e8b18f991f453eae8b18f991f553ece8b18f991f653ea68b18f991f51499e8b18f9924ce2f2a943d285250d4abe93092aea1474984851527fa4c249fa8b8d26122e145a69309168a54b523c95252a3a91e4a8a7cad48d1f293d3ea468d091e9d53dea478d34a9eb523c69b54f3897a12fc79154f18fee4772a77c3eb072e0c140fc8f5ca9db043490654eb9e4208ac14d4e01a37e38048f954e992b6086c16c9224a30b46144ac54e792b63c8ca6886b521d553962ff895912ae079c8e454e392a20e2c8df80450092406aa70d18d17562ed2a6fce71089e43f2a6ec6310c5a3c9aa6dc2f90589536679393110d9a219aa6bc951039646faa6ac8ad06d5534e36993f8a42748645009212a9a31dd43bb8f22a99f0e6c0858f6ea86723eca19522792a2489c4f79102a99b256c7fc9052a2a3325c8a88c98a997116c455874ca9930ac415b8966a98f09041238f20a98b0b7416554c392b60b7482954c185220a4c8b054bf960a146458154bd958a12ec56354bb92b632fc8509414a9734c44408907aa96f20449888836a96b2564a59c1e7239152c68718d5aa95f1afc79354ad8d0a477aa40cd552902355aa55cf9922c63eac85c8fa323622dcaa54c387294f0db44e5836ea94b0e1c1b854a392a6079ca50c10f22fd527e8cd949d991631bc63b549b970a50342f98950a933410c93e90852915525e37886f31e45525612282e1058d)))) (q (q (ReplayFast.packedGroup 6 0xb1c4ca82ceae6b3f2481057338aa621ccb4e5731aa2a06048e0572f81e64832b96c03f2ce15cae8dd82c4ae530bf41625727897220049c59460ae4b3b147698866a31f549c6f94f73adee32b4a5e8f732592561c8c75499a19a49fca4c5723a7ee4c5ab90cf3912cd5c7e9319606ae3b150caf1571b88b63a948925719adee52f493a90b929223e8a9cac44b272949b69368fbeae2f257447e95c2ae2b2544079838b237d5c4e87f833b0d8220e2b88c3071eb95c3e19d833f24495c36077920cab0f561c64150cda19a255ab85cbcf23195c264aa87590ebe3f9cb83c48d2bd75bf4b815315a62a57ac7a45705a6761a44336530b8796257487f930b1432473ab81c4db13ae137ab80c95d23b2477482e53d59da64f52b7fc1b112ad408630891b909ae3a3481053f1886e4fc2b7ed1d3204248cab7dc0f325e55be64ad86bb2d6d5bde5cd951517395bd61c3836ca9c32f045e694e0ade725741e591caade325741f496ab92ba5aac91b56a58fe25a92b77d1af06d95bb677496d30d9a3dd2b68c45b2da15baeab08d4cadd321c441c5269a4d245bab73c44500922542961c08725855b968d7836cadc74b2c96756e190e254e2b6fc6cd0ea55b76150898b05453ba67748ef72a895b6e5e981ad17a95b660d88bab17aa2ed4abf56d792b207a405a9008adab07a40e580a1038d5b4e7758ef92a895b4640382f911561b34aa28ef70e9d5b3e07c91f4ad9b498c41956cb81460b32b64c89b06dd5b1e18c9318ad8b0fa48d156c3863a46eab60c7f9059d5afea5e8aef297e3eaa7d9d4bd1f6558165db8bc92c855456a8a960512b15af61f483bcac5f0224b1756bba9ee323ab5bc95b0fe25adab5cc95b059e1fccb5bc49322355ad61e58319211e26b491a56b385ba5ac605182caad5f2f9c32c8be4ad5b3c84043829aad57272488356a984da0a8ab53c5fb0bfa3c8a7d9d4bf1f655a9621c872aad470e1c1b756a1a07e59cc4ab569f8df21bec26b569d90ce282c43455f585aa57d2b4dc951007646faa80c2b50fba5402b4cd1a5008a1caaa86c3ef2a195a5e156807f24895a564ac867523815a4e36c8752ad2325642ff91c0ad1f022414d568d9f7e2f745f75113992e444c64c568ba9765632b44cff924860a7c03f8f249c33489470c9206ad0f17848cf568592b6124cb415257821a495a7dfd2831f7d45be941916e9f834a0c7e0528ba5064a2a7b8d2831ee13dce9418f72a58f4a0c963518fa506463ab41c95b11fe43aab40c29b053a0bec7a4567f91e651a2b3ecec7233d59ee4ad8f251ff2085c9015501aa023c92b3cd4dd2619389e14f829d100e1b643ab4e299c52389c8f9567781760b1ab3acd491f4a353495694fd21c6356aadac955092656d2b39c95903ce4022b38c0b300aa47f2b37c3c507925802b36c3c91e8159aeb0396699de63b4c793566786220e041b856659c16383c8b05663821e0d62b30c45d08aa3dba70ac2a31c2a0a6ab2fc44312a159764ae88ff0ee2476ab2dc24d27730e8c72e529598ee32448aa928f196e4a54665929919be565467992a72b564ee4a7e5659897219d433656579d5e1e343c59516acab23f44aa565388aa586ab28d4dd12a9593e44d837f224159361c3836cac972564a5a898d285559265c285f7170d4f9e9f38954ac8f254c22d8691222d591664b87691931590e5ef8bab1f7558b62ba962d06d9590644d837f105d58fe4308a1510c558f68718d58aa5f35546ab88852a5d58ee47d9524ac732554245860523a558de22985d7247558d624f8504ac673d948e45631aa4e474ab17c1e922c158b61c38950ac57180c3028f22ac53325c8778c98ac4f254c0f39000ac4b57bc4ea9326ac47022417e829a9e77149479d56218a4614a484f528397fa549c5fd52a5a54a4a0cb0f8b7aa5074a0c5c9561f970a2e1c5b989a916e154be6aa952f1aad58764aa88fd23a5586e25f933cac334b649eb561792aa17fc47f849324c619d48e956158a961b04b09c82f2c232854418560f915a0daab06d0ff07624762b05c4571e4539067208e43240558262ff860112ae25741f39090aacb559473d56079066280c41b56058c022552b01c4c109863c8ab00c16102ba259aaffc807059d57f637a82c6ab6b255447f86850c0656d2af9c2f92be557ee5af8fbd12a22e3c5c8940d16e249e2afcc959015e072c6f9c9591be64032af9c23d2be540b68168958abef12e4336519799de33c48cb8cd3259557d616f8966abe70b6416753858d6e4e12af8c0af292957be247851109b952be47d9311296e55042a394aeabdb0c9c19495a4abd7059c0b68ff8abd3256481e89932391579e4829220a5134a245e08bccabcb43cc91b55e391fa20c27d7c95511fa4dba99ac4d91d56135a99bd33726694d464a982ab054e4bdc9a854f5a0aa25a44828832a88b1144a22536787d24d9a876d0ed24354a8695094f49e9f3d3ca7a52a39e9e4a8a7dfcfbf1f5d3d6e7ad8b92a54b4a0c5ca54f5a9ea4a927d2d4f51a85424e8498ceb1a013eb67d693eb1f4a3202af0cfad18f953de7d68c7aa127424ca7b4f959a0a3e52ad2c0b72b49549e3448954ab4739bcad154ff9cd253faab6d1bd1e4246bcab6531ba6362552adec7f12b7940be077902e9c433884a93548f92b21a44a4754df9cde537aa69c6f129a550cea19895ca89f) (q (ReplayFast.packedGroup 6 0x5ebc897586f8d9a5d7477a8eef0f4561b680495272a0961ae56d8b5f12a22bbca5f96f6b0d321c4366886aa6434c8489056cb85fa5b2ac33c2fd2a853d5e4ae96f125fe061c7ab586592ba0604b5558639cee39c473a94d8b0b32f045ee964330b255aaa4ccbd317aa55ac0d881ad23214ab66a692ad21c65262c30ceb923a55ac617e96b0afd30574bf4585f9f4a3532c2ec1c9038d45469f69150b0b71b4ca654e7d9cfa1372c2cd3ff2171615e43c9468af635ec426b58558db20a6ac29cb5f12a2254c5b9940d30615466a8c9756b0a3322cc1d51c3898a02bc8e1584f99ce33a4c26c2b30572259ac25cf4924895fe6641918b2ff161267a482a2b08f2dcc0a68b70af0f3bdcbc350659e8e4192c22d1bb2e51610e5f98fc0b0830bf405a917aaa030aeca80583f971e5d4ac1ed193170d60ee6509756b073257447f8605239960de0229568b06b21bc436869108b6142475298339ef24c42c18d279217160be7a29386a5a34b4467757778fe25ddac16ceb30f4560ae21f9310b05304248d1582785fa46ec8bd581bab5633bcc0d5825a376559aab1cca525325d44aca8ccb254e337cab15823a1722edac10c29b1c7a6072c0fc08126a96076882829b1f231b647c8581bab1a59d2c0cc6912b51605e85c8fbab02b3fe488858139a9642146ac8f93234d604617e80b522f5603e8d39084b01b4b1488992c8b01731e464555018fc65402c04d0b70a1d601e87d8f470a1d601636c874eb0073284bab8cc6b0033804792579191f65e42bffd05d11e14ff628893fd0a1d5ff69888866aff72e145c3950f1e665e12bfccc8b2919558eab194fcafeb55846c797f4afef336cac7511185460a7c11291109c8f2fbc7df4e1585463854723527195b62bbca5f9270afeb3534a4ccd5b22d25262bf9c22924294a5633a9294a4df49bc8b7559da80e56729dbd2a72ac24edca7e57779fce5ddabf8c43f0e4d5fbe7ec93c51e4e3f9c50386bb243d5fb636088fb27f558deb1b8952a2c7332466d919722c633baac8c95107865644bf5d6012fd3073c8fb57e7ac063c8c22b8f9caec348cc91895272ec15f963379232a23b0614b7d5115a22a4472bf1cf232fc3127c96f57df8d2246144fd9174a58f4b1c7b992c9233631babeed6031d495f6e96292c8afb33bac77390b0afaf1f4c90957d58d7e20eaae1c95d11fe570abe9d6b512b945764aa890d22b95f465e996ff17a95f3e74984d4a73b2554342939d26374c6c79357cd8d9a1d3abe5cf4d203d5f260f480b5201158beb178956af8f10f42899240af8b079c4ab51a99efa254c793844f23515f0e05a9728af833bbc88d53cb92b202d49e557bf8c5225a2bdec9592d4e5a52bddd0fb24815ee6360911aa05b02d481657b792a2175c21e9102af6b09fcb9f57b39e4e4c447649120af372dc4bcd8952af633a3426d57af92aa124c7aa57ad89263d464868f50af571fe416357a9807e51340a191f4af4f034406791beaf3749d4bcd52d58d724b52bd2d17129315d2e249974aaf473d34931920cac67255448684930a923b2c89595270cea58cca2357a1900a1ff482a579581865e527ccd0a3234e3e62bcfd40b1e4a5e7667382b519d158ee3b8963aaf3742e4a4396f6af33117481257979ce25182bcac0c1237d5e4e79992f0aa6b339c674940b2a6a4382b86c1012e195e4636090eaaf1f39bc7398549296d5e3635f96e8af171ae43699222af13254c2f0922aa1f30fc41f490f8af0f3bb4bae511792aa39bc73b91171eca4724b3c952722315e162f085e91e4d5e0e3489726af0343eca6f844f2eff279c287577d97a62f72bbdd0fb09b55de67438e9324755dde9d2843f22955dd63f889550926406c21f8ecb2bd65c2435d975d1dd61e8abb9d1012232511e7679446aee3201c99c4ead9f923ab479354e78fe2539abb7d58b09ba5db622391beae935d24793576b8c061814a73575baeb62562afac3a12be95da6bb48958a87f0f74a1f5769839207748e45767a58e4b22bb2cce7056633a2bb1c87b110225a2bb0d26323e55d7e7758866aebb1d4c4ee8756aeb707240ef91c8aeb3115c99e527792b207240ef900ca5074b3c9419163a14232f27ccd043210a50029f5c59723a558f66a48d4b2c7949f693e90849e9743ec2769116ab230f0c1e38966a97b4834ad2529589264dfcba691bea19b32b48669294aceb4334b3a56f7adee52f4ac85283995a52f4b7b92831e964fac7cc916324ee33f2a45d0cd291549868669260a91b32b4866948ca9575bdca5e94aaa9fb4334a7e52c9995a4b228b5d6f7297a4a0c8b5526ba97a5bdc9355297995a4a5a84accad21294996a5e9264a4e732b4a5e96f7250649ca963d4bd2dee4b1a938d4bd2dee49c293ad4bd24e949bea5e96f724dd53e6a5e96f729f13e8ea5e96f71f453eaea5e8faa9f5352f47d450b9adee42e2933d6f7297a499a943d6f7250d4a16b7b928517522efa821d0cd208542168669084aeaf32b465a5755adee2e9aba9d6f717495d466568cb6abeb57d44b3974f85e60b3aba6c7f1088e135aba5c7f1270d5d26366932513ba1d4a6f5cdeb0a155d1e400845127895d1640084570e995d0e21f9210ae8325741e183db24693fbe36b886aa23b44747f7901cae7f257491a89ad23955cf626b84c505895cee25c90fb09c15ce67e496fcae6f) (ReplayFast.packedGroup 6 0x43dabecd64724765f649ae91c3030a53b446c9874afb30b1c3f997d9327a636ab3ec9530d22116c9ee8fe706da152444d83812cf9565e4aa87f107320e5c1c883e92682254c45689512e965004ade95972e9656f4249940107320fa49a088ad0cea5eb49b091d324663b2c75a994307323f9c93187f1072e0e4436088ad0dea09141b2935327ba1cb48ca872b28b250c4a7688252a4210fc71b8e5925b65fbc043984aab2f25640c095972a265da414183c5079209fc22d95d312ce0bcc16782cb0dea4b6c25d810d29da498cca293430ea6481440287df28a24c9a902c2f312a6116c24994010fe21d4ca7f87611fce4814b1991170a3239f4b1559458db21ec4151594388b63ad47f39943100e0bf49ee874f0de23bac3489130b2873ad47f3867509261fc4162973d098a10fc8108fd91dd60a7c3a98f472746525aca0c2fd2a8564fe7a291a0b27b3a3c793593bb09a38c48f74ebd9d7a20c2b3ec82f1da259f2c9cd2d72fc24ceac9bd87d262164d69ae950725b564ce0f2984ca0cb0f9483259319dd61f847938f791d1a223c9d2592f921a1244c67988d24263aa4759845b0a1e141c2629258afaf1244beb592da23e507c9095517a7f6545c858592b9cde5e02c12c253304a4b6ac94cfe7264a11447f6548d99a6358cb7a836d18de0e0463b948cb24f33bc7ca592592b256948545923911e21b441c5921848a5bd2c8fc67109b562664a9869131316476af08c8ea4ab061c92a591b88a61d4ac8cc4930cea3b2ac8bc1d12cd9645644a901ca91b322c69d948ca7af4cec9eb575f902e0c64ad1975eb227096cb6e591191360e1c1c0883910623b34a8b590f9e7225a2c86c48f0fa61e8abafd75f1e4d642e84a9755314d64267a382a09ed310fc7b484dcaa870fa4aa159079e464c7c2a18830b053255c1f48185305164160c38fdeb20709c414f5901848a02dc05c90f32c993fbe48b8feeb1ff3ee47d358fdaa42474ac52d59525a66292c7dcf652e4d63e6ad2924eaefb12248755859b0b25df2bbcd7791e4d63de768882eb1eb10e479158f38fe210e4a9e57ad92aa17ec33a97acb1e319d4a4758ef9f5249e2c76cc8f31d73294baa58e985b25cdac73c08323fd6396a9398e4a96752cc4ac58e59eca4722b22c3e5246d5d5ec1d97572c8a4b14ab59268b1c74cecb0c58e198de5b62a4ed49d3075637e6708cf2ac872e140b98b86adb345b48c5983aa34f35648d358599782255cc2c96d92c8560f6c1e8b84b1bb355443a8d56a52f2e14bc28b869f5b0be41625565889e48eab9ac95b0c1e5cd2bd4d7a912a137966f18de52ac95d6637984b72eb14a2e9458fac9ee33dc47d6528da5164a327d8cf712519410e8218fb09f73410c7dc5751aea24a5abb0d75119995d56ba88cca9eb73d6cbaa52a5a54a5d527e0cbf51f815d4e5c89752a84f0fc44ab5591878e5642801c95523fe4944801942712b54e767e4939ca043183c8105897b12e25727b3cf672ec15a86a8a96a09c4f553c71355e5abca2572c45d88b12b15e46bc8895aafbf5f7c4ac578b90265e2abf6d7ed12b54b563b792d4ad8b5b144ab56d583025b52b5ad6b512b95c4e44d9712ad7b5af44ae56538afe594ac6dc38711361b0482255a39ce6568a9d9ce691cd64ecaa7fce6529fd5396a8a94e4b1b30c441c0945ab1af549c0eb58d5aa4e0752c69d51503194476191911cae975d2c4ad4f3b8fd63cea6fdcdf9100e37ec16255038de6540a817c329205d38867118e20a99f533c4a94f8788ba3e1a7c6d2631f193e2e9318f8aa2c7458ca5d516fa4c653b2c43d257310e53b2c4dd89b22dd6346337901cb19f0b749b2581b998e338467992cd303563367528fe6b197113c28458c985ba4eb2bb1d7631aad631e3f8953d08725a9ac62d8c31e4e4c447bb8eb72d39630e43985512d396306873920f20a962fe8739311091e5c0ab96c2472e593d467a88954ab131fd4ac458b59b1e62d2a7cd4f922dd62f633e867120a962ee43d8d56a42f3adc2a49216b1732f7493658b797825812c5acce119e656ac7a796f131455c867ec93112e423c9abc0ce712f013efe41591d2a4d749ac7df58b3aa2a476ac58d0bd10d562be73f8f22b15b0f2c8e558ab8aaa497abbfd0fb2efe43f2bdfcbd317aa443cbdf58a99da2218ac53d29919be565467998a5ab56628e6a48d3b21c64edac50d733313f3f64ade589da1723edac4dcbab29f1626622a90deb12f58acb2e5891b12225627ccd1691f263e62c4ad5611a7a35346a58d5b1ab2624e8b491a6b1230604b6b57218d9e1afc90f5159a2b23e52bb2d7652e424432c47d1f312f647d27dacfb52ea557eeafd9752aeaf328cbab588da6ca5ac28a2d2df2b9e3d1c7f3975d1c4e1b6413c829b2426201c3ee91450ea1622e25c97dea63731dcc28576b92aa3f24bb58ecb26355dc6b40977130913dce4a98b73281a3dcac44d4c72899421687d912f09b94196a0082a320ca0a72a00d74b138656f2c17c087305e47fab6cd0b91e6e5b64a875813a14656348218d3d302650028d3d0a31f26410c8d38fb1210a3f0ac43d263106d621648691d2b1070e241e382e503a23d02c40c6bb0eb21caac3fc2712db944a64aa88ff225221a47668ed3225561f67498e87233d61eea349702b0f32434c3bd34723f261d69318830b0e71b34bc3886ab0e3))) (q (ReplayFast.packedGroup 6 0x2ee49448fb1252650348c382fd15de3ea47de983f176a2f3c8c6984329ee323c652975106da0e0469d88071136334c4aa8d6321c633ec36087ef25ba0b1c2628bc117922f747238c77291a322c6c7983b102255e48399761306a337cc29929f25a63eecaca95ab24d24a9cab092c51a9a4b246ad98129f732f045e48bdd1c8e31dca468c8b1b1e60ec408900f2af241ccbb094d30a86337cb01929f25a65654ad592a72ac235346ad916921463ee47d3980f1f2635646a58d3d2b1a458c96492c524d23eecc29959b306964563f895bd30de0db444d838131b610fc21c94211cd2645425a895509261fc49b0867525be46e4af584e509d23bac808591592b2544c408962b225a4daa90ac549105d508648686c1325e5082c37c9552e960fa448686c10dea094c12a935325fe4bac40895a312aa124c3f898c730de42a4a5a90fb0976549cb815421af16641ac09d16322d2604aa00ceb52461463eaa69188b1434b6c9ae90e4b25f1bc43799906a6834d044a888ad12a6205c196832f06d20c644e58957325e2554c50895312a222b440b832d065e0da418c8957325e50dc9cf58a18fe262842498513087e51b426a84bb0972463ac97c955121a1b04ad183e9325e50dc7d682f90976569416787f12e9656f4a00946d12b2640cca290570cea46e4c79953d1e8e4c9c87d92df26d63c8c3819420b25f61141f48955121a1b04ad1845b325e5004c6389592b4a63e47c49011206e5dd636c8f470539631e3f894d312aa12e433a946d318e54f4993936b0e065dd2c97d5f926ba461c82b869127860b1c9b2992f0916525ca2f539f90024e7abebc90d2fad51fe36b88012995565e5e0926aab3719dc491959aa683255c4a986c112a20fa49a0959728fe565c4ab934112a622b44a895f9287248544a895f92682254c36088ad0dea094c12a93532f164bfc4089915326e0b74b58895520ae4d84ae7845b0d22580c99d8ea521be201c7a682cb27324d748e191c5241a248c33797a12a996456129825525fe20441f49353078250e437a978b12a257e49a089530d82645489392eb12aa415cad19929272a20048a2512792a6116c4a895f912aa50e437a978b12a6415c9b09127311a122c9ca512792a6415c37a978b048a4d049ca848b12a6415cbc59603270e484c3f7912712a61a441f486d90f6265149b3829b100a1ccc7a392df0a1e4cecb239930a24f1d4c3ac8fe7224e48aa90ad187100e0bf422d8691202242b436c92152d6664b44aa9439230e201c4a982fd08b6404436995f907d24d0482b960331ca525c24598cf270e0b1c3f780ad26ba4bfc0c2881120e60db41e098352e2563969b0895320ae201c22d90110da61b349ee945f272a48ac2459126a8ff1fc4a3f98e528fe254c4568ed90fe20fa49a089552f5a4d84a0084932b7a19d48e992331d96650c17c84b9059e651481097b504fe3be440883c12a8a233cb98594387d2650a76cd74b12a963964ac98910302544ca1d836d0782204444d97132f1a21cc87d98e526224fec247827f0f460b1c1678ea90976201c84158e58fe210fcc6d547f8fe20fa49a089530d8222b437a89bf26a60f04bc5947f0fe24d0436098e5091e1e8c4aa8eb526c24192c72c25304aa4bfc40886f52f160fa49a983c1048a4d044a986c1322a6394975827912aa5eb4ad1992326c2124cade867529e63f9cbbb994523a648ccb818895104a41247838ed91dfe55147888968b1cb5d2c4aa547f92b2624422d947f27f6123c28882830f462554ae98ea925b63cb4897936d31ca143aa3fc25304aa4bfc40883e926a60f0437a93410d8251fc975827912aa568cade8fe728be6514bae547fae962552832c6751f3d586e22c961aad67461c40383e927864d74262818526720f0413c829cb26f2544afc8691325e25528a2c48b228964564088953100e517c9ee88730aa6116c348907310d2467c88089110bba645441d59398db21b5cb115395ac06254c99d8f232c8e4e54b3ecfe72e91565e4ab959712aa25444ab95f912a659f424898cf2d62116c348992f32725ac4afc9361073222b437a825304aa4d4c97f943104f264dc40384b91d4964de24894c5098a4d7475294ed1002201493195232dba44ac33b86d9222a1d4ac9cd187058e201c2628ea4acfb25444ab95f907320e5c1c8934112a61b04456967d12a6116c9a9943104a6095497f86f512a257e49b0839907d24d044a986c1115a64e49a9943104a6095497f86f512a257e49b0839907d2254c4568807326e09e4b5994c5098a1a444009065053e1b647a3947f29fe4e8c99d5937900e4d4c1cb8391268264dcb588089311a0b948ce8f450f5e6094aa1993321ed64de403825304aa4bfc9a986f52bf20fa49a089530d8222b4348880106aa5e2c40890572d5a0a6cb0194ed1e8e5534287884d326d64e63a890111fce1b642a486912c8e5d2ca23993904f2450414e863b267159f69809187100e116c808967d0de25f64378869108b61b04056836d27860b1c44d83812342122ca4b933b0a863af47ff57d98db2254cafc918705fa1a4422d880707d20db41c297d9278613149ae93390a0a061408690f723de1f1c7189770afb30e041c2889b25fe1b644a995f9230e1a4422d880726c25f6434883e90afa4cecb018f2b09164b7c99c8f2124264c1c0c2810d3276) (q (ReplayFast.packedGroup 6 0x2bbcb0b8493323248cc8e991151056470c8d291bf01a25ac28e1c4b90fe25cec8e184e10d9a1bd427a84ef26b61d3a8aad9a52cb6462c6418cfb1ac62d7ca7d92a5250a50345b98b7b307e2eec9448e471ee231dc949915519165d44c1d976119be4a7c96995ab1e9e59d4ac694152cae20accd856578dea20443609657107625542a492d10fe21cb2a0ac951070260bc1b68337063a623ccce815b02be32f4bcf9414b363255424991d2a5a33f9c4aa9115092248cab2bc6c1105221cc4aa923f23a64454b2b872d19d21e4c96850db92a20e04cd288112cb61dc448b86d7335a436c1b998c7115a66c47f7882726221d7c9d28e850ea566de3ed9468b36b39c421f973ab36725444a98b5f29f64a94a068b7316f660fc5dd8bab176a2f3c8c698431f822f94c5b895730a65c8c7d48ddd1bbe00ecb388aeea9f32f04a7c5763aec63552cd8c771122e1b5c4a888ad070266b4c638955092248cc88a975cb35f200424e87cab11f623c4a859ad902e0c648ed50db848a5b1c86d91dab35723fc4aa57f999a65fe2cd4c30505ee5802b38cf2125b659c2cd3c7f121ad6696188839b06e5668e6379812b34349fc93e98feb29f126c8e3541b8da64c72a87cb85170e543c4a891b112a6506cca7599f92ae04148d1599da6ba0b74163599baa2a59cc4ab5999853e201c3a6599782be014c860599592b256949fb9672ad9f25447fc92f72d9d664e36b88010e99505e1c49416b323255447e9230b31f1d744538752b29745f4ca5598d917e231c83d598b85fa0b2acc4c4c5015e40eacc3c24d12aa661c26294dab30f50dc9bf5985a66264eacc1c7f108861352cbfc95d11f665facc0c6f71e793d8e4ab810f1ec54d2e348934ab2ff4b648e6597d8ff25cda8f8c82123e146b618083e3235965ee35f96e0b2f340fc8e65977a12a4a62cbac8972b1162561979894b2e704147925971a5e20562cb7d35d058d65b6245915cb2d75044b248f26b2d3151c4399120b2cf498c979596583e646daabac6c12ae93f6e47f8fdab2c71df43bf9538ac2b2434b0a5961a176657e40382ceb2bb12e433d906f2f7547864aa854523c23b3c91f595b89264572719c10b299e38cc8fd57bb8cf65eeab0ac8992c295c461f69710aaeb55d42219240b2b325742ff88ff239d655e2848ea53065655628689eb0a0d654e3f884432089486e33d921aabef19ecafb59519132150440d900ea43753cc90d594f82d23c92ca6cf6503ce5902abac4430fe223ec44c95392aea1c8c77b90faac8319ec25c903aac235844b20563b8bfe58eaca5d22112d165260c29188afc73f34bf15947a83239f6a48983ea22f358c8b453b5849a4ed2b19c54710e620d27cbcf9704614ebe9d78722a40b0f844b35343a6224da2c19c86d10de60cabf7c90d320d64f633996a7243555fe5da957f1c8d3dae1c38f6aa8333ef4c1f94192ea54f962a893e4b12b0e8c1b54f9599a6458c969958d1f2a6252c5dd8bb1aa95cae181972ab0eb0be4168593b8bfe19cc8ea57718ebe4f8a718c95531e65eb47e651ef903e534a8e7d1cf143247328ead21b13d647527ffcbdd1f813af63af975cb1db53dcc7657d9991e6232c99c43f0a261362c46ccd3311963ce25f98f29dff4c4441957b585ae0bcc16557ebafd6259aca1d921292a0cb4197935c9db310fc26c58a59a76334c66f929f3149639650796b6ad673294ba859318db21d32941c2f3059549ce9399282b11b31bc8c58c77194a5d44bfc5837b06e25429a3d3472a4258c29cac31d2b49449ea349082a3871b04397593786324e32acdc1bd01725792bf9c2492fe53e9e9f693ff2cf9604e641918b2fb54b2616b82f705955d9667482b92ec94b16b0b91beaaf339b4870548d8fe210e482254018fba5be2bc0d7811e4d508e17e80a305954516a799694addf525412280a9015a5bbac17c25306360db2b42c7f12d093ee6122964c9ecf0914b164fc3924619dc8ea5043a0863f0aac8c9531e6217a40bc5309a03610fcba4543f87d2254488e83810632094cc4192db26a60f049ae90e5287e3d1498482d7018e5642984c2cb05e64c244b396012b22073c7b380c5035647a2a10d5150bfe48dac8cd91912a9646e7f3991ab22b43fc47f973eb18f1bd41b65341a682631c9a0991512ad630ec869310b18f0e8c40b8319065e0cb44568955121a631c4aa8369065e0cb49ae93c32e95631e4ab98c7324961be09e81411fa564564a8839b074622b44aa991530de2544afc86d710025f84808845108ae4c7ca698f231e5a630ca1086f504a64d4c96d93c526ba541cbeb542186da226c1c09420b0df1b5c4aa95bd0f5e4044360890d0fe26434c37845106da4c447ec889b07024852c8ac955121a0e8c4a888ad322a334c5af94fb254a4a145d58bb9251225544a8992118de358c1cd90e30746462c6a48c8307420e54a068cfb0d8222b4afc934f17ca3ec49498fb912aa2544afc936107d20e8c456825304aa4d4c97f83c110221fc437a978b04aa094c4aa890d0d8260bc737875f27c64514bae872b0db210d4a1196acb05f60bc8c4918f24c64c4424894012b6d60be12992db26ba541cc174fb986da461c44d83850702201c17e82f32aee34ec5778fa91f7a60fc5da8bcf231a610ca7b8c8f194a5d447dc918b19062544c908c6f16be53ec95292851756) (ReplayFast.packedGroup 6 0x5a6c86d99ab13fe2494491895312a24ebca1c93c711b2233c46d90b1070a0b940e8836d07663d029e3d69b230e254c86d969b275e50e49e38951213a5bd46a48d8d16be50345b982fd15de3ea4c298c83231631bca7d92a5250a2decc1f8bbb25122edc5e7918d251a4a4c87186c11a7633ec6b189ff316e3f04bec8e47276a2f9432e9656a16325448c382fd100e429ca6999430d8242c4710918705fa201c4a894d30d82648cca184c5015e02b405490f306da535444d8831107221bcb05868f12ae452480e83e90e5a2554c9793a3260e13f4c02560ba0763ae4a0a8ea524b6582a710d3c3058e1fcc8d093fb1e7a226c1b7836d26b60ed4bba883320f6498c7608eb7311e517ca4b81431e564c0c879577590e64c44c198fe708a26554bba874e9e7b1b044188839208a4c4421a93d912a942c64a899b7230e0bf417d88070d82648cc87919d058e131405680a921e60db41b5889b268220e413a886f2162484c8a4868f20325056988983308a21422c87c7d9309a1f84c875765aeca339acdbc39522ab0dec1b753c7902e27fccd590db2d3650e43608953278e0e6c1b7889b1072211c420884b23b61dd43bb9187100e404422b990712a94f1e86d8817335636344ff969b275e50e46b18925124635249e388cd230e45545f2865d2cad4f1e36088173246438c6c6918b190634ec4a8895319f62d7ca7d92a5250a50345b98b7b307e2eec9448bc129c2461c17e8aef1f52614cb028fc125164a4c9da97d9070e52544aa95a32f2a124c93193c709721fc4b9d84e10d9a1d64cdb8f74a7b3150c9ec5657aeb24dc6bd794d0a2ab0bf45778c8323162d7ca7d92a512a2254ca068b7316f660fc5dd8fa930a62edc5e7918d250a4a24c21928b2526352487186c11a7633ec5e096051c8e5f641c3949526b661a44aa95a30fe25e54249973b24c64f1e390900ea76b391c5f294852d0a25529d7d69b21b666ac4a8895313fe249449193af07464f24b5193b5278e56ca9d7c7712d36436ccd5895313fe249449195b311b2233c85386d7275e1dc4a6986c13246254444d883110725e3476686d70ee220048aa94d52c7e404475b845108ae580c9b88f22a75f0db49ad832d065e58fc7f7996f230e3b1c92e88071fb2114480853c787460dac40b86c106de226c41c88311d9a1dc4c4a90f3065a0edc9ae93c332de461cc9187f324ba468440391771fb23d1434791ff1e8e4f1c9d75371a4b63c9a8aacecd0ee21b04196832f32de1fcc16e925d31b65fb48758fd922ee60cc747868f245a18444aa51c3a92e4b52b4dc4b916be254c5b98951281a66ac86d8adb1f66614cb4d91c31b1a53ec9528b7b307e2eec5db8bcf231a1fc43608d3b19f6358c4ff892512464a14944915526e2320c8c596570dea091412a825318de56ec946948125262044ad994d3262250cccd6992312ae2f0441994272c0a498c7e0941510ae217485b8f3d2eb950566a497d91c8e2f9432993f703ce50548c48e2106d258bc8b08f6f1e8e1174c045415a5b63cac4aa97af2829595e8aa969b13fe50cc491892513fe66ac86d969b238645549b886c11ac6232cb2b87f10d8210fc26c85290a56648c82e5657acae52048c58c831b1a2d7ca7d92a512a2254ca068b7316f660fc5dd8adb1f66614c5db8bcf231a1b0469d8cfb250a4a24456839b1a9256ccc159311178220e4419960524c63f0494592933362111c3818721237e5f647238be5036e6464a2f82c4b3631fc4a9e8954acaf0dbc44d883110723b347938ef92b7a2552a0ad8f31e453cf638a84d8b35b20c441c8ecd22954dc63f886c112a2254c1d1824d2d460dac1b78817113620e4c5f9371087e1c8a8aac9ff22aa10e4bd794d0a2ab1fc4a9e8954afb3320caf097d8a87f0c9c84e51c38fe212e4993582db3165cdc12991baad371fc436099ab11b65a6c25c982cad37236c46788d921b666ac4a9892512465a6c25c87f112a2470c44d98db2f1a10fca1f51c3a9a6470c3f886c1115a4d6c1b986f5048a09548798f2b2b7645528e1c7f130d264cca1f582b8fe21b0444d98db305620e2b4dc6c1214e0e6c19286f5048a0dcc44d883110723b34bbb5155b17e52e4a1f88330eb23adcb528f22ab771d7cadd543f8d8262fca5c8f271f7f3b0441950dbb356254c86d8fbf1b1960b6247982d09b53efe46d895107020c648f798c72d8e27fc7df895107020c641b983a1072a0db4a1f89569f7f3efcbd794f2a1b725444a9965b07026694cd589ff124a248c40890db2c2e1fc48aa935b06da12e4b4d9327326662fc8e186c10e0a1c1c41d99a7292e3adc29e94d8a3875ebc8e187f112a20e04b7387190e4210e48fa975d29a2058c36999ad1e7a3c8c85b848909b5470ea9e8954ad37436c8aa895107020db44ff84b933562494491969b12a2254c1c0935b12aa1bcc50687f112a2585c40886c10702124ca9e91b92e9a1c0c87391f51076058c2a18f3d29a242dccd6569ba1b627fccd584b91f7d455625c90db048a27fccd586f51f7f1fc4360895532325c242498fbf0e59436e4a98951070260bccd589ff124a248c86d915517ca5a6c12a972312ad5a6e4a881cb070260bc1b683372d365c8c4ab515592a20e044a996ef18de60bccd994f719a645544a9965b12a20e044a9940d16be53ec5b98b7b307e2554c5b98531f52))))) (q (q (q (ReplayFast.packedGroup 6 0x49663fc9258b39b6734ca35419a83257ead23c95903025da28e8d1d112b9691612298e8b48737b46f4950eb48337c46f7950eb47f25642ff867523a950a675294290c82195c9195a3d9eca4582d18c087346247fac8fc515323d5dbe26d95272edd68ee7a49206b47323f44aa5a37a6564064cc85a3587da0f7cb005a339ff25b72d18c277053d5ffe8be97feb45f58ac9cd848709d25c0aca7c481329d3efe4398fbf10d168b629e9606b457204447e936ab4530c6c98c57a3906e5e8c4345a1d912e23dcd0e51cfa39e2572d13c9552d4e674c8e95a25aa2a509c46a9236b4472244a34583192aa152cb1586852c3959fe47b967eaf375e6cc185a21a62220d2cbcd97912b9687e37a99d4b43b1a2c8ee5a1b915a1d3a751c5111d461432c9ec959266264f2acdc0b72b354f5e2a7853d27ad5e966ac8d8d2f4968661299a1784aa4fdad0ad1af2711684e306860b2e0568463af9210ae87255447e8faf30563f9cba15a0f9cea681ac57cebb315d683616d82d32c0147ae70b8e1123d5682e38a8fe70e224cd2d04c6cb2021681e87d8f27093a1432d02c4eb2e05680e2ff88fd23b16806af6945ab3ff01d496d93c2b3fb014c7f959fbaafa02dc05c95a5235e4beacfcc9510a7e52b2830c9531e4259c402a812920c167de4ad82dd00ea4892cfad46d1e4d67ce4eb8728b3e33c9c87797f0b3df254c1d181e732e743048bf805332e567b63629202b3d745fc6ff8f6eb3d319d426c84db087e123498859e79e9a3dbac1bc951070e60daca3d9472bf567962a588fd1de556be9018f452b5e2552cf1c5ff11fa476acf0c9550bfe25542a586731f5d56e6adc8f20aa3b3d14a8e59df8a9623f441b4ef59dd63bd43a759dd9ab63534ab095ab33b74284679596db2da2552cecc95b0426480acebc3e90535675644d836cb3a743fc47e973eb3a3490426f84d91e8a1fe491259cf92b212e4b4a59cdb07e46c4afd583196e2254c4a88b5d236260c2ce5d07f1e45672636c86d7053947c62bc91f0b38f22acb1f4fd78c0e3f5ace2d18d1c8d670e678958ca1a33d148b991d2aa5b17fca965531aa622552cddd9bb12a9380e70190d0b383152caf159bfac0e20e444d99b0b37b056c082917eb127254cc498ff8a7234e4479359bb8bfe19cc8af59b98db21b4414d4de5810a3792968d2631fe166c6931854b23e5624e0829350b32f254c1d19996a94b0e6ca52563d9a9234fc6a5963d1aba624ac15d36f27aa3c9a801c95307460164cb257eb85d2505a9dfc81721e620c479493bea29f0cb48a75945aa4e072c26b5947a502254c5b98b7b328d643e7a691609c4337bc6f4807f1ff20a7ab4cc4bb058946367d9928116f660fcc5b4ecd86520c9c9ae57e9afd22542c9ac89b201d4f1e115950cb343356c8b499a0a1b70e04c174f7b92a215d47bd59ab888622642d2521592aa4f5490a590d8fe26432b4dc8112d364ebccd589ff124a248c4aa86f5048a124c3bb87750d825ebc9198f23222a5a92b4dd3af2d36436ccd589ff124a248c9e399352e962552c9accfb05ba5ac4c9a8aef1f52614c8ed86c11a76255c766824d1906462c1228c6f16be53ec952928512a2254ca068b7316f660fc5dd9289176e2f3c8c6928d2526094c12a972317ca610ca7b8c8f194a5d4493190a1284e226c412988f1aae4bdc5e096051c8e31dcb4c8d49073656cc1b98329069e4b6c043829cad3309348c58ca51906322cc1d9761253656546c6824518de1bd43608d632ff24a9c96b87c30f8a53f46ad8d4d2ac256ac6798ce112aa2eac66485431f76604cbf1926908ae2f5488a87549d9b3b3441c593592aa124c8e94ecd9d9a0934641918b048a31bc5af94fb254a4a144a88953281a2dcc5bd983f17764a245778fa930a62edc5e7918d251a4a4c12982552e462f94c2194f7191e3294ba88d63178258147238c7732696026347903ab26b363487195b32ff13b364238d48a78f4ebcb4d90db0d8266ac4ff89251246254c46793c711360d9c418883924c63b34c9a89569d9b1b0437a82451d9a1fc4a8b53c78dea093412293c704aa1b044a889532cae648cc0487f305ba0b5c4c782bd24ba4684bf68f451e823f9cb4c872b1c4225444568395074261a4c878f271d0a1d4cca283db2fd538861b983b721e643944ab580992a6595c12982553012388419783b721e64d744ab950721ca021c7a290031d6a484a710c3732682255c1f4935312aa0f0424882811c42484ac04c24d29a61b04c9190e31906462c1228c6f16be53ec952928512a2254ca068b7316f660fc5dd92892d622bbc7d49853176e2f3c8c6928d25261bd412993c704aa34ec6a48f411fce4ed41b988ad268264a4a2f975d10020b2c36c80af17ca610ca7b8c8f194a5d44c048cbd04ea5b744ab5809849a462c1228c6f1906095437a8cfb1ac664a4a2f88010596334c05780a917ca43ccc21837329ee0e541d08c8f2eca329494c97552b2a337c9538cf32b5655846a68d5b22d2428cc7f980f1f2635646a58d3d2b1a33bc66d8cc73076322c63b98b71c8d64d61299353231264d2c02cea31d52484ab05c7f305ba545a710ceb52465595e1cd832506e54ed63608f411fce0cbc879935d1e560b2c40397711fda3c9ca5c84571f9e3adc7914f419cde21cc7df94b8a78f1b044a8838505ca645cb428954a75f) (q (ReplayFast.packedGroup 6 0x25442219454b4ff55ac4ab8f312db63c928d6c1eb073e46b2d3ed1bd06d569ee4a9917f13024092d3ccf61078169de0c08956b4eb54542ff8fdcb4e70cbc122836c9ca7255447f8493246538d671a8e531cb2259ad38c22705520a72d37c83911360dbad36c89b115a0dcad32da6512b94c76368931cb4d7226c86e5a69891a699ac4fcfcd313d65fe4ae877532fd699e4aa8f9f222a242444a94f0b4cb4b6447e91ccb4c70954ac95a61a5b60b1ad2fc6f5214d5dd644d96569faf2264ce053bf9e6e4bc2895ca030e5569761c099a4b05b0e541d089669c0b0bdc16982cab3ff1d7c7f6584d849a3eb2bebcf21235e5cba9f9c75f27e5475e12690b2a093200482454fd8cba19548e64f9d889a3e72caece652dea0db44a8889b266210dccae53f9a92e4fe2ceeccc719c24a7caca92a733ba53f28e8c91723a227f48eb5757b0765d5c3b28c96b27f56346f2d0a119dd5f164a98f4d2f8a3dba997c57b265d42c6b1097629d37254499891de9ebf240c4379606a3bb1fc448388950cfa47729d7c39b064a0dca8bbc4b926fd3cf62ff8675261d51ce1f796acb4ab661c4a8519d86520daa9fdc95308b622ac7fd5073915241ca89ac777226947fe12296a29bf711746fd874ca9eb121cb815073900a41caa50c95307365282d2dd39b1e4567cecf9872cb4af1b6436b96dc9ea70bec7ae520587b64812ca8c95101f2056cc4755c392ba5344ae156f7830a061c8de579b9f665e6aa55d4ab2dee25428d0c4b9091e1fc428894dd888619ec2705a5986321b0440b88fb32460cbc1db832d26ba6964a6e91a10dea4b6c795941b1e4665444a88f53207e695c492892334b61b0447d99231e8a01d4bc889551eaa1fa42a1866f29e9695e47d9a5711e239ec8ff891512223d144aa8f552f2219bc8a451a1b4b20cbc196935d11f60edc9e1996f23423d149fd90e512ad4feed2c832f065a4d749e183190d8223eccb792dd27f60b1440391a105c2537440b8f21233a50e48f79a5512a251cc22e956710664f644aa519da8724672ab3c843107a4042d2ac6c134a94676d2c832f065a4d749e183190d8223eccb792dd27f60b84d2a8817063223ec360832534b20cbc196935d278665bc96e93fb1e8247bc79082c5100e46848ce82e105ca559ca6e9923076e25447a9803b207e51cc478845d124a248c79e8923124a1f449cf8fd922ee3de49d7868f0c82142279ecf3d1f123d7c74d86410cb642c4a254f5fb06a14144198e991ebe3c8a79ec8fb11e2248c49291ef0d824ebc79e95270c8218d444d91bf282a5b32d2ac89934aa4112ab3c32f065a4d74b94832f25b66964196935d11f60edcb5895671bca64faa6ed4dd1e5243cc197832d26ba0edc8728956a9bb3ca48799a59065e0cb49ae83190d8223ec40b8f4500ea2554bc891a12b46496416393ad05961bd417e94dd08ae5f5c7f38fecb4b30cbc196935d06321b0447d8325076e0ed440b877111c650e4d2c8f2921e661347a299ff1c0a2554a37961529ba60b417e9a5d308969663b8943911c60cbc196935d06321b0440b88fb076e0ed4a68995112a23d4cd2c8f2125b600ec7c082c528e6201c89587750eee0c6436088fb11364efc4aa512ba6b63d7c1b7912b20e620c4b038fd72a4e22544a98faf028e052ca609774a9bb0edc18c8f2921e62554b0a89511ea638147a294390de61b0447d83b5102e115c26194dd28720cbc19683250632201c9279a5d059553767f6875b1fce4ed475291230d1e1a4c9af87ef20a94ed67598ea932a96976c0e8367018e0324118950b237e3e6c7c6584da1ca255a895d1f706de44ac82b8954a257050c4a95a598ee250e418c83b7065e0cb49ae94d132a225447a988e30d8223ec1da881734b21bd4a8e8f81058e4f0c40382fb25ba0b94d2d8f45018e3d5489189550cee415c2a18953326a581c89599b72fd24d6c75a984d20e65dd2d2cc771076e0cbc196935d063253441da881734b20d9cd2e881706320c941db832f065a4d74a1c9a591bba5344469877511c623ec1da82bd2ee2255c9da808721ca39d44aa8f4520ae150ccc8895329ba4d52d2ec2cb298a255c96e93d132a21b0447d808721ca0a7c4aa8f45018e03242a191232a1654dcb035a5ba1ca255ad2cd4d111c61b0447d82c727860b1496e977112ae43944aa8f450a86664489196071d6a4c42d2bc08712ad695644c8441295d694e4aa890d0a9244647699328b4a3201c12f9010b49f549c33a903c9eb73d6c5c292a529f62d7c5ae89a7170d46364ad82af0fc951664ad87f305d966b644d838caebf0c94baf5099a13266b2b05c2e12c155cd63099734b2e765cc4a9595db2ba2542935cfa324d54f7e9ef94589f473e8c8c659c59f466712cdace6f336947868f089509c6738cc4a9521ba4362562c8dce6f323545168a28958aa3b1bd41625173a2e65472c9ac381326947c630391f0b37b66f44a9541b9026506ac9dd93b12b16596cb28952a69712e49a55641ac822562b0dc57f2c3563c6c7889589ed708fc7b5591785d2645ac82d90512b95916b22895c9f873f0c4ac5685ad0a256abebd7d712b5693645683a6b4970cac0c294eca39b25748ec8a132399425e84b895c9faf15f47eb5a498316029c9e857eb83a25faa9e4c24f279165d63459974a3ab47544ac51ef8eea47babf0c7732fc1) (ReplayFast.packedGroup 6 0x1c2cbae55a9ab52254a9efc6bb27bd6ae60579177016e1bd40de84c5036e6ae48e596f321fe25544ad867535061fc49b6946d25b6255433a84932e9a25443f880f32e2a4a5444d93613232452ad5cc1bd22ee6ae4abe84c5037602bc16098ad049a4d144aa85ff269a254c9798956a68b540c79694d1048a1bd470e80f112aa17fc9a6895335620ce419e8365268a3864cf58f24b563255407880f32a063cb4a6884430cf6510ccd29ab112aa17fca818f2d088619ec83985110a26145428b922f090e132c7f48f2320721b4c83690cb22fa227cd4e9070a45f25542ff8e1d24c6555491788bd118a49aad58d70309b23d142468487299a3fa47918f310da64234388975cb57345dc4a89ab901e66ac2d5cc9510702510c0de9177049a62b405782c1098a06dc70091f33562254437a8f2d2e5e3d347149ab90d22594c22d813f29a2437cbc4919f299a18fc2f48f452e061444b3e5ab9ae5e254c09e8372b15b45dc12680af037a13144aa93610cea62b405789550cea13140db9ab93506124c4a8974d07024b12d5cc955015e45dc16082c30dea06f40dd84c5036e6ae4d59957d356e594ca81895312a25bec4ab5ab78cea5c0c289851126c2256c98593451e5a6adc1568e191c22385cd5a8f2320c64e6c150910909d21b64a658952b56f41cc33a9ab72696254c843926301e238749178ff11e4a67acb3c88ad1cee5d22843d2f312ad6ace05784c512aa19d4d5c970322ee0b049b0895b26164d1483986f5037a06dcd599053244a3cb41569ab5356e110c9a5950312a63c8c9cd8957210e13a497992d11fd962b68e598ad21fe256c3f8849328da5ce48dc5ab9a2ee0b049b0895b26164d140de81b71e8a121ca319ab3244a0ab47969ab51e46540cd5bc951070203ccaa5972eb56b207c36993b2b56745dc05b92dab56302dc96d526bb0e659e2acec48d2e05510e45683729dcb123479358b192a24cc4a56c8990a9652b2c56d8ad12b95e664a98109236e67ac7c3507988ba116ca674fe187963f82cfdc48709ad4e0e3bd9382b2e74c54cb95701a2fa5c02778c3cb07d20f02d02d6e70b2a46facfec95302be67f2bdbc21b23015fce10a97f2ae7b0be4a885177a2ee256c0de943b12a25bccb9e97b726ee254c9a585ff12a95edebdb8954a11b1b4c8469050af6f50ec4a895ad2a065cf405784430cf645dc4ad81bd2de6397445699d5098a17fc9a58953274267e4bdb99d5287667e48bb895b037a5bcc4a885ff20e6110c33d87ed340a41bc2a290690c9e478c77885ed22fa4502d02da05015e1fdc3f6917712b606f4b79943b12a25cf42ff934b12a64e8483984430cf6397445699d506da06ec26296c1100e67ec83c92630672387419e91e333a2132c87d95550d9a23d480890d32f3167ee05787f70fda41cc221867b12b606f40dd84c52b4a67ec7979331090e5c0ca2990fb052e0a6485f8f4d22c16816057943b12a25cf48bb895b037a5bcc2ff934b12a6540c221867b1cba22b4cea84c50cda477c4ab926325e65694cfd96c11e5e1b644038f232022121cd0257b7a0664114881848720be410476f8f22b3f325442bc99f8a3a33fa48e8573dab5a50ec4a880af088619ec8bb895b037a397445699d5098a197432991df20de498c4aa99f922065b04b9e93a10cba6754a1d895533f22544bdb9503037a45dc72e88ad12b65bcc4ff867b088641bc8ef9263124a248c26296c10fda201c83c80af2b4a67ec79786d91e46404424390872e06514c9cd90fb119a235cc58573d92a6116cd2890df0db23d3490699faa207540c221867b26da40ccc99848720a23c8a83cd31312ad5ede4aa865d287602bc4a8867b33aa4ddc4a997b720f206f48bb8e5d115a256cb79844320de477c9318653098a67e488188cd11ae5cf49068f4d31323b94a21959d1e4643ec2419702ae7b02dc05c956ca2071974cea943b015e254433d844322064ddc4a985d9037a45dc72e88ad0172256cb7989ff23be248c05b956d24c6110c33d96f3241a3d34c4c82f92a225cf48da84870c2a42dc4ab8fe92ae2476a936c44323bd538e80d859729c55066a558bab1f763ecca0c98b712aa49b493597d12ad63cdca875177815e50ec4a8917712a96abe17c82ceb55b124ca825aab915a0daad54c6d7123222a4435571996e6254c56d94bf2e316a9e4aa867332d95de6b239778b53b3b04d4e5aa59d923b3c3115aa39e46525cb0d5aa1970e2e145e98bd52fa218c48c95793887e111c793979330ed40665018726b53f6a7c80c932b24656a7ed4f8f2708a26a6c3a85a9f92aa39bc2a494b9353b3b148a05a9b9d4a142474a8f26b533152c74d5a9792ae0424b625757991660ecbab8c98b52b2f045e45a7fafa269facc2d98512b16a4e1888372b343353495499a0b52327dc8f14f018e9a3c043aa5a8f87de53aad46c8070595447e88f941f22353f861f28fe0a1230f948485a8b86ae3522d41c0af01764dfad43c0b51f01666e34284933306666ca81843b350e254ca2a95f912ad666e249877529a258ac7a85a87b50e152ccc18959015e666cb0e5a87b50e226440888fd0a961b0441d9a83262211043f89044b50f6a1c4ac85ff2b616a268d79318b50f57c4cc1d37f0d0a124c4f49982b50b57b41b65a838a9619cc47e85ff26dd5c5e4ae88112e2d584644e9610b503))) (q (ReplayFast.packedGroup 6 0x2eec0579719176e5c2cb07928525121314d5f8c6f251a6b2405a8aef1f524a049529947177602bcb8c8bb72e166afcb0798b71f823da2d64c95b11f61b043f88cfb21d64e3cd648bc12c096b267e089550eee1dd48bb86c111f602bc6b1881731e6568cd6490e135856b261b5836f138e226c3609906b58f19ecaba4f6998de13148bb9039102e358c7d49947015e57b4b8c80b9016e43cc6c69281254a2eec5db970b1e8a4a14944928d214233ecd61836f11363da4b9e938f12aa19d4d634f6998de53dc7d49281254a651c5dd9719176e5c2c9429289251a334cc858cbf11f61b043f8978d34de4e5c7b48955358a4c42d63d36d34556b1687d9788b58731bca7b80b9016e43cc6c695ed015e40e46699177098a06dc1b3824d2afa642c70f8cbf252a2552d60c24d2e79642e69d8c832316323c949990ab57f3d148ff99bb12a16af61d1823f2d456aee40b88ad069621aab9cc8171e9a0d4443252d192a22d7ca0691deb0674eecc994f1d9e3a146cc195a3d8a1214347a39a3c9fe3255c7528505262244cca1395449c5b496ca575091a1222572b07d60f1c5a254c455845b2021554e9319553142e20d2b07c24d06d60e6486e889b2696583c7168953210e45dcb2a80af016a131434894df1e4e43ecbc48954a10f21cc2a9906aacab204435e96552dd1583e126960ea697544c4ab58cba62260ccc654e2da79a38b2884c95725e62554931953f0bfe124c30c5ab7a84e0fa48ec4e81820a056cd3d5ab592ae02048b08955284e0fa4d014e2d815e38b270bc67b12aa5a9c2a5848723a541c6085917f0246483283cc10925e6048c8bf4e2d837a255c7168e119fa22572bccd327295d4d0e408895533c223f49a14e2d9c5a22b480884512f3267548bb84c51c221444bc489549c2368ac4aa4dfdb4563e2e2889788af3322b4808845112ae06f40dd86f52afa1d5c08492f30eb24c34931953f2ca2255447e8e189c5b255c05a80b922ee06f40dd836b06e61bd4abe810925e64c3471694cb22fe5e64091805d1f363e2a81cc0b5207237f426288011c2241e4408891720e2535498e8fef1f065c9c32586370ca6385cd5a95251d0237f4d5b93cd20e2535436b880108a24042740da071d02409c75b982ab56b384447e89549c2f384483c89171bfa6adc9e6903920e2535498e97270ca6204434786371fde21bccea90730dae20043ab8eafa03a23dca7850719c2237f4d5b93cd100202bc4ab90390376131437a957d1e5a0424a9f9ab3122e1b5c40090711cea1444d03970308ae3abc81399aea0e320048389928b5671144cff50799bfa6adc9e6880112ae40e40de81bb098a4e841cd86f52afa0dcca76907911366acc931953f2942048c4a8926d0886193c8f18ea50bee40149e2845d13be589a708c95712ba37f40de8fd0b56f6adc4ae89571bfa06f47e84e3192aa256c718974ab56f02bc4a99039356e40e46fe84c5016a6acad5bc0b5098a254c3488811122e3ba4c958f2721f65e244aa4ee98d9e5b4c7748f74b5671a44c958ec12f06200422d8e750d96404480286f520954b167168e2f23e55e2633a959c9def3bdccf9526b8d7a67ca936d26d12a13a2e7458756a63b2044c344ec187323b02b29c24d216541c6a6a96610dea4012760c24d06d540e64ab903921fe59546fe81bd239540e681c8ec120e237f48bb80b7016a200481a849f0d22116cb2993a133aa412cb2391010afe15f4a3b56538dea4b6cb298f2d1e464b64813931ca0e337f40de81bb12a64e84a50839b2b120dcc44d80b725b653b4931953f0246432e4a8844323c53b066fe81bd1fb940e68bb8dfd207221cc7398e6f122e2044a5c8fef1d8269b4a5b506d8e1a3a6a81ccdfd037a3f444ae522f92ba0f9c91b4e1992aa17fc8a05345ae66254ac56ccbf219956260b185ef12a1560622e8f4d0b825602785cb5d02562d7ac5ed8bd20aa4c9c78595889bfb37f44aa566188ba22b42e28f6eb56320e44f888349bfb37f42ff895d065e0cb4ad2533d8a9616928efcbab2b2d37f66fe881722ee131405c80b7016a57b4879895d11fa245c8e691db0ca6248c49291df0a22144ca29836f115a4cf28efc0b7017243cc4ae9177016a57b405781bb098a477c3bc891720c623f433a881735620d8c44d978f2cc221c4b935661913620e441b88650a863d3479186bd2cc25dfad58c36f2e0622b4246933ca8a7226c9b551df8f721ed4285533d900250547f74e3f815e1314b8159e7ab42415ccf34dfd86d237f471f86f5102e06ec26280b72b4a09348798f2d1c4651fc4ae8f6f11fa245c22e94fd212e4cf4813590b994a642a8a5c513087e67429efc2f93029538e85b91b8a067110c819560da84e5832d5cce3f1bfa3c828c8d6db232255aa8bbd17706360c74ad25177815e45dc16080b71bfa1bd40de81bb098a06dcd5c86590cba194c321975929c641cc12282532afa093479693df0886452c93180f323be255444d9a6d1126514c2438f232e2a1b4cd58975d1efa682a8a5d14b1156254c9798956a29748347a695a925e6255a9efc95107025f5c079944306e647cc7a6813d2b51538ed5c86430cb202bc8bb86f5037a13140db91cb2de643fc4aa895b32326a0c3f884932e1225449b6946d23a63c9c93194e327bd514e4aa970328a6474c28b917cae2b3fa479186d32446) (q (ReplayFast.packedGroup 6 0x3fe479892db12b633ec8508cbf1ac60dac1b790f31b1a4d0c96855afab5e1b14ce08954b30f583c88486d920720be44a981bb279a0e8c12699872e22256c71e96dd059e69ec16d9314a21302d488457f9a1e64f32cfed5ed1d81442667d960f0d9a566c8848b731eb6254c4a8940d16be53ec5bd983f17762bbc7d49853176e5c2c0578adb316e3f04a5f8bc123be5784af680b7017243cc9429289251645dc81c84c51ac667f46418c8f251e35246c694bf15b62bbc40890e319a634ec8c58ca52ea25fe463c990b11f61fc43609ac9264e3a8cc998f269d474f9cad18bad24dd642e4ad8cbf2142642a884ccfb16e63d6c942895312a250345af94fb16f660fc5dd928915de3ea4c298bb72e1662dc7e0928b2c1e2824366959b20e640e466991770376131488486590ca6190c49197971ac64f34c908c6f2d3653dc4ad8cbf21423a8c39d9a1f1d4a68ac4aa4ea39d461174800990b1b1a233c4619a9e9d4728243668fed267214243ae8ea3216e59fcd4f5109ac1e442437a873d0e761cc4d0f8c9919062dcc7ad928512a62544a068b5f29f62decc1f8bbb25122bbc7d49853176e5c2c0578adb316e3f04945929319f652fcb0786cd22ee566c40890e32072334c69d81bd1ac6648484e8c6f1a9253dc64791df194a31dcbec975119163634c1d83e907825d8487f8cdf253e4b4caca95ab254e55846a68d5b22d2428cc7f980f1f2635646a58d3d2b1a52ec3f886c1272e5412bcbce6d2f2d44268848cfb16e63d6c942895312a250345af94fb16f660fc5dd928915de3ea4c298bb72e1602bc56d98b71f824a2cb078a090d9a45dcacd881121c640e40de81bb279a6484637918b27e653dc94890992afa0424979895524c654fc47e96791c3142668c58c8318de53dc6478ca52ea2358ca5f8aef12a250345af8cd31a7642741b599d51a92477c63b97d919163634c1d83e907825d8487f8cdf253e4b4caca95ab254e55846a68d5b22d2428cc7f980f1f2635646a58d3d2b1a52ec3f886c12682426414097eca21333ec5b98f5b250a254c4a8940d16be53ec5bd983f17764a245778fa930a62edcb8580af15b662dc7e0928b297e02dc05c960f14121b348bb959b1022438c36c903919a634ec0de84c5036e442416182f905f60bcc6418d6332420db484e99b733aa31bc1c28d4923165dc4a7b957717824a4464791df2fb23294c528c771b1a5d446738c8b11924a64c1d95952ec24a9c66f8f95302649bc5d68f8b26d54426acd8cfb16e63d6c942895312a250345af94fb16f660fc5dd928915de3ea4c298bb72e1602bc56d98b71f824a2ca5f80b70172583c50486cd22ee204487186d9207206f40dd81b72dba44244a983ef021e52841cd966333d63852884d1df314b25449e69921190631bc8c594f72522323c652975118ee322cc1d97611a76334c66f929f2b2a4b4cad59561255225446b18d49314a35346c68d5b11a623248b490a331fe603c7c98d591a9634f4ac694bb0fe2442436092db2b723efc1b699d51c8a5e4cc6d4e1582b63852751c95307de528497b99c8a5a331bca7b990aab372574acd83e912ad3fc624984e0a0e341c44a95abfab8a37e4800560f816a1314b079abf037606f47f8506592aa17fc8325801a58a6002714c67d124653c27f8c69129be205c81a8f471fe20d341a891609fe3116c752931111563fc44335abfac1e6afc4ae832f065a5692bcbce6f2f2d6afe05a8aef1f524a049529947177602bcb8c8bb72e162b6cd5f8b5f16e6254c4a8940d316e3f04a5f895723be57849429289251602e4b0780b721e63634af68d6322ee40e466984c533fa38a440b8d4917822544d6492d1115a23ec3f891ef2d364044c99932708ae4c44cbc88672c0e3adca6852d19ac647fc9684e2992b632fc8508cfb32154b169628e29261967f605c80b721e63634af68d4912a6358c8bb90e32072334c69d81bb07460934cfe8e8123fe0dbccdb979f18de0e1475181bb12a60e8ccfe903905f2624c71e96dd04ba3dba751ccbd19f64332a82c4c521fa43ec31b950532663a8c7935abfac1e254c81c81bd0376255cd5f82f90746661c4ad8e3d1ede67ac8bf930d04ba38bcd195abf816a02bc33d9abf15de3ea494092a5328e2eecb8c8bb72e1602e4b0780b721e657b4942928912a6358c40b903919a645dc0de84c5178258147e0928b2aea2554cf099bb0bfe23f42a584932282256c16c889912b6152c47e85ff33826794bc795730d8a43eca308f3108a2480c329850d1ff26adc7a392e4aaeb19ec6c684c518de55d4a7b895b197e428467d990a9c7b09344a983a305f2388c08295a51c7a5b7415482ad1ff267bc0298e0304c56afeb0795ed1e8a6afc4568f6923d63d14439887121f638fc33a8954a3d76aec83594271e9a66ec0dd91eb11f6254c1b18f45036e2544d648e3f0a2625542ff86192dfa4efccd84f699e8a66ec81c895b214232fc8bb960f1ac602d457780af2bda02e405b90f3357e254c1d18bc11f524a049529285328e2eec9449719176e5c2cb028fc1251652fc6c68adb16e6334c4a88b5f281a477caf08cfb32156b2633a8954a5a33ea494092a5328e2eecb8c8bb72e1658147e08c6f29ee4a14944928b23164a44a5f8d8d15b62dcc4a990e31a7633ecbec9ac725a16afe7a280b515de3ea494092a5328e) (ReplayFast.packedGroup 6 0x3ecc56d90f9030a061c4d6996332723eb2cb1c80732b957de1d19a7cb3af0c24044822933ad43e6181995ca6cb4cec27a94f49f5b116c4559010a7af3ecc93c55db9bbe379caed559386d66a1612982552bb550d6abb957eafe33f9cbf89434a95f254471294af1bba6a144a98fb5316e614c7d48fb315de2b6c96d9592aac753dc9498c8f212a558aaa0c6bd10e26ac2d42d4af1bc237747129a85295e37847129541295e38949eb8fad12aa377496d82c5100e0b1c3488de120ae6114c3593c3292e116c4ad8ea109164d927d6d4af1bba389496d82c5100e3784c228fad15de532c7d486cd2bf65dc44aa956b2afd6a16c5b95fb1f522bbc96d91bb2e5155fe4ab8bc103022eac5f2957eb0b361647235019ab761d7c21f9018a95f0cb4aed57a3a1ce67a2aa0c0ad237661aad3bda7712b1657696d9186abb74bf44ab554b96f660faa63d4c705c265ba910d84334ee2f92c5bd8b71c8e255c0c08be4a7af69dc4ac4e639cc6399c735860727ad41be40b83252a894806456836ab2eb0354c874eed85460a74403933912ad3b467618ed120f5449636b88a90e9d56a60ee81eb12cd583e40b88112a2553ae22d8805116240427e5c9590d2242d28b0c95d25fa3f42816d02d12b1386e87d9a12b0a3320c8c59850a5674accaeb4e139c26386c14f559bab3625748b0832f065a56928b0d59b037a38444ab5ac79cc2255433a96a7090e15248e9559bab366b1c8b095ed1f9653ac45691612b366b1caf68ec11f9653ac1cd933b016a1314348845b1d4a1424b0791772b525de48928ee71dda687ccba881b354565d641a8eb7354553aea75836aab534cecaf686912b524e84a75d57d1e5a6a8a7e5c0b52b364584af690351e8e116c34880b70172583c36c9039037a06ec74c89571ec63f2c87b83ef2afa53ac899930706da412c17d82f3203e39544a890f1035641928b0d59b016a583c26291610d9a204434894df32ea144487d93110aa641eacbac69108b614228b0d1772b3602d4262869129be02dc05c960f0db240e40de81bb284e216c42a903508b61b347a38ea51e4e4584cba80b5037606f48bb959b206a3d1cb0786cd098a1a4422d8ea52bba537c284885b1e4e4804a1391611086204436c9039036e0a7415682a920de488444d954b24c6581a910d78f12a965d64ad88fb32ea488444d99d506de43cc0a490df0caa19742bf857d2bb54886bc78954b2eb0b0c14d55dba9a2576ad63c6d32c1d661e40b836ca2131524a6c559b92ae45dcacd88112212583c50486d9037a131405c80b7015e661c47d9ac7048a65d432c922132ba217c424885b2a8250cc36290f32b726754bd1595dab3665d449191092c1e131405799870cf61b4c845995d098a45dc0578811358e091433d97c720e6144487394af11362244d4290b720f5657692084371e461224b815221ab3665d4491865322ee2044884960f098a02d40579987358e091433d97c7037641cc36681bd0eee488484594d108ae6574aee93390a123a9487e95ed240165d68bb959b10224424b0784c5016a02bccc39ac7048a06ec839867b016e02e436986cd12a606f4cba90f90eee4cc4afb959b330e13140dd81bd22ee583c4a99109017202dc05780b521f21ddccba8811358e091433d97c711f641cc36986cd0c9640fc468845732ba142475290fd32ae57b4a5794b932c6224476295beabef57dc34792212116534421b995d24825eec879851732d2442c448905ca4435f1c47d88111e9a212442d930d2a82658cb2887850f124884bcc9a232b1543e64089ac7048a19ecbe386cd21f2473c47d88110da6115c81f997911e243cc42d99d5211638b479151cfabba473c32593390a0a142475290fd1ec644cc90051cf90226b1c12288fb0db2473c47890f310865504362836d2b72659cb2755afa6625862cc3d59b330e23f44aa5987ab364424b0786cd22ee204450480af330e131436995af1e1a43eaad7d5af08ae114439a873b0cf63c34b8c8f272e06120479185412c0d5c6643999e1228d56be4a991772b362044884960f141213140dd80b5015e56bc1cd86d9330e358c81c895b16e63d6c9428adb1f66651c5dd928915de5c645db970b178258147e0928b0d9a334c0de9a1d0c96194c78690fb32aa3d1c8379ab722c20a740828ff922663cc4cf094d8b43b577467d895b214232fc839867b10225e5c99c85050a123a9487e93110a8e48047a691331d8a0fa46c692d1048a0b6416794c1343a2244b3f8e18b43b151cb199a1d106d41be47e89549e1b45dc40888731132677c4aa5a1d8d8a43fc8c052018a8e4c4428b9073102252e4a1391ed2ca248042f6905d2cfe248cd0e8f0d106d56becc38d6319f640e44ad90a1197e2dcc7ad9285015e2b6c7d9994717764a2405a8aef2e322edcb8580b7017245dc6698bc12c0a3f0494595af330e02bc8bb959b2212583c50484c50dea22649f98dfd12a956be1b595af2bda43cc16c8d8d25a156be5b98f5b250a02bc56d8fb3328e2eec94480b515de5c645db970b178258147e0928b2c1e566c88486d3330e358c67d903912b6428465f867b016e02e48bb86cd19a60dac1b782cf2bda43cc44d8d8d25a247fcad7864b0caa181c81f8457086e41bc89855af92b60b648bb881112a656bc4ad80b7017245dc81c8cd3037a06eca6081050212)))) (q (q (ReplayFast.packedGroup 6 0x39c4992885934da46644a899f31e561ac479195d112a94e967f3824d0dea115c7f64f118dea09347f38fed08ae1bd412694651fce3fb422e8f1112aa58249d289589e2362b478886f5048a0c44d368fe723ca67ca9d2d62712ad4796c568f1123322544221824d0dea51947f38fed08ba479412286f5049a51944a998ad06223c44d368fe70e4e1fe49d2895b0d8a46644a8944306fa0e6c7f6845d25b6042c8fd8e4f299e3d947198f2d209e3bec4ab81e703ea5f4c22890511e46580c99f9a3b0ef63a7446095551e924cb49038195079e41d492251e592b2589c4ab507585e650b2d1dc95b347643fc1e590969e231bd41269928b15b1bd41268fe71fda5194c568efb1e2241d2d48da9123c9413e42b885d0ead41d6228960712a63c9c7bb889b275e257447e8954add31af490f87dd055e256a788c6f5049a3f9c7f68f110e8a64a2788c6f5049a3f9c7f68451049a1bd47f38f1128ca254c1cd8efb315a3fb422e82551e4e3cdc35e96e1243e5ba44a8889b06e60d3c1a690752b8a4bc48278f271e6e1af478886f5049a3f9c77d96e112a251944a98fed08ba0e6cb74889b06e641d497882552b8a0d341a782af245209544a9839b0dea093477d86bd2dd2226c1b995c51fda3cac9d7895d25ae25542a184571e45413e4ad97210fba48a603e829c9e2327c44aa4efb90a2213c3ab54659fce3fb44558453264962b642588410ead68b64399a2ca4c334ec69e9260b56b23ecc915801848a0dd2ac8c7010e261d42c3ace2330e94ad640382ce9c7301648264f9d88663e728a9d1af2719576612995d89c034fdc92b8f20a58b537c22d8ea5262241ec98e8f0f8aa65182a35d46b09b96ab628a86813559464ea8a98f112a94c3637a824d28fd437e2a193289d3725447328e61113210ec74d4efda84e245c91b4de9848a52a26f7cdef1bd2256c16c94cca763226c1c389510d0a4ec2b28ce772ca144fe4aa8685227d5db69fb98e6a45f0c9491750cd865a5caaa64c17729916686ab099a0a2ab0e4c8aa560592b64d0436290eab0d70bf416259cd92a62dc48d8954aa2435384c2156cda1e2259c1b98e4d311d542ea8591bf2a6e5b32b34d669224166be3e999aeb03360644a956558ff24eb2c5bc45d04c240427eed2fd1fb94b260f0985cb0a70e441cb8966adb75b6cab58f3130a5388e71181bd2592255471190dd11360934057959b100e45dc26295111e954b2670889569e9751b46fe579baf363eea711ce2312ba0cb419795a4b0a70fa4c0a4e819d02254a711ce23015e566c403903930a626fca8880b5098a3d2c31f993325920e8c4a9933b0caa02dc05c90f31b1a45dcc5b96551ac62dc456d8fb325024a9494294bf15de4994ce68bbb251253845e0986b2c0a3f049458b5f19f6438c6a48d3b19a613a4929895b197e4284af98c6f29ee50648664f4bb0a60e8c4a986912b36201c05789bf2a220d8c0db81bd22ee62dcb2a88ad037613147a58951102e21c435e976d0d7a21c473a89530d22255c77e84ed0a2a48ec86f8f4d261a255447e85ff2a8266fc33a99230cda3c248c990b71e1e06c4b69994aaedb5db44aa4f4b9e96388eacd8807015e614c4df951106c606dc8bb88172caa13144aa946d1bfa67a4501976d91fa19d441984d924c65db2b2ac8ad11320e8c4df89532a221a442ba91b51efa595487d52c9b0a6205c8bb959b100e3cbc6b183a3137e0e4c1b192c90d6e33ec05b80b92b4a43cc7118e1f2a2236349628fd712a94b166378b711eb602bc56d8fb325022decce68bbb29c202d4a5f8aef2f362f04b028fc129ee4a14944928d037a06ec81c930d0172254c4ab9177316e438c6a48d3b2b36201c66981b7098a2d7c9628e01237e47ccbcf9153088e38e402692b502f25644c009ab50362196432194191ca662b2c00d1f31c024b144a889573002464c11295ef3466256a964d8530746254c9648575115a205c8bb959b098a57ccaf880b70172256c87988fb32f61ae43ba9465212e1a44a9c8efb1e2221147be91a92452413cbdd859331794b26964895130a60d8c797881722ee06dc26288fb0d721dd4c91997f0c86248caf895a53202387c84b87f12dce46facbfc81722ee23ec35c99230eea25447978e651cd206dc26280af2b4a640470f997f212e1fc48ee91bf0c725b9a964d5f312b55b9e85b96e709b1576e338867d12d169de35e96e8b0a7614c33a8954b0a702bc8bb959b098a614c403824d2a2264cc6fe8954b0a70934b6458b7abda09341cc836a9f5b675c97e522792a210dc913552d902254b2948c2dd32dd4a3e94792912b0e323aa57c955295e3eb45778fa92bf662dcc299a770d2261acaed89572afe061cbe892c90972658ca6f50b9997a4b42a57cfad15de3ea4afd8b5f295e62dcc29986b1e62690c85c927916e254544ab957f030255acc7885bd0b76564cd4286cd34a2461a964c957232255fa7d6c957030e06147d692c912ae06140c394af12a24d94d3e90dd073e0e4c1c289572dee06140c389ad21f238ec4ab818112b22b6c7188fb31f4257eca1a4e3bac46611471d914ea6cb54544ab818112b2255433a84b931e206144d688ab08b64d4c17e82c5308a64e40518f2f26ca4042964d8531f662b6c4ab935312ae254c7da957f21b2404ca5780a306d65cdc96482e530593eb6c5b95fb1f6a) (q (ReplayFast.packedGroup 6 0x578464854f7a9ee4a3aafdd4f719213f065ef8fc09c8f2f7c7234f5b9eb62ee2a14cf5b17754a167ad9284a54b4a945dc51dfa54a2eea7dbd2a5250952aea558fb69f7752ac7dd4fbda9562eda7d9cfb31f794a067d992809f533ea47de5079a0f2254a8f2ce0723c93e8e7d191dea83f507ca144f419ce63d02b9ac6112e69473e40b91ce9c6717ec7194fdd9fba2572bb6cddd2ed947468e8895cb28f0fa4c9c4e179cc2385a6fdc0571bf54fe673593f8ab2f3e8cacb553baa762562cadd95b12a965e63f69978ab172084ac54f43922a3d0ab2fc37f2cbd5ee6bdc895ab45b2054d1651938302464aaafd55f12a538e671c8952b58f39a4d634fd19fa22572d02d2633409680ed01895caf8b154cbe2555d92125572cf1d9e312b9646e736991ab16f22b4c5b58619eca3d1c06b850e9cc7206c7315a51915a6942a0dc6f12835586e379961aaca339bcb284f7d92ae028c5778fa9015202b426295f11efa6184ca395fb0ce63f2ca8a955b12b961860518aef1f524a0495295f117ca61845dd8f7129c2610aaadd0f31fa150b67529778b31315d4a12933c9efb57c45f28f7d16e63d6ccc480a3292966265778fa9328e61845dd8f7129c2610aa9dc4bf2a756a664a8867335313d865b98f5b1f6a61845f28f711ec2610a7bed5f112b23df42ba86730d226624a4a4f7dabe22f945af94fb254a4a145d58bb925123dc4c2194e12bf63ea457780a305fa3df2890d28922415dde0e58df2a047610c7b85121a2423dc27b0cbbb29c146467d49280a8b70c94a2d57d1afa2690cb249190b0c34a145dd9288b5236a444a8521b90226adabfdd7fb24e557e64aa8a1111b657e43bb88e311be234c90d986129a23d848119777285a556c9d795ef292e6964a2186c11f7e0db4129907308ae12e4c4080af26ba4be44ab9353231e21bcbd097e51fd9620650888db2bf21ddc3b888e311be234c90d988130c253447b090232eee650ca16955b2bde41cca4b86c13246662c79c81cf2fd205748d299b11ebe403c8a48895203a1caacc5d3af34b2510c7df8373072a0e841b684572f6a662c172920526a6255a902c9671e7e4814bf283c11ca25d747f686d92aad662e50888db2bf21ddc47188df11a6486cc3094d11ec2408cbbb942d2ab64ebcaf79a5928861b047df949730e641cc22b84b933160b2cd46945f1fda6a6c9da875b2fca445434790552bcd556e33b87ef2ab55f967f3901d222a1244bf2542db102486cafc986129a2408c7b09777310669641b983a106da585cc47979502ba5ed4a16935312ad5ddec7989549ec3254c2bf9758abdf50e4c798954b0c35eb4afc53fb92a615f49fd5a3f92aa68fc249867530c14fee4a9869127f557e64ac95f91e5a238caf7825504a655f47b0903d2a4e5ebaaf7d5f92436237c47189552bde5ddc1b655ef8a8664d2bbbcf2d12b20cb4ad28955076e693cbd755f9abf2255aca2c7f108726512afcd4d12436234c46f88e314221ddc3ba95f912b25ddcaf7838132cd57be89783252bf2525c3f884390d8257bc7dc96a51fce2554249946eaeef57e4bbb88ab1e1a1bd412698730fe210e44aa849321093c36897977711562564c488f0d065a0cbcc7c95a51f124b12786d02306d9659e0c0832524ae255424987f108720db480d957d349d3e764aa84932a615dde4ac81811e52254ca59942b2a4e02dc4aa90f30926474c93191892afa0db4811c38711361b04a465085a2524212c40d21b12ae56d4a6895032bf2660c4aa521ba43656d44a853f1915a55f41b5542da88250b290dc95111c6236c3bb8775243653443bb94970eea44bc9f8521b92b24cc490d53f192a210ec4718a110fe24fc4af8988120462554729849309c23b2c8e98eb12dfa5ddc2c58f9ca7e325443ba87771422238c3f889550d0a124c9bd93f123a538b66418c8b2a3165e63ad8525241d473e18891cf200d69f6d3e9028a39f3b1c7f7558b8aaa54a2d11d01d12d2228c3ab5799a6a650c27bec2e1048a0b22d2ac8ad24514e269c49a54ac6f254c45596371efa3c9a7a1c8a91e8556fe9e19353299d63464aa85ff292e41cc7f490e9078243fca3b9607112a69b4438886f2eba6344c155435af765632895cfe722565fc2b2fc89b0702597c822542db05a50b41b94e3185fa531271dc3a11eb9465e9669196a1f31904b4d56f785ba5ac2d3ec89b06d961be8f78f229e43255c18c90db06e63c8497e986ea6cb3d940f3933ea45b19fc9165a2fb45e3c8aac9c3191f7149e64ac933b31e13c7678e9054af732434bdc56e78ff20b3acbfc2f9298962f68bb84c520755eee66994baa45f48bc4ae522987020dcab41cf4500ea5a0c4aa4de5997e256c9668de4a9a723f44089a2b1e4e280cad152d590264b5477194d29d173a2c3a6533588864cd283ad40d12a55556b6091b4b21b3f34c865a3b9e564b6ad49c39b352541466f38ddf1bc625748799160b54f5a9cd53504f864a0f02719c57d2cb14de6a3389549d1b46e4a9e8fc90cea3a34b7e5407a80e4de479354cf84a64b6c9ae807521c947ee3f895baa3cb3d147048f55349e25528ccda6d10713bee48b99e29e235a2cb3a53a591324f02c56c6f5049a3f9ca328fed08ba62b49d28f10b15b2564b1389569e231bd41268fe71fda3c442288f269e233c44c5683110dea09341228fe71df6) (ReplayFast.packedGroup 6 0x5f6abead7d512b15886b10909f0a565d8aa4fd8eb293e5d52addcbc92409668666f929b19e65654ad599a0a9972f944a98951281a3ed4c119a9524096346637916d2db25d54cee4de39bc6377c8a94fdb9fb6256aca8c95107026542a64cb85170e590ca64950ea7df19d4a7a4dfb87460daa843c24d31293fc633a8ff0abb70f2cb9f4f41902620cad4fc381294d3fae96d98d89ef725443398f7aa7674ecc7f5523d913666929fcc9550bfe3e72911c9590bfe63c2bc5cddf25fa4622704cf451c12693c80d59ffa4d25f44c4d4edd9dba255ccff84b92f160cbc18c922327f2256c91e8dfd12a94fe640f86d31cd257e49fc5223a4466a7c4ad52238de2255cbc5832f247a226c18c832533fe41cc25c86b7103e1b4c91188db1192234cc9188951e82576cbc58325065e67fc8398edd210e1b4c96d8955076e12e44ab8f3d1fa63d34b9c99492971576eb64935b35765d74437875b2bb6682aca4d0e72f115e2ecff86b71dba255c843881f0da639947348e6b0de25e2c911895b11b6234c47183e9329212e4bc5895b12aa0fa440f86d31e5e43a4a3792fd26a653546fd86751e7a5a54800986910d620a49f75949b292226cd36977506da21ac9a9882531a16526378978b12b6255c35b89550da6207c91188c933fe12e476e90871062498c6fe9949247967fe37899ff12ae421c4ac8181296a549c7979925065e462493194cb02121adc76e881f0da65cbc4aa88fd2bc620ccd0f97872446238cc1559ff92a23cbc8438957324a0cbc4ac81812312498c35b881f0da639947348e6b2f16488c4ad88c91de22264a3b4eddb53e256c76e824505b20b3c403845133fd3b764ab90871dba6a7ca658f2f0de21adc96b875f2b7667cc9f187f934da5dd41f4951105960ecc18c825535725ab47038e0b1c824894c108f971f1d67fe37899fea99722b4197818523120dccd3692630682506c35b88c92c2548f6797935d2b7d6a7e40f86d31cd257e49fc4edd8de21b4c3af975ca33369548cc53ef92aa23f47d7914127de3c9a843c953210e25644aa941b0bfe236cce7508792a63cbc8438edd0312062cad292db249e6a7a76ec9531156207c369941b11b657e44648edd1dc6234c471923d12b65d74a6590e9100e4e644aa95a30eb23f9c87d9451091a21bc3178f9f33224d7cd589a4f24c6226c94f508787ca421a94fc4bb2edd6a7e22d88ab0da64042751d353308969a64ac85ff26c5421e4a986d31156421c40f941b0de253ac46d88d311c65d74aa28fe710de51464aa945134d15e2eafc978a9bcb0b649765197a32e3792d64d4bf1f75642e91991d326fa5c0a96bc6b725ad4c569ae9494b4f7525ca2f542d88b650b4a844e3d897243f29a1c7f12f2138367068958a48f2bbc923961eb0030e1cc00567f99a6458ad0ed6b32b0e5d42cb9c0a9278567367d999cd16bd5a3e11683ef06125a3a890cb7122413db6c7597552b0f561c6455077997a1e4465f55c792aa256c24988ff087e10e4bb550af8872539ab88c08107be06bc8f6577d92b61ddcbbe5719824a4302962d2c521ba0c6c18e95a5049a536a962d865049a0dfc1c089c711360df44a892c5017202ec05780b72e7a5c64aea956d27ee2554d41945728da3d14246971112a21a1422190af2b8e498c2a2920d29da3c9c7a690771eda41aab88c9530746079c989971132e60ce419e920aae334b141c0895112b66a0c4aa52c5849a0be416250859eca1a448044f0d87d20a7ac32c95d07d26192a37c1812ae1587ec1194871f7937fea518dff2c4d49b64a8889924d95d4e96d90a6b2134b6ca1d53938a1e4e4cc844ed9a02a3b627d9cfb3307e5d4cb0f93d6ad4b256405a81ef201148165d59204b2cf1a4422d941eaaaf605cc5c52059c8e2f04c0b4f5faa3e63f2cd8c95107164d1abf4d0ff11fa441a90cc87326223f642489218afab12e4b4851e1a3c24dbc79393112fa93ce635e96e0b2e765cc4a9598b95de52fc93a57e5b07e52447d452ad9f4a4ab26f6c2f91bda0894d195973855a0aa4cb952bb85ba1fe4a2b55d7a2fa41748ec501fb02e52447dd53df82be056c9ef4e2bb06e38aca9953e991324fa290cc95b121a4862706c67b216962664a9857f31316a664a88899353139468ef94e0afbf25642bf97deac8b591440b836b1022255c40b825504a6257497e8e10ac5b1a14d405a9988766a62c40d5ab310157be3888756ac8b204440b964507320e6c4a9939f10222574429839b12a657bc4ac962d06aa0d4c428884f102e48d48c782a31ca20a6c706895308b61a444ab901f030a4d4c4a8836d32ba0b3c1c083852d52392ca2c95d725760bc28c7c45b34a16206ab08fbfab1a4982af7c81112ba06044ab562d848a0e6c4088853109e205c4ae96452c5a57bc4ac562d92a658b4c0c55ef8302255a7b8d9d506965b2278dd5233495470e8e18f22a9cf539c4ad4f13905620b48224f17924a3c6478b8f131e364174a964fa99f5260fcba9961f31dd44868c88b7b2ea667345af98eeb1cb63944ad50759f7a608c5af91b120ea2d72c72c6c1121a6394ba55287a50e44827becf7d2929408e7db91df2512538481156cdad9a2542b80d70112b9501ea038952b3cf2054cf35a3fb47e2562932d19124c95d566539754aec3329cbb05751994e5d42947cca52ec15786af0928eaab7))) (q (ReplayFast.packedGroup 6 0x3c86349868f13d6255ca6b895127ce19d4228926d08862264327979312ba680c47e88113456677cbc799e51222123443693bb2e755e4e4ad981b20a256fc05480ad26ba43ccbc9581b91326784d1553e78cea656aa6bc50115de46442e18b7316f65f947288bc112ae13fc27594bf13d61a3c3498d6319f63d9422e94d70c9a194c5f2902330864f9ca0683812002596c641845108ae462c949981b0cea124c3f88ff129ba111cb4d8f2112b9606e4ad8cbf21425ad4d30909512463634c0d895b2d6a596c80086751fea256c86d91b305ba5fac7fe8f4528c6533415582a725ee40948608109305a4a44a6780e1039e47a27fec95b33765ad27fad1b52e064fbcbc487f90fda518c7f492f7204a3fd47a68ffd217e3c8ca4b8f270da6688c43f8866b0372d7cc7798231792433c56d93ef2f126714c4d8fe9323a31e471698eb198e4a6c67099db2b564c447a7967530365634cd197bb048a4d6c7f753e7a9ae193433a926ca19f256cd308d8d214232fcb2d918b1906436c1c0940d1ac633ec86782dd18de5aecc75929b236e1bd45d59205302e31dcbab8cc719c2676cad58f4f2cea606cac699a32f7649a45e98bd527ce52643189acf278946decb7831d06d947a60c891e8b597626cc8e8c791c5a63accee52e197564ea4970581386fe5bba7f8c7f11fe1535e2e18b73250a1404577919116f65f94a1492891ca22f044ab84eb297e27ac6b18cfb1eca11748008d4929ae256c65f90a130265034d658b5f31de608c5e49a61236e2b6c9f792711f463f0494595e1212a60cc2e19813359646dc275867513d65c0c7a289571eca1174a6b895b070246cc16c8def29d259ec1a392e2b06731bc63b955b1eda4a6cb2d8c8308ae462c645983b34c962ee6aa8d573176427c4409832a36f170c5b9850115de6b2c5af98ef1eca255c22e981313d613ac80094d712b646445bd97e51ca22f048db918b219e6b34a42931721b6685ad66ccbf19063d84949909512b642845f2984318de5aecc75929b08a269846c6940d1a92358c67d845d359a1bd45d594cb302e31dcbab8cc719c2676cad58f4f255a606cac699a32f7649a45e98bd527ce52643189acf2e8d6b364ad9a611b1a3974cdb83a1359969966c68cbf12b6331c67099db2b563d3c9569a6528696b3e0af90c2a19f0e04b775a61863267bc7225acb8b863d944ab845d302646cc4f584eb29ae256cb5a84ff0d1e1a4c33a9acb34c227ac27589570b863d9422e94d73596604c4ad84ff0d1e1a4c8db998512b60b74b5a867508ba433c24399bab4c346d4b8193ef0ff23d14a3194cd25ee665c81290cf021245dcae99a60b30b521498b92c302fa4b6a867d1d50b1e433ca9d8fe9330a525cd6786d30eba1d6c78f9700b59f433ca9d84431fd26614a4b86d31e3e5d7427090c326174bdca3151b787465754cbf91b726b93c7e3fb87ed34463c7caeb58138a0227ac27589570b863d9422e900129ae2544d658d8d16e62bbc5ae98ef0886256cb5a8cbf1a924a148c88b7b2fca50a49448e510d1e1a4c6b186752cb6320c22884572316604c2218675048a0dfcb77821b35864d6c8da93ef33a245dc3808713330a4c2c770975cb02731bc9469293212a604cd67825304aa256c4ab96b5214232fc5e089eb19f63d9433a8bab176a55d45e496bb31d64a6c8e8864f27ee533c08480af12b60b74a6290ed019653048295acfa36a4fbcbc487f70fda3fa4aeb8893114667e48468f22b027596c8c5895b12ae5ad485091911ca22f04a5f8d6319f619d472e88ad07420e54d668adb236a5554b8193ef2f123ef43fc905b28c655d45e49177052a604c86793e734f547466c68cbf12b62f9486792e118ee322cc1d8cc719c2676cad58f4f255a5634bdd9063204e4742d66c95b2142358c67d82dd290a461c9e18be505e602a405680bf308646bc829836d17560a541be8bb52aee2f24c095acb92b65ad418c946f07963bc4cf7965b1dba0614cc2848727de4aec94893c3042a02fc91254d78cea124c3f894dd2e063fc44a88e79088e0e04790895d277e23fcb0b94d7347d3c864a8838112ae0c6488e8e45322a09547909346b5876b0c7e2895ab5870914a4a97ab23714efe4ae94d132b138fe22199fb327947aecfd94969ed34b6ccea4e03991660eccee59efa6a63bc2972c77732b155d65e08bc912ae3ffc7e097d11c5f2eacc0b52e1a40a5f44b4659dd92b632fccee4ebf865a3afc270935d25c23d1487992fd21c94c96d369324a4db49b44a85893902e674a977c24505b24bbabc9d9d31e5e385c863526d8a9649b2722c319287538567438e851fe1598e2a599aa9f17363c4ab94e12d6a610c968581399a632fc63794f7212a4a646a48c832d7663ac66f8cf32b563d3c956958d2f7660ec6458c772d1a2f948bb92d09f2b0f3cc1658a5902e5bd2a9fc45708a24422979c5492c0d426674284deb40725744089a02a21312342439311263e4424b035505b01e358c7c9529f9d961384758912aab432054ad05067902a419a9afc4871f3d66467378e7328a339dca694f8f97ce388c5f24f97a62220eac10c6f125ad390634895089c17395c16753fd9f924ff4793561f96e2254c89092752c3d4f8e8909246a217442cafc88f0a48f2dc44a98aef15b652fc93a9246aeab2b6ca5f9264affb0c94bfe5763a316) (q (ReplayFast.packedGroup 6 0x60ecbb054f18cea248c47c94f0ac7f1fb43ad8726a3d7254422186750dea0db4b9b889b0ff20b74cfc91eaab43121ca4b58d18e2249643ab4fdb92b61dc47ed57ef8d825fba7f8c7ed20a938be5e08bc91c5e3f02a4fd91d293d5f46b4697d124094b865e092e112ad47a663b8f3a9d0b115cbf155bbb04656ea84cd82331395d5e5e497569d0f3a1c84c4e03a9ee5aecc758c77212a380a744ce891d0a478a7f9c50115dd5d5ec0b9756aa3723f4a8d566fa0a22574adf80c3015202b405e995d21e60bcc17d8e112e7e59bc1e483c5204a3fcc8f4982cafe70c84bf95757997e481463b8f3b2eae67729f3c24d34293c86a6895bca9af33ec2e18b731eca11746b186930a021a3c4f594bf09d613fc27e8aef12ae2f048c88b7b2fca3944a6b8d3b1e42194c5f2902330864f9c4ad8cbf21c63fc4a0690011a9263442e18f6512ae11747f8900113d613aca6b8f210c9a4f9c4ad90a1197e14045778b7323222decbf2865317ca408ca1484fd09fe1a3c3498d6319f619d42a599ab1d12058c826902521823d3408488ad08ae5684b1f88990886152c4ab867508ba0914c5299211d7e152c33a88fd2a7e587275fc95d32863afcbc4871b344158fe73c8f8b19a61b5cb1f87bd2836696ac68cb5f31de608c5e492052bc24254c688cbf1ac633ec33a8923358631bc63b8f3b32f209341d194392e7a6762cbcc81111fa438c69d8c8308a2115c8c58c8b307667746c688db1dba4e6c79185432c0e65e498858d192ba363c5d5981731a25034c77919116f65f94c118bc9240a32fc6b18cfb357a650c6418adb23166b2ac68cc6f18ee556c79d98d133ba626c56d943919065d5acecd6c91e956b0e1c39ac332421144a638dfd0e3e1c84a3554c792b60b6402280bf2f2a02a40618e1f298e47dc97b99d89cf322642a58675124623f44089a2b32f2677a7f8cf210c9a19d493653e789d627ac33a84932e06535c2e18f6512ae11749f3900121c63524a06850115de46445b98b7b2fca3944790865317ca610c8118d3b178213ac4f58d6319f619d47f8867532b53fc65af98ef1fe25a6cc118e7912ba363c5e49943287231bc64194f72d764814c4697e125aa5eb479153e78cea656c4a84f218b862dcc790940d12ae52fc2808aef0d261a3c4f584eb09fe535c7b2845d20024f9c5af8bc1321a2b6c7d1919116f65f9472898ef30462f249388fc1250a50a4944928b2bc2532c65f909512b642848718d491a76358c67d86752e063d148cb959b2c1e574cd618c6f175631dcaad8f3b253656549538df716e6503456d8fa318de31dc33a97032002352469d88fd33b649bc5ea910f0c22557cb034df792ba363c828951321e6634496d8df724de3b64a4c51978b862dcc790940d12ae52fc2808aef0d261a3c4f584eb09fe535c7b2845d20024f9c5af8bc1321a2b6c7d1919116f65f9472898ef30462f249388fc1250a50a4944928b2bc2532c65f909512b6438c6a48d3b1ac633ec5f2989b18f2556c79d91970b863d944ab845d20023524a6b90e31a7633ec5b98f21281a52fc2808aef0d261a3c4f584eb09fe4f9c5af8bc1321a2b6c7d1919116f65f9472898ef30462f249388fc1250a50a4944928b2bc2532c65f909512b642845f2989b18f23cec94d9595254e19d48ea8e7f1ac64fbcb8199db2be6699447e8245070e57cc9a48edd315e54fad32ce2d34c9465e6c798d1232e6772aafc86d277667a28cbd5f31c59676e47e8cbf12b6438c6b198e1198e3384ced95ab2ac235346ad91692146410cc078f931ab2352c69e958d2f76465c48b952533461eec126955f26ee5cf4cf49738a99719d42499702b21b3c842808aef0b862dcc8c88b7b2fca1a4c34789eb09d613fc27e895729ae3d9422e900127ce2d7cc7790e31a9234ec7288d6319f664344ad8cbf2872320c8c5998517ca532c7b0949d0b863d944ab845d2002535c40888fd13d613ac79086930d1e13fc27e93e70a022bbc8c88b7316f65f947288d4916be63bcc86895b2872462c64190a1197e34ec6b18cfb17ca532c7b098432bc2647484a98eb253656549e785c31eca255c22e90011a92535c8718d3b19f61a4c34789eb09d613fc27e850115de46445b98b7b2fca394479093e716be63bcc868cbf1ec22f94c2194cb2bc242544ad90a12872462c641991d31d64a6caca92a70cea475440888fd08ae11446b199431dba31bc63b8c8b3076331c67099db2b5655846a68d5b22d2428c821980f1f2635646a58d3d2b1a5eec83189170dae3c8cc578eb92136567cc1553cf9b1a47349e798a2a93b610caf0991d12ba363c84a98eb32865274cee4f3baab63db29e7ccd3279d64369f3867509263fc473c990d269e25747aa93beb21b124c3f88675336a4774360890d21c634ec6b18cfb17ca532c7b098432bc250e4641991d321a243492991ef1022442cd5a8f23320e417486f87151e764c42c86c95d1b1e650cbd68ecb34ce6234c869720a7cf4f9c7fa867508a25e4c44c854b11fa2044d1599df29e265e2bc9c95d269e5e4a7fac675113246d4b8193ef0ff21fdc3f68f4520aa3fd4acd95d32c1e0b1ccef905125b53fd644c854b2a76431c98f8ff4b2f3450c75a997920a93c86a6b84eb1e4225442a589eb0d1e1a4c33a926d11323a6c8da93ef0c9e1fdc3f6993d263e41547fac6b71069) (ReplayFast.packedGroup 6 0x3634850990d0af2380c4a8857915de256c7e2969d190633ec5b98d632142197465f918b250a2d74a7d8adb1f66477c9448c6f297e3ef4b85928d252642549eb895112ba41cc2ff8d8d0cea680c44c854b2a3624448658cd32aea4a64b5d98eb19be33ccad58f4f2cea5634bdd983b191631dc7d18b85293650442fc93bb2205380e5f298432d7663ac94d8e0312a252fc5ae8adb1f663ef49eb97d1175652aa701cc77191660ec6638ce119e62044ad58f4f2cea563477f97bab21b19d49364f5b913237f277fd0271df54f7e27782fd27be46d2babc24531d14e9683493a4ad3b0be4a0dc24d058957de25c95f712ad624e37a9510a7bf1fe416555f792b632fc6a483e92bee34ec87193df190652fc22b89dd08b611445b998932a2a17fc2fd85fd26c25a9cbf48bc11b1e4144883931f292e0cb45d5941b0da61adcb4e95a319f65d5c27796f71dfd5d5e57797570bfe2eac7ad940d23222decc1f94e119f64a149448d8f21424d3cacd8fc515b66b146378d6324ea64349888fe71e4e4a349688e03243d5d5e5f2975726ba56fababcd63197e462c7ad940d23222decc1f928725264254a709843176a2b6cd6292751fce5d5c73f91ff18dd380e3d48cd2b127116c5b9845727be320cafb90e31a760fa48c58cbf1a9233ecc4988171022204cb07931f33a6363c91b8d6317ca385c5d5935312a23ed4a578f5b2dea53849438c6f2442380ac49c45b16e611444ee8457297e4f7c33a95f712b6535cc49940d258206040c2935317ca48748e28bab1ac63d6cd65921728f96b2e57792bf23224c445bd983f29c24884d658cbf2316320c5d58f5b281a46445bd983f250e4a4c84a8bb519f6438c69d895b2142352447e890933a6363c196999d15b649d4c4e9205323a63ac94d99dd2b2a60ecc518c8b2b5631dc63c8cf318de53e466f8b5f19a62264d549ab10dae0b64122871b0dfa57fca4c5acbb596514c9b5960726b60db444a85490a8664a419699fb26224dacb0388990dfe15242a199290b0222a473359fb8e06525ccce99faa583624c22d8b7308a2277422b93df2bee0fa44ad90a1197e535c33a97e928fa2bbc9608bab281a46445bd983f1eb65384942928919f652fc641918b0cea4d3cacd8fc515b669946379275111e22645018895251a358c5af95a325263fccacb9a0b358a42548f48c7726223c9c94d8c8b2c0e1b3490f983b0a86331cc5a8edd1e863c8c2438f9f1e0e61ea960d21d238a6b2c95f931126d6581c44c8a03112a15242a18fe71e4e1604366921f0b064b0495e892b124e3c5478c9aa92319485ec22832d33a54afe246932b1f3d399e960892b124d6b2e228845b13ba115c33a8edd3596233c46d8e67090e385cae794b90b02587495f9216a8fb114422b8675328e13bcb7b978934ca4fbc9888a032c0e568c2a18fe71e4e3c8ca4b8f7528fa5ba43d49940b12733ec22d8b7308a22774a5f93df190657dc8718d3b07d2462c65f8d4929ae19d44a88b5d312622642a58d630ff25504ab58ee507d219d40c0959b2fd20b2c9b582fd22853b965f28ee511fa674cbf48d8f20a20cb49a98bab32de4bb47ad8adb15de4f5c7d9919729c24a1ca55922125265a34c8e909531d66774c1d8c8b18f249a45e08fba9dcb5504c158836a1876274902589388a219d422e89513126110c44c90c32a823b94820905f2c6641a476f8f9f1ec3121cc5853df8cea57dc1f4895b29ae11743a587390e8e1d0c3a483a3049a6b0422b845b2182624c9ef836b2d926af440b954133e61adcb5394391ec24db4a3097392e4a4d7aafbc3e912b6535c33a83192ae251bca8a8185030e471490e90a52bee230c76e9a6112a2385c998559fa6da5b249b55a13b426581a9e7d8b110265a72c49c67512a2110c44c854b21963a24ac48ee50d7a21c4aa09893105d3b9633a8ee52e7552766b1953f32424b427b0c24d219b54fc84390cca8a339bca285965915a22aca6a996525b562be5bd97e4af8b447496d8e44ad3b2544c58854b1eb13b6633a8ed8ae7321cc73786d729ae19d422e874b09720e8c12697392d3a5f14b6491c535621adcc5757c59ce65f14bfe5739874609341b55a65aa8257ac246936ab58b39d4d6258a988ba3d342e090249d873b0cc544e7f915a0e8c3ab5499870e4d6cc528e8b0eae1c5c38c870f35624c44873848d09c13b669989662aabf39bc739936aa4df17fc4ae59dbab6a3c8a6fbd7ad2fc556ee5e095baa32f3ef4a489822a9972bbc7d494bf2d7e64368c88e511fe650344a88b5d1f7a55d2ab1ce512046610cab1588db5760dbad65c45708a23b7447e88cf315e3c8ca5c8eb922874cac8a1573d921a1ae4a9c50b9b53a4dbc793566fa2ba52ba8e1c6d32661541e0f39039038d3fcec118e2ea9af11747b285c312ae4004a6b8ff30b862dcc8c88b7b2fca192c5f290231ca2610c2ff8d8f12ba255c32386450c9217f42fd95151eca19d422e95070fe20fa47e896f1220e205c87f926d0d824774349868f09d6115c6b199232372470c8869439328633ecb378cd32171541ea6b85ff12ba255c32386452a2a19d422e895b2fa649b41f48fd120a25fa440b832d09d6114422b96a70d6e3bfca67930326ba541c8794effaf12684c77f597997925f42c4fd7ad3232627ad2dc7212a796886c118e2f25a154fe1268dfa9d7f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x503433a890d21c61b0469d83e90926352456d974d237254f499393d72622608cb858ff3251654b440b95a332464c8ca299a0b21f6225438198fd1e6e1b347ba87db2dd251a497888a90102389aa6ec95d0bfe23fc8f7845708b65374b4d866d277e3ae48e954dd8bfe604c3f8849329ba139489b99daaf8b32f4ab154e3a1e64b6c981552d9b1e358cc90953f1c2231bcb3794f719f65f62875d61512a2243436087f1092619d4afc8811356a5a6c875921d23ba54b4cc294e29d0b4b54bd68e84a3431fc4249867506325b1cc8a93611d9646844a897c52452391486d9a611bba5814afc8f56a3431fc422191a12e764f8435d965f318d460640a90deb02712e44ab98132302526ca06845b16e64a1422889dd08ae19d4a6b95f712ba17fc4ad8d631b1a428465f96f715de46445bd983f23be4a2467d9439330a2f9490e91c5317a41cc2ff8e790b12163c28a922d265668aac5ecb5f31de608cb859843317a4e944ae58bda516334cc5e92d1293a0e1ca635813a302526c22d8b732bee257422889dd08ae535c22e895720e6256ccc28be5281a5bdc577919116f660fc8ef8bab29c2610c65f918b2cb6320c9429289302631bc7d89293212a2ed4a0a8b5f31de62745e090cea303255cafb84572302257440888fd08a237f450195a3358a4c44b0385431dfe334c67d8d3b15b64a04a4d940d08b62dcc5bd983f23be4f7c5af93d730465c2c942928913ba52fc6b1918b1b1a256c8508cbf317a566c5f298432516628c56d92812936503422d8b7316f660fc8ef93df16be4f5cc11970b250a4a244ee895b197e57dc6c68d6312ba460422b881111fa11446fe8a032b466b1498896070a863bfc66998bd2b362f94c21928b19f63c9c3668fe72dd2428427782fd35865b7496882590452400cb9558a395de6714af0909525325654c5195ab19e6337cc7591e9323a31bcaf98c82b17b33eca0690a12d3a3f14637928d1fe64b428c0c95729ae256c33a95f712ba596c6418adb2502526ca06845b16e62decc1f91df27be2d7c9eb98232e164a14944845113ba115ca5f8d63231636348508cbf2302566cc5e8be5308633ec9459293212a4ecc86d838108ba13bc05880b301aa46ecb8191af02120db481282c126154ece57799c5323a63ac94d94e918de31dc645983b198e33849d95181a9ae256c33a95f712ba17fcb2d8c8315b64a04a4d940d08b62dcc5bd983f23be4f7c5af93d730465c2c942928908a2277422b94bf1ac6462c6c690a1197e117467d8fc518de4a349499095230232fc8c594d712b619d4afb895d0bfe596c641845b16e64a1456d9281293650345bd983f23be4a249ef8b5f27ae608cb858fc518de4a34949909519f6436c22884571ac6363485084ef05fa4fbcbc482c5059609543fc97bb09de5c0c7a296712eda450abddcbe5238a610cb5d98eb25362eacc4e920518ee322cc1d8cc719c233cc98895ab1e9e59d4ac697bb0dae3bfc75d909aa3032bbc7f996bb31d64a6c8c08cbf250a4a04a068b7b307e477c94493d730465c2c9469293212a3fccb5d98eb25362bbc4ae85ff1b1a19d40f38bab2b2e31dc645983b198e338467988fd10224afcad593111e9e59d4ac697bb1dfe53f47f788ad33cd46065f291c5338a31dc645983b198e33849d954e98702256c10d931906660cdca74918125c6381cb67803f235d4ece67995ab1e9e59d4ac697bb274b245c9c58eff1d7652e28a1d3f702125f5ab38c4ef2e0613647a284472eda59c29efc95729ae256c33a95f712ba17fc2288f5b2cb6320ca4d90db08ae33ec22d8b73250a2b6c940940d16f660fc8ef928920e62774a5f8d63231636348508cbf27be566cc5e8be5243a15e449191430cea117427780d5237646d4b8181090ff24c2c812514395de49d48cb970b30864a2c949909511fa20447018c6f2d7663ac94d8eff19a6337c67995ab1e9e59d4ac697bb3076322cadd8c76a7bf535cafb895d08a2115c83989dd27be505277fc95d10223bfaa0ac89929e2152c40888fd0bfe19d495f99bb282a121cad7c83b0d7a1adc85c95aea93711444ee895b2bee25742ff94d70cea2544a4d82dd2846450c4ab867529ae57dc4ae845712a2526cc098c6f12b60b74a07845b16e64a145ae94fb28462bbc7d491df251263bca1c8c8319f627746b1918b1b1a428465f93a52b3662f405f8be50af2530c7d88bab05524a4c5da94e12a1e4254c21989d2d765f44c758c772536322cc1d8cc719c233ccad58f4f2cea5634bdd86d7204e418c48b8fe91e464ecc84b53a58cea535cafb895d0bfe2544a4d981312b60b74a11844308a227749e186f511fa226495f93a5227d450e47e88990a96450cd15549ba936255c4a895f712ba535c2288f5b0cea6434c5e857913ba596c221845708ba13bc05880b3236a4fbcbc49a89235e3fa4a4b8f2332ca1b4caf7908ca93757dc4ae86750bfe535c4ee990d2b364874491845112a23d6c83988fd102222642a590cb1c06526c4a884431ce641042f685eb1da242043f6905ca1034204823549bb58a3c9ca0a951b8d7a20ea701c54b1132110c4ad821b26320ccca7499d11e8a439ca2b871b107564364ab8cbf2316256cafb895d08ae2544b4e8c8308b62dcc9428b5d29f62b6c7d991df25123f1463794bf27be2bbc7de970b251a4a4c84a8cfb1ac6) (q (ReplayFast.packedGroup 6 0x69ce4ad8cbf2be6428416c99a1059e2eac4038bb517925a347238bd51f76407c5ae8b5f34e647fcc52854b16e6611c44c8f770aea1a44a6f9193029259e2c53c493097219d4d6287f13266135c3909320b2c365847525321921a5e3498893209bcb2f9491a97d32d8e2572be9cadb25022bbcbaa8e7d1ca2610c4ae895707d2408c5e084b91b1e33ec6698c6f29ee5f4c6f2937f12b632fc850909517562ed45e498a7214225741f48cfb049a4942c53cd6324a2629c1d182f923d25f14b6d968c9bcb255cbe990e30cea34ec56d8aef2eaa39f494090231ca2610c63794f7358a3524a5f84b91b1e33ec4a88b5f281a5afc7de95bb1bca363c67d824d1ac65f626f2cd632fb237941d19ac12a7e2434b649933102e4daabe9dac50972257433a83192de25f4c9b0973f26a6256c87f938909264dfc3f8991912a23f9c1c09a55318e4c226f2cd8f12b632fc6f2922ca46b257417e92352122255cc1493c71d4548d617e895d246a54549b096c5352e255c19683191342505404483e92a8646ec8f6981d220e0b2c72a823104da395c959523585fa257433a923522f612e4d228245016602c44ad973721e6124c3fc97b109b6255caa199152dfa1f7435f96b8a46b12e44ae8957305250548c58c83246a31bc6a48d8f19f62b6c940867517ca334c9bf895b197e4284be98d3b21c6358cab18e7d16f62dcc2ba90b50b6a598abf9d7f3210e5caa91acc6f246a352417e895d1b1e33ec56d92811f6e19d45f2895116be50347d991df25123ec44ab98291ca202240f983e92c465d04a0a9843220a1b6469d94f721c6358cbec94af2b765b14ccf8e131fa257349eb8f4d1e4a205c1968b731e620144c2291bb1156586c88480dd0a321bd4c989a6531a2136a91ac675246a5cb4d22995b12b55cb691a895d19f619d466989573052505425c8adb25022f948e0937f16e6358c4ad8cbf16f6428473e91df20463e2a91ac2fd12ba254491a917b2e5a02c48799920a46b2544a068b5f12ba19d44ab98292e8212e48718d3b12ba255ca0a8be515b64a047db8fb323be4a246378fb11ca2610ca7b8d491b1e33ec8e08b7327ae358cadd97d8ae830bf44ae96f12e824d4cb4c574192ba0fa417e81f31c7602244a883192e820e04be996f1246a256c9a990ff1c16124cba6973731fa3924b005415849a675cb9553a5a14e3632d39cadb27ae2d74d39998aa6573ac49ab5a73870e69ca6f2cbab218569ce1229a7332420cb46f2522da3d24254c535ac5897239ccd6252d399a64b4ab56c33b066248d29e4c2f927925ab273cc343311d384e0408e1326a95566a139558a5a74b4cac38cdeb17b334c94e929919be4284bb0ccbd23d1561e94795872ec147ee3f891fb2f614716b0a895ab2630fa427c84fb3262588aafbd84f035254d2cd0d5e127c24254cd0549baf42655ab3ecbd317aa5944318967cadbf3f9cb6f8f26ad970b84b6555c985fa5722bb3cc8323165d9a9f0cc83323a6692b9dc081055a553a7abc23d0086099416c821b06fe095acedc4b91e7944de3a9886b10c23b1cd055999b3926662c2acfed0ea6201cc2a568981b65a22a8ccc791916546275cd18b2ecd4efe6f68f249c4f53e4cd153ad9b1a59d2cd9d9b31f4559465ea965117a566ceb249418b3db0a54a9654c392b60b748b994c333d954b6a6280a932b956be1889318b3ef0cd419999f69df725744088efab3c3204444c99bb33c23a7498895aeb3db45cccf68fd6b34b462cc75570fae1e669273fc39b062248a2c53cd3b19a64284c534e7d9cfa3ecabe2c36b2d92397440b9540a4a3358c6c790a525a145b663798e122da5d82b3fd67f2b195b8e4ad8cbf21425b8a98ad1df29c24882a71d26933454edead58d8f276d4d3ecbd956aa64f47a49e9588db11a0db2a29c39b064a60028ccd5a326223f9c9b59199343e5d22742c6731132152c8d052bf87ba0f02b04c89b275d43ae99692daa343581c779982a9c2b117445685c51edd3f768208f26a84312e4a1051fba3f61ad4a795421b026535c1f283252842429c12982551fba1fc470a895725fe468422d90ea9fbb12e4c098325214e09541298fdd12b6604cb0490a7275e226c95f8325214e67bc4ab52bf91fa255cc0996450cea5174aa094d726a64dcc22889dd257d3f767ee8956a57f4afc79358138972604ab2ec95d122e5972c09d81312ad53769889180b027604c24994d70cea53748c598130fe238546a4867508ba358ca5f845708b6468469d96150d82438c486895116be3ed4a7d8e8519a6514ca8a85ff0bf617f49b096a71b1e4144a4b931f065a1b4cad18cfb21c24c9c9a794e326ba4c54a1c8be5010e49446378c832f894c9e48686c12b4658545af94fb08b63ed48ef94e116e64a149448951281a438c69d89dd1ac62b6c8dc953d264e4f5c2778fe726d6608c7178aef1cfe1c849458fa32d92578412697d8a8a7604c3f88e1529ae46847428cd308b62dcc942961516be53ec7da91df2512254433a890d21c61b0469d8d630926352422e90eb1b1e4144a29934f17ca54b440b832d2b464d7487094e3030e021c92890e51756474ccd98cbd019a032c9439263275a54cc67d92d0aa5b4d3c5f28675092664846378fb129c2610ca965453a9ae604c22d87f11c2a46848758e8516e64a14b0a8b5f29f63ed48ef928912a2) (ReplayFast.packedGroup 6 0x358c9d2948aa0fb1adcb0494792e1267ca974c54b11fa19d444c8e9b33f251da9c2c7f905b21bc49c257558eb21b1c3a953ada46a4eb425c975525d24eb483e991f246a5d5425c8923124a19d498c881711fa380a974c54b11fa20447ad92e928d95d5656d92811f6e4eb4122907d323e256cc748aef2eaa39f48ef9289297e0b641678807246a57cc64184b9214232fc6b18923124a352467d8be519a625445af940d10225afc7de970b30864a2c78793ad323e256c4a894e91f893c3e69d90e3178256ecaf0991d334a668484a8cdf1b1a4a6467988cf2b2a56ac95395611a9a356c8b490a331fe603c7c98d591a9634f4ac694bb2a32626c5b98691306a201c22d8ea520f65b44787591fb30641f4c8f9234ab234154d58507da75a604c91a85ff0cea12e497c99cf243a255c7b2907d12b6564491a9813275a17fc25c92f90cea48747ab96c72a76596c71f86930cea204447e9a030a96226448894f11d5e3fb4bd084f110761c6c8da4f57a75a48d4c0985ff09724be433a921d12ae41f44ad90a1197e2f9456d9281339e2dcc5bd8e7d1ca2610c8118f65178252fc67d8cd312a22d7ca0693d72b76578484a92991eae4f8466f8cf32b563d3c740824531d13a06577989b18f23c42ac8c81111fa486cac88fd732f23d6aac8dac528a20b644ab84b9048a25441c39815059e4d6c403945f2b221c147a559798e3651b28cbd28116f639f493a919732f13d5e4ad821b1eae3a04c0a91831022583283ec5ff097219d424988ff0fe263cccc1907d2a7a46e4ba6913512a20dfc38c870709e24d1c7f48fed02b6057cd5b82f92d9e444271fc6f10e0238fab67c7f1092619d4a9e974d2f621c74b6795012d6d4eb6c09923519f62b6c5f28c6f275a34ec40888fd09726b14a289629317624946b199d91fce4cfcc9c844311323ce4cef8f5b1e9643ec436886f242217c49dd593992b6428465f8c8321c6255c6a4928119a625445af940d1f663944811956330864a4c6c696bb212a0fa446798eb2532337caca8cf3254e56acab08d4d1ab645a485198ff301e3e4c6ac8d4b1a7a5634a5d985118ee52bcadd96bf27ae64e48d18b731e9a671ac5dc4b9246a4eb44088c6f0bfe33ec33a8be525f2673c90e869320fa62ec44c99df29e23fc47a558bb92b62b6c9408b7316f639f48118e51308653dc4ab88fd0bfe486c25c8675261e438c69d8d4919a625445af940d27ae56ec63b955b343a62f4aca92a7302a614496994bb2b565634ab08d3d1a9a352c6ad8d5922e2428cc7f980f1ac63e4a99fdac528a23f9c25c867509261fc49bf953d2f623d2cb4d870311565d2283ec4b911fa20442ff87f10d82477488591b9356a41f29d6cbc112ae31bcc0992350bfe33ec56d92810cea2f9466993ad218a12e4a5f998316e6256c65f8d6316f6428473e8e512046610ca7b909525324cfcc5d933f275a660c4ad90a119a632fc5f28adb250248d48628b7316f639f48118c6f1ca2610ca7b90952532358cd6284b908862f044ab981319f647ac641918b2d7663ac66f8cf32b563d3cbf9895b2142334c8c58cbf31d6337c67995ab05fa248c4928d6318de0e04d3090db1b1a5b0cb3a86f52b1a2eaca5d8bb530a22f2463b968d17aa594488791151fda13d43fe889921aa4f02bf9cb5d2fe64f5c6c696752b1a52ecc2892e118ed62ee5779275232e2f24be88c7723d2337c67995ab1e9e3c44b2d98512a0652ecac696751b1a0c644618edd33de0db444d99f91e46121ca2b990b2d821b34d28836a9e23358c4ad8cfb34c2596c6c698511e214cfe9d6998312b642846698cbf17ca2b6c9409235218a2dcc5bd8e7d204631bc728984329ee425494c8d63358a52fc25c8bc112ae35242ff8cfb0cea4be499f86933176596c641918b2d7663ac66f8cf32b563d3c953963d246a17fcb2d84b9267e1a4c33a91d525f254eccc1895b30260bf427985032aaa4fbc8da86f5218e3fa43fb87ed1fda3b74aeb563d95de49d48cb8bc92fa231dcc2894bb2b1a3e94b3a8d4d1b1a58f4d3092cf17562d749658fbb33fe668aaebc75d2bad605617c99971d026052bf9c443302619d418c88d933de5fccd3e95d0a75b2f044ab8c6f302648d42ff8cfb15b64a0433a8be519a625445af940d07023ecc7289023308653dc6b1965b305e320c8c590732d765acc9d68923323e256c65f90a134c263ac94c8d8d19be33ccad58f4f2cea5634a5d983b191631dcadd96bf27ae0bf45b996c3291e22ac37a85ab17562ed45e4968d17aa59f488a932ea75b462c5f28adb25023ecc8118c6f1ca2610ca7b8c832d765acc6b189570bfe334cce78b7327ae56ec63b98bd191660ec96995ab1e9e4eb42ff84b90cea487447f87f131e647bc89a9a3f1e454eb64ad94bb34c256349d6591f924641cc25c85ff0cea124c47f87f12d36647cb81948f1156145c2dc90bf321538ee1f68e3aa65f10fc9975555ae6e3974aaa92bb115a13d424391c320214cbe2899210a3d70e8c1268e5cad870b14b61836cb3b30e8c1269ac133b1433612690ccafe70bf422183190cea5444bf984d71dba121c8f5932f1e4548d691a895d21226a14853523595b648d457797551cfa52fc25c895d1b1e33ec9408be519a635244ab8bc11ca2408cc2197d3048a379469d90e31ac669ccbe9824509724dfc4a898a5314d))) (q (ReplayFast.packedGroup 6 0x2bbca0699cf16e663bcadd8c7730a252ecac68d3d1a9635648b890a32086603c6b18f92af170cbcbc5597fa8723dbaa07d11d12b63dbc16e942315de428465f8be518de2d7ca7d8fb7275a17fc7da91df25123ec467d8951281a35244ab8cd3281e65fc6418d8d23164a4c7288d63212a610c94c98ed19be33ccad58f4f255a5634a5d985118ee56ecc7799cf16e5447625c93ad223a47bc36088112c026ad469d8be518de2d7ca7d8fb70bfe3ed48ef92891f623944c2194f711fa442c48a891112ae486c8718cfb12a250346a48f6f25f24524aae901d12d21ff46b195351b1a4b94bec92f52b762dccc778aef03e6022405182fd0cea124ccda93bf053e5314a8097b8aa6b1b049d688111ede6964a1095671fda687cd58511da8723dbab00c4b91ede4eb42ff88fd2c024474cac95351ac6462c5f28c6f16be53ec7db8fb523be4a247d88e51308653dc64196bb2d664b946c691ef19f62544a068d4919a64be497a8b732f4e56ec63b98bd30a24b4cad58f4f255a56346778cdb198e68fc65e5535b2a233a4a05979d2a6a1e04a0485492c6168fe88e9959275a17fc47e88112216245448887872aba40747b782dd275a44749728951070217fcc0996172f2a6a347f69a3f292d5806a1c8f6eaf4f25441c08b5f2f4d65fe4ad9a6112a1503e4ad940f098a65fabd3d8ef15de5e9ca11511d92a20e044ab93ad1ede0fa4afc9a59223a620c722922921b64d4c1d0934126ba51041e097b52c0239e297ad33b23094efe04480df00a2028c17e80dca81f256c4a8995105ba37b4a0793bf2812665c34892f4b1db31bc641918b31d951ee76082f9049a3b34a3d56ad8c7a4cecb4d57a7ac2e5e9a9d6d3ad12ba3dbc4ab96ad2c2a152c44c895b20a20b74a9695bf015a02a416190f326c2674cb0990d10d8a48d490156ad92ba255c1f48319247a5ab41b6549da30e5354a2f590598ee61429d6c95d275a255c82899052ea548f64ae93532de138c60518e30a003117422d9000b2871c243889ab0a75b25449d68f6f328625729d6c95d12a24eb491e895b214232fc5af94fb1f6e363c7b78be519a631bc4ab8bab254a4a247d88cfb2dee414457795bf1f5202b405494e121e6610ca4e5917870a645a91ec95d12a248f4ca18f6ea47b4eb448690e31a7635245af94fb1f6e25446c7895d1ede2f9463786c119f650e4641918b12ae0fa48289421247a1bd48c38d63336e0bf417d8aef1f52477ca3c9289102e0cb47d895a332de667494982e5197a56bc669956319ce57dc1499354a47b41444ae83e9287233ec360890d247a41444ae943926a6094c96d94cf1fa24d74043942f102e0d9c87287f11e8a1b0448695a32f7246547f394831d663aa4ca08f0d100e65528cac6c1232a3fb44039a8d1e1a0324a85523da30e201c17e8fed247a205c19695a332de66747f392dd09224ed4bdc523d96be2bbc7d490e31a76358ca3c55af96be53ec6c7895d295e4c54bec5479a316320c6378b5f29f63edc8ef92891f624a4c6c7895d246e52bca7098432fb16afe9ed88ad32514e46a4180871e194f6e360890d2d925f149ed93909f6b673c7da53ad92ba255c4a896f126a6391291ac28f2b715a567d4982331de5a545b94f6f9ede256ccc192351ede256c47f87f1275a1b04bbe53ada46a3dbc4ad88ff092617fc33a98f329ce39ac93c969b347d3dbe91a8f6f275a121ccdd5665acca6afa9d6d2351ede43149d6867528f23dbcd629235275a56bc73f839b1cba48f437a99f92a063c8c7f488fd0d6e152c7f18f96a8f34ba447e854b28f25904b318f6502c652844ab5479913215e42bd94769edf3dbc2438f2b12a212e49d6839b246a17fc33a93ef0a2647fc73f88fd28f212e41cd86f504aa57141b9990b11361af43ac99f2a8f35b246fe4f1b9e365d4a7b7d3ad12ae043c1f78951281a42841cd92350bfe33ec33a8adb17ca6b1447e8f6f1cfe47fc6379479275a0e6c91a8f6f12a247fc6378e7f12ae23f4d62810f281a428425c85ff19f619d456d8be50dea0934a388cfb275a254491a8e7f1a764284669824d23162f9456d8b5f1f664a048118e5130860e6c8ff8c6f29ee320cb5d96b32532565437a8d6311fa6b144ab940d097217fc33a881920fa3634c40948f0b7a4cfc12686f508b65d5408783ef07360bf4b4b81f30da6490cc8d99711e4e014479a9688a67f5afcadd8c7730a24b4cad5956124c2563499f94baa8e349e4c408d8d11b258249d7945d070a0dec7f397f126a267cc3fc86c50d7a51c4c855479b36e0dbc40896c9214e0e146c6947924f262049a89474a8f31adca3c86f11fce67cac40cd3b19a6462c5af8fb32502408c728984329ee320cb5d96b3253256546b18b732d364f5c65f95bb31d631dc66f985119e652ecc404f6f92a2255c5f28adb25022d7c7d98e5130864eb408783ef20462f04a0690a1297e12e41cd92350bfe33ec33a8cd32382676c5b9915b1ede67acc0a93d72d12320cadd8aef23164a4cc8e989b2d6631e4716929925a656ac7a793a5275a255c1f792350bfe12e433a91c133b66054087839b19f6334c122825504a6668c8b1958d1f4a522c73f93aca917358ca458d8d064a4ebc97e8fd320e24b6a9d2d3a51cfe4eb29d2cd3b274a5584a298d8d1ac65294a4588172b1a629ca5d53a599a6668c8b1958d1f4a) (q (ReplayFast.packedGroup 6 0x5bbc40888fd12ae0fbc2ff926106520c9c1a78ecd2a5a4a44d4695fd2ee20d9c96d8087053a4bdc157988f1eea498ca699607305618d4d1b5261a75a51ec67d96ef1a76595c4ad90a119a632fc4a8939d073647fc7b794392316320c5f28c6f16be53ec7db82dd28462bbc7d491df25123ec49499095253256546b18923124a503440888fd12ae0fbc1b9909d11361bd4bc7954117562ed4a70984331da337c67995ab2ac249847b78957273a1bd49d6881111fa50849a994cf3496621c931884b10824f24bae866f0ebe4a7a930cd8d24c25634a5d985118ee430cc778b730d22116c45590fb1bd63d1cc2a91151fce1234832547b9ede595c4ad82dd273a51ecced915b09724eb42ff92f91ede4e744a8965712b651ec83989572dee2bbc1cd91ff18de358c5af94fb1f6a477c8508cbf2dde34eca06881111fa043c5f28cd306e6427444d838506f61bd4bc7954119f65384c2198ed19be33ccad595612d2a212c420886f2eba407433b9691261d5a564ad90a1197e2f945af94fb1f6e3ed48ef92891f62320c8c59293212a4a6469d8cfb2b2a5a54b039ab124c61b14ce78cfb12a2256c16e8b5f17ca2dcc9a89a9531de480c902807518ee4b6cc289a4b297636347df515b864a3b34d019a8d10ba215c80859dba73a255c9d699db20014c3e9d688fd12ae4e7408783ef073617fc987900122b65284cf58ff933323d1c04092f1044e68cc403977128be143475596fcacaf4eb4b2b86752d363c6c82b91ef2c053c6e7b793ad12ae4e74b2b839b0d825bbc40888fd2d361a4482b903b0afe534478d9a590652678c42391ef34de68ecb564f1b92a20e6cb4d90570afe534440885ff06e6226cc9a9ab123de211cb5693d933c63cac78d53c990962104bd09010acaf25447b786c12dde4eb440888fd12ae4e741f7839b0bfe442c423885d10ae20ccd58854311360dccb2b8329064e0d3cae193c91e52115ca39880720215bbe4a88e7f273967beaec82dd062267bc7f0818532dd4e769d68f6f273a5bbca4a82e1048a02b40549a89298e256caf982cf100e604c7bec8111fae1c3c37e8feca98f3dbc9ce96ef292a02b40549a892c295bbe7b7939d12a20e1cb779921298e5252b77d39d1ede5bbc2629494addf4eb4b77881111fa1b04ad18f7d0cea43e4b4d4f7da73a3dbc9d68951048a5bbc40886c1356a23f4ad18cfb1a76438c5af94fb281a3df46a485ff17ca334c7da92f92216477ca708911122a5b2cc21914915de55744b4910d2a6a3dbc9ce8245286d54d68f7901d0ffa54d46c692e52e2e4bd46b18b7331de56eccd08cbd0f063dd487d920eaddf4e747b78951070e5bbaca8c2f330594e7625c939d12b64eb4ca88f6f20865bdc577919121c6462c64190a1197e358c3398c6f1a9217fc5f28cd31f962dcc5bd97e52ac64e744ad90a119a632fc821918b19062f9463789571ede5bdc57791911f6e654433993ad0bfe3f2c5b98b7b2fca50a49448fb12526425494c881129860aa41578f7534fe358c67d95491b1a2eac5da94e1308663b466f8cf32b563d3cb3a958d2976614463b968d17822f22ab1cd3b19f6604cab1907311fa20442a59607113253c4873844312b60b748b98fd70d8a4894437886d2f1e530c1578f750ce617fcc0d8fc72e861d7c26985f1288a6302ab1cd8d2ac54a7e47e85ff1c3260ac88a883b12461c24aae4f758d9a1d647ba540fb0b6580aaa4c95b05ba0c641e5957133de0614167999d25f608541479548a08750e47b7539db2a222643609952b36b19cc24987f1336a4e72cbfc6cd34a165466378f6f17ca334c4a88b5f281a53ec7db8d6321c66544cbf895b05ba38c4a1c8aef1f52477c9448fb1208663bc5b99057281e131494f540fa81e3dbccbf895b287238c45778b5f19a62f944a8940d275a358c87199511f5253ec8ef8c6f1f6e4a247d8904331de2dcc22d86911a9234ec67d90a1197e320c8c59293212a4a64aca92a71022248c49285ff17823944ab198431b1a63b44678cdf19e656acab08d4d1ab645a485198ff301e3e4c6ac8d4b1a7a5634a5d985118ee2eac5da8bc92d1a2f4c5ea8629293641ec2dc98f0a53f580cd4695fd30b5410e6a48d3b19f6256c8508cbf2872320c8c59293212a4a64aca92a718de608cb85984331da337c67995ab2ac235346ad9169214663fcc078f931ab2352c69e958d2976614463b8bab218565fe9d6995110221b0447e95a332fe43e645591ef102217fc33a84930fe249e4c7899b5225a16e4a6c597fa75a503c33a969ab2a333ec5af94fb1f6e2544a068c6f12ae3dbc5f28cd332a20e04b2d90db1906462c5d592a525123ec4949997f275a503c8f790f9275a503c8f786c111fa410c7b793ad281e254486d838105ba38c48db86f5253d65fe4ad8cbf21420b747189095253246dc57786f51f522ed4a70984331da337c67995ab1e9e3c4463b90c331de2dcc455997f2cfa5a345e08bc8a1f343e482b9602a08717fc33a87f12d365df493c597f9e625dc4c8d911d8db268ca94fc951070223f42ff867509261fc4b0b8e53253e5a6cbca84cf351a3902a07d0e31a92503c69d8cfb223a256c8508cd332fe32fc5f28b5f29f64eb42ff8fb512a23944c2198ed19be33ccad595611a9a356c6378fb723be4a247d8918b19064a4c84a92992b2a4a9c7b782dd2846) (ReplayFast.packedGroup 6 0x2b6c7d991df251231bca5f997f016a2bbc7de970b251a02dc0db8ff71e2233eccf08d8d097242849f48cd306ce6ae46b18e1f252a32fca6592d0b37f4ad4b60946d1e96534c9888a031e6e66fc97897113419448e7e28245224565fed188f112cae25444ab9985358a604c25c997f16be595c4a88957330a2b6c7d98bab176a3fdcd629a311e2251447f3907311fa604c67d99e11b1a12e49f488170dea0d9c7f68d63100e6a343fe925905a60b6ca368f4b2256534c9888895111e111c79b96072f7e5484bec9a3525e23884577597f858a416ca368f4b29a665fcb644ff79c465a72788d65712a2255ccc298130cea12e4d1885ff27d245dc4e3831b063a4b148398f110ca63fdc4a881e70dea095496d93f7010e574c0e38f45039a5c0c28a851734ae5c0c28b85150eba1d648be990ab4af3fb44039a8d24b20b4c1378e0934ae0a7c2238753346a228c8be93469fef0b14163935b1cba201c17982fb05b6404499c86d91fee60b4d0681c9066e47ca788cb5f2cae25444ab998515b63ecc8bb8bab176a4fa4d1884b930263f145e08bc9358a4b14a5f918b190653ec7db91df251231bca70928d2526271c67d90a10bfe334c788965712ae45dc9f49a311f8a19d4839831d0bfe1bd496d95d31e8a5874d3391729e230b149ad905b100e0bf4808946d15de532cb5f86cd203e5aec793956b2d6662e494c8c7730a24b4cad58f4f1e224b9e47f9918b3c32544d1893e92cae0cbc19683b72b4a67849738956b3c368c4b2b93e9065e0cb4ad29325063250841db89510972255c0f39073358a071ca2881cd03923f9ccf08807351a493c96d808721ca09bc78659e19fda1bd480a99e11e963cfc44a888f0e06655ad18d3e92cae25741978319065a255c0c09a3121ea4b9c4a895bf238968c64ae895707d2595c0c093e90632508440b9a31264a441cbf484b934a6595c0c093e906320fa4bf4854b102e39a47ac8e17279d68c64ae895707d2595c0c093e90632508440b895109724c9488397e91cd2694e4ad84930cea6b143f886c134a65c0cc99953d2f72648c7f390fb26d61c0c77587db0ea6225445494689cd3595c0f3818127d20cbc19695a5038e072472c831907d25fa49929421102e0f14d628e6907d2201c9279a3125b539a6cf086f51fda6acc97959e1858a0bec17999b712cd4fbe37a8fecafb34c44a5f8c8323162d7ca7d8fb715b63ecc8ef928918de5c2c946929312a250348718d3b1a92581c97985492e922eac45594ab16e63ffcacb97d8a5e74c449798fe6a01f5c247f653e9a7d2403c2ff93ef2b62256a9f7d3ef048a595c16c92b52b363f129f7d3ef27d2403c47e99e125d239a470b53efacae4fbcccd998512ad666e9f4900f12b6666cba553efa7d2226480788fd0bfe152c33999e11022584c35b93ef2a7e403c7b78956a7df67e497494f3090e4fbc9958622a2470b649ecd2b52b35403eb2b951312ad527644d8372a7d325447dc93e9102223f44a899e12cae255ca9f8f6f015e4c5ccc2817f02fa256c96d86c123de0b1c3fc949d343e1bccc97900f27b21ddcbc8549d858e1fe4cf088fd1022256c36095a3293a12448918eb520c93dbe40888fd09726784d6294511ede687caa08f4b21f61be49f7992e9edf6784d6294511ede19d4839881111fa17fcb2b84b91bfa686440387fd0fee544412a825327ee4964abe91892a46498c2659607228221c4ba18ed720a9686680c97f114064662c9dc6f5058961ae129986aa7d3595ca898956a64b388cc264dfdb5666b146fe94512649655ea34946ab3c367844ad890d32ae595c8bb93e90cba1964321895732762044d0c89510a9622649de91e0a7d3255ccf0895b121a64ec2ff881122164fa4b2b895732ae45dcd0c53e992a219cc2a593e91d36211484599eeb3c36784b2b895732ae1974321998524d96786b2b895728de257447e85ff32ae45dcb8b94c5330a4f0c4a895030dea19cc2a5977133c1655e25c965712ae6194d4099572cae19d48bb905b2876254444c84432632135c82284870d6e62c2d40c95b2e9663ccbd694d0b2af255cb2b946f30ca23f42ff92c503ce19d48bb86f5048a655c4a89a8124da152c44c84430cba53c4865963f3406244448a90d32942604c90382cb0ff24e147b084d6b2af0914129825527ee1bd4c3296fb25b643947a28ecb2c3a5c248b9c82b105a67cad0cd2e7343250eacf7c8ff23de58e47915207900e0bf4aee901d1fd94bee4ad821525f60a3c9034f6facae079c8009812b2db53cc9bf593bb0ca595a9cec6cd20214eb647f95b50926539a7a9c1f51ea5595eb2b854b0ce64eb440888fd273a17fcc9d8e9b32da3dbc9d68957273a595ccf782dd22e6655c339854b32763a6c40888fd2e1e3f5cb0386b7108e212c426884121163c8c74e9a5f1d7a606a74ed9e31d3a66eacb6c95b23de4fa4426908b32da3c8acf7c54b102223f4b0a999b27d267bc9015957a8723dba901c84733c564eeb2b88990a9619cc9d6881111fa4e741cd89570bfe3dbcc9d892512466974b0a8fd72c0e256c36286b7109a45cc71882dd2406422c15392f70556580c7e594a121823d940f181f508ba655c8789a8d1d9a0dcac9dc5ff327615d4a3d84b9275e4d9409594a0a8f72044d0188471cfe677ab2bc4b92cae256ca3d8f6f275a25449ce82dd2846)))) (q (q (ReplayFast.packedGroup 6 0x3b349e152d7b5022bbc8c88fb725ae5034b2b939f16e62decc1f91df2512462ca108d3b0dae320c871895b05ba32fc74d92d523e2358c4568b5f2d4663bc63798232e164a34949909530a2508474d895b065a0cbc94858519b1a33eca4282c717ca3b34c218d492b7663b463b985133b95086b2b9a811002256c74d89571e02604ca10845729ae12e44ae8eff271623f4d1698ac9e03200437a9ab30dae205c96a8fed1e0222a43ad8759276a1bd47f6875b3566094c12a8817065e4d4c879935d1cf63d1ccaa95dd3446144497953b592ba17fc47e891729a6473424e93b51246655488a8f1d2bce50f296bc95b05ba3a6c96b92e906360c749ae82c6a5d34b5c4a88e9b2cae4ba48f8d5031132152c36b881725aa47c44ad832d065e4a428f8c95d1dfe677c41f91f0a5af3a6c12a99f71d36255cb2b92e912a22264400854b0dea19cc40b8fed25ae256c1979353299d4b5e4ae8efb1fae4b5c3bd906ca5d350844ae895120c64ba274dc9571d36530ca9f86c12cae5f8448688010dae4bfc3b889171022664ccd791993566687cc9752ffacae1b5c4ae942125aa535412a825325fd67b696c971ca98754fcb2b86d72986595ccf689171d366a0437a93372cae6a0440086f50dae4e7ccf688fd12b63a6c4ab942109724d4c96a93591fda48a4d3694430eb25e3cd4d8f6520f2533a99bda031246664c25c965710026acc36b8917266e604ca6b839b2716667299bdab320e6204447e8fed1e021d6c88a92f3266e3a949da868f3295530ea6a92d5213a604acc9d6570dae6974d2a981325a96676a4e9a2ab3db54fc4ae89572842595c36b92d529aa4d4c7085201924a1a4c90e52d59002404274dd6571d365f8496a98b09d372544339854b1d362264b2b920112ae5524cf65201b3f23bfacf6c95b12a219cc2a58e9b2cae67b44a886730a963a6c44c89572cae674ca1096130d6e5a9c8a0936f24021bd41268801356666747f65201a4020dac1d19992b3db257477f88111e5a67b4a615993b326200436b8a0d0e9d6676802870d20d1417e4008754b503595cb7b98e4acc33fb4b308756b4c71d7c88a92f3091a3e7acfbd9f7235d4fa68319278a74f4e9ca9556218dea5cdad11c9051212688a9d3c95108824e9a74bce9723c558a6ac59aa29ee72dcc7b9989b17a62f54b2897db0c6258a2858d0b10a4a5882aedd5db12b9595eb2b93e934c66a0482f8311064a25741938329102e3f5c360895b333a4b6c9618956a0bf255c9f49a6306226a042a58673064a257447e839b102e595c7eb8899358a110cb0386bd3312528c82f965727d2205cd318311064a2574d40839b12ae19cc44c9ac51fae1af4221998929461adc47e81631c2e3b6282fd0cb20be17dc7935a81a7d2698c192895d06220c9c1cd88172cae2544d4081cb330a256c36089572e4600ec12a93032b86190cb4d96c9028a61e2ae1c95d1e520954ae196c92e396616b2b9a8112a266144ab5a81b502595c9f49a6309724764329895703ce40041f795ed358a3fdc33a832512ba0c44194834f27dd6a069f49a63064a6a044ae53efa7de3bb43fc82af28da3dd4a6951d9a7d2698c18896572bda0ca425c832512ba17fc47e881723b2255c0f39001358a3fdc33a85ff11fa215c42e93ef28a240443fc9709100e51b4c9d9748b4c7698cd188f1112b6595cb0b93e9102e57c4d2c91fd2c2a23fc36089510972255c98b817d287241cc057817f25b60b1c96e95a33026657440393ad0eee53ec33786770c6e526c7529181292e6afaa7dda311e22256cb2b96172be24fa4d2c91fd11fe205c36095a334c658544a88957262e05f40bf92db287202bc16392dd32ba201c9d68777302653ec329969b283e415c4559a7aa9f768c4788895b2cae585caf893e934b247f447f88170d82568cd3196153246254425c8957262e05f40bf92db287202bc16392dd32ba201c9d6877705f641cc8f782e516be53ec7db8aef1f52477c9448c6f1ca24a34a068d8d19f632f42ff8cd32aba5c145b98d63336e63bcbb29a20a75b256cb0a99592f225fb4321969b09166afc82b9496b4c7595cb0b8f1112b647f4b0a8951015e61acd31972312ad47f6d188f1123fa540c4ad88ff0bfe4eb43bb99b4a3fb595cb0b93e90636271c057895112ae5c8c01d825523fa55a40a1836eac2f585c7889a310972256c249867531e61fc4b8193432f725ec4a688eb329b9585e788895b330668c4788895b12a2585c25c93e9138e124c33a88ff0bfe205cb2b98f30fe25d3494a953d1ebe06d4ae393f91ca6642ca688f372df23adc9788ef92dfe41ec4ab9427303d5f063a78ef52f813c46d1885ff27d2205cb2b8f11257623f4c098f5b290a4e6437a97711d093d6e7fb854b11fa12e47ad8fd7358a2264b0394f108863d2ca288fe710da21bc37c94451fd946d621e982aa5774fa4b2b831b063a4aec4ab92c325b6667295dd3e9063a271cb2b91771e2219ccd1885ff102e604c4ab92c52a064fbc95d87f91e8a121c8da95d325b60b149ad880720221b3436990fb1e464cc49f253ef897241cc2ff82c72b926a349f792db2bba1d6c3ae87592ba645f47a2990aa7df0b1cd4693ee9e23595c891965734623c4447e895112ae66140f384b927d2205cd62997f036e06f4acd88071c7666fc5af94fb1f6e595c4a88957330a) (q (ReplayFast.packedGroup 6 0x12e484789571fbe438c69d8d491ac6093465f8c6f15b64a045f2988b339e5f7c2ba85fd2d4e2d7c7d98e512046610ca7b909520661adc797931f0daa6894197972b32564c448379ab1284e24644898895111e5fa4a349a12b44b0dacce99a6b344a4d14b768e1b106140ce6698df12cae42841f48b712e764f5ca8795bb23d233ec9db565585a661729bbcfa1058e0b6cc2e5381878a0f74883585dab5261744b35933849a3e84c999380a3b358ac7aa912ea70346b412692bf21e24e044b399d185b659b60e6966cb57f6afc4a983a312ae09344aa94fb210e67448ec93772d92205c19699252b4a5504d62965528da534ace8c95329f60e8c12689590cea6b142ff965b06d64be490096c9102e0ecca7899912a8268ac87d843f28da67443f686c52b214afe1e292beb57f256c847895712a60e8c126895529f6421cd5f91ad26ee0dbcb648817065a6494ad29ac52cae541cb2a946d26d64c44bf49ab107ba1adc81997232b816afe4a9895729f6256c84783a3049a25544ac9ac52d920dac40b9180a0672544c58848720654606d6083e928da5fa49b554fb897612e4a15556fb45655bc45696c8ac5b58b44a859f18972604cbbf526b897651b2a56d4ad12a164fe966993ea1df43bc93599f0b1bf4284c6f58f7a1424a6a764cec931ed4eb6cbe97f09f33438c6a496eb1ab64a6cac795951f4a3e62caec95b2bf24d0ac54d8a920214c5eca98b5ea6af59448ab4fdd8ba6151c2ba99aaa83b52fc5778adb176a3ea49f14f999f3234f4a0e5345915a0e8c9a25933865a0cbcad2993aa66b254444c8443266a64cc82293110d7a3f7483d598d9022254444c8443266a1364c99904526221af487d8547208266349ab51fd8bee3c42a0ecd4921c65072af8c7fb0f824154aa25857a1f621fcc2b4f6d95b62bbccc5901eabf757ec7b64f5387423d4ab0bc4b90cf65f1ac2bd85721f55ede4ad97b7052a5142788c51334215756aea95a52d3968462289a10b4631bd416254e3a9c659fac9dc24d0589513611e805701725132a28c2d9059d4fbe9c78f26a003336c8c59802afeb256c65f90a12fe947661d1831906d5469e66d91a6b0f309349dc541b8606506ab4dd2a51f6d570e3f8848f0a225dba905c6c51e8a1e549055303816a0c0c162572385ea0b4c1685985893a420a76cc30323760b1270bcadb1c2d521e5b8895315b62d7c9eb9486a64f4a6465e93272841662e56d998aa963502ca58538b9a924e2ad64cc6f1906462cc1d8d5510ea355aa43d817290e6b2270bcaef297e5e6aaccd8eb276d477649191dcaa3354646635a079e4e681c24e84bb2b3240dac37cde931b71fc421f901931b61bd4a534ffb92a622ac7fd986ea893254c4559448a9635e74a87568792a6154cb4359939a7a60fccc992af31fe52c493e59538d822264ca95ac995b66b22ca5cd3b284167dec0b94871f754f1669f983f21c63e949e25199ab1e34f4c1f9993233267dacced0f130a60dca99bccc729853a5674a84dea333438c6ad4eb999063ae2b8dd71b12a5664e8719560a5ff1444b81553f848a3dfac06d58f3386502cc0692caa15b1b5c4558453323642b437a9492a9874284c2859cda5026732954d5ab1e9e3e94c2f92af1ab64aa4c7f506da8525382bd2cd5b1a7a352cab097a4a5d332f4c7653f390024fcaaf3cc8318de5aecc829a22a2ff25640be9672b16f62dc8bf5a2398ee62f496994209cf7201ca6251a7add6356c8b4929b2b1e565469e8fa51a96469a9dad4ab2d1968b61e491069ef33de4793554baa963eca9c5d6eb21c64b5aabdc39506e960eec8e8c77317a322caca983b254e4b4cabd54d7a3164a3a74bce911d2d4b5e95392d6b3bb3d147655a819ac66a02c28d29b31be5082aa5d4912a953ea67d4949124c95fd694c98eb2b2a4f4c95395ab2fe94ede94c93d32b2a4eda96bd8891ab64b5cc7f58a184a64d4cc5051f1a5564f12cfbd2af33ed3b3622892d4aaf76224ad5957b31fd4b5e8b48e08aaf755ec70451b7a4fa63faca1cd3d30e56556641918b25253c069e99421ab2a56acd40d2a72dd64f169578d5b33ef63fc954d16924f9424e67790929f4b3e94954583f9f4a353aab0d561255161ceab08d4e9bdb338467a529d99be4a72944ccdf19e93ede7db9288a50b4a1494452af9b1a4aba93fcd8d24fd49f66c6927cb113363c9574e099b1e49f2ccccf45238d50b6a168952b0ab4fd4c2a554faa9e6662bfec8172ff9381e7038e08a43348644ad59898ce6662297ad2f512b137766ee9888acdf5454b3755c793ae571abccc3252f3158461bf96109ea70fb47a95201a4022562c04d80912b15edebdb895aacc71a14b315343a686256ad4cce61353137c66f88decaf935f244ac4e338d2238ca933cfbd24cd52ae7de94aaa93f527c9f04fbd9f663ef2745ce8b30e63c9a932d265307d546e988951b1e4d641663799049d37595c74d99f7278a50e4d4053c5863225742ff95b2b50367dcb2b9a8112ba17fcad953f3a7e64f12c04c66f30116a06b2b9a8133ee3a6c4ab832d065e0c949ae98132842205c48686c12b461b5c40086f51e021d347f688a90ebe1d6c7f38fd909221274bdc99550fde3c74ca15421a7866392979c75f25e567decfb9421049a50dacfbc95b05ba3a6c198831b33ee09548db542192b63a6ca1092d73026) (ReplayFast.packedGroup 6 0x4f2c87f9769064a116c7f393f12d5212ec7f38959064a116c456904b34da0dccabe82c32fe267ccd25902f13ae1af409693c121f6472479898611ff23c32b54c75327ba1b64b6e96a9054e0b3cc29957d293a692c931960f109620da9f8c9592ed240240f59282ae9f0dacbb493cb0792614c169974ea50766741699282a03f1fe4ae44fdb92b61fc47ed53cb878a0f64827545b92b248a486d943b029a052412a9009016e5f5ac36c959318625544a9895730da52d4a15952709766644a37945ab0db255c4a9895931862554c36946f12aa6afc4a989592796255ca5a9527285612ecace98c330da63546a4918b19062f9c6378adb25022dccaa591df1f6e3ec49498aef331652fc83a970b30865aecb5980b9016e43cc69d88fd1022438c6b18bab17822f2480f8e4718ee6414ac38cfb27e2254c56d928116e6552c577998b297e41d45e4901f1c8e64146639317197e1fc4cc653f1a34e418cb309a1f325e550437d86f927e141064a88e731cde52e444c9040a8b7256c24987f12bf2571c26b53f1a1f651aaacec7591fce43ecace56618dae20040f396612eba04249f851a7b1be56ac66990a1234d4c5e4a9940d15b64a045b9954b15de662ca5f90751792407c7239905190631bc6638cc9197e4c5c7b958d5817202dc879895303ce0e6ca5096271bfe50c471b8f87079201748b398d5024e0484a2d932d2af961b64ac81e712b6124c3f895f911fe3f2487d986d296553ce21f8f10b2bb256c249995ca06743fcc8c58c3b1865bc44ab58c3b1866afc9cf9032ad7b22ac36b991b20ae586ca328f272d7a3dd4409931f0f5a1e94b5394f327355af645586d7323651949888f272a8a1eac7ba503392aa40ccb5e86f30de25a9c917867512ae384440b97c30a9221ccb0397e9284e41ec76285512b423e7abe1d8c312aa254cd5f96bd141a1bd4819922f30265f0c196832f102e1bd4c229590af876b14be155919ce25c9c25c946d0d1e1a4c3fb86ff0fda1be4ac857c38dae3c9cbe18f752f8a1eacd0d57c3a6223c9cd5d97c4ad7b255c7089abf12a6255481998c3245e255cbfa88730a92205cb0390ff2d7961ee25c987aafeb604c36b97f50ebe417abfad813358a3c9c80287af1ee948be9178956a697254c56d928116e6552c5d58bb4b187630cb788956b1872b6c94089552066595cce691df1f6e6afc4a9961b16e2334c8c58c8318de34ec8488d491156438c6b198c3197e53849a5928d0dea1bc494984b919f65a9c84a97bd2fea5f0cb5d998b1fe66b14348965912ae2e1c94b960f0b4e618a9a5c95520666afc56d9657339a4a048ef98c329c232fc8488d6321c6352469d8fb719a6462c6418c6f2696630cd5f903312aa595c8488d6321c6352469d91fb016a0bf4b5587f905955aae4a9869108b62554455867520325aac9bb85492c8e511c87f8655228147eeb2b895311566b147d38cbf15b64a04ce691df1f6e2dc4669918b190631bccc592472e164a3494990951fe65aec67d97f4a6972f947d89293212a610cb5d8cfb2fe9435e5d5989cb1872554819965712a6415cb0d867509261fc4c6186f1292e5a9ca7990d7228a5ec43819ac526964c82c61c9552066595cd5f89533186255433a84932cae254c82b91fb0d821fc445591ad2d55630e33a849320ae47ec48686c10fe222acb0d84b92d565ef440995a2a697205c9a55377ad7a255ab55c67509726b14ba49a0b2fe146b648695a32c1e255a819d033063249269248956a06725645f39abf2316320c6378adb250240cc65f8d6317564a94b1d89572d365c2c7d8984325265aec84a91ad273e254ca1580b701720fa4af251ada45e438c6a48d3b2316334c67d97f4a2b3334c8509158ac772b6c5da941d27966732819c959357e358c4ab9655273e254ca1580b701720fa4af25655a316320c5f38c6f15b64a04ca98b5f1f66477c7db8fb125266244a5f8aef1f7a5c2cc2196bb2d6625644aa87f1092634eca89909120a20cb46a499252b4a438c5b89a4f203610fc5e0941919f660ead5fc955357e5954819963b12aa59548199657235a254a91cceb724715956b2a895707d25aaab2adabf0d8225544869655206663cc33a89570fe2124c9bb84b92f62630c4aa9abf09261fc4819867509725ec4aae98f30ee61dbc7e68fe52d4e437c90e8693317d630eadb98c31fb21524ad18f41102e689a9bbc24d357e2554b2a903312ae0fa417c8fd1220e12e49bb965712a61b0448688172b4663ccbde87f12372124c77182cf04fe6b1487d97b927b61f74c895377ae9609fc1675655a64a40ce4aa9033357e59544a85033b57e40cc4ab895505f257e43f884932f222564bb49932a7034e04bb4915526ed40ce4ac89571c226134828988b865a5692b2ad37f09766132af4cadb339a2f045f395270d0a57a45af92472d7e68b65e49858b0eb336c7cc508fab2a331c9c598df2b55675e126994133ae4144b5e826d25d96afe4ab895512b66afc84791ad2cdb2554b1689592ed20be4c9951ad8cea12e49929690a11f6afc4ab824d12b62554b169381211e25648d6976922aa674416982f505a202dc05c90f31fa167464b390f133a14dde8d6824d1f424ddcc99896721e20afcb36508f92b6255c9c08955357e58b4126908f235a388c8aa83e930ea68b4b2a508f92aa6afc3489ac512b6))) (q (ReplayFast.packedGroup 6 0x3e6466d8cc7197e660c9e5598d97566afcc4588d9115652fc577895532ba42844ab83e919a634ec5f3926b1cda59f45e0998d22b2336c67d8f98b0eb255cd5f96d712aa622cc99934b209e233c46c88ab30d243ec76e918b190652fc5778d6332ba42846698d3b17ce31bc56d92812856693c5b899cd248e2eac8ec927523be4a1ca70849323624a4cc218cbf18ee6414b5d93e1212a331c67d92d322b261d29e5c2812681413e4ab9abf08b62554c45995d07d25da446e88c3064a413c9e583c9250612ecb5483e9209e0f249e583252dae2564bb48e6d1cea123428895eb2a4e47247b281eb30c23a94cce8807054e3c32b54d6a90dea0dacc2982f305a60b3a941c3e9209e0f249e5832512b25da480481eb25054d2e4aa988b12ae64cc8c58c832dae52fc5778d6332ba42846698d3b12b22f9c6378adb2502254c5b9934b281a52d4a158fa924ea63545d591df250e53848619293308631dcc828cfb2d766874ac392d32b563e6466d8cc7199232fccd1998316be53e2c99d95d12b25da417c9932a7df256cb4284930fe21aec9f750a992b61fc424984bb13d2693cae384d4a5ff123497f4ef7a6463c9c35e8ef6b117255cc45895912aa58b44a990a9017202dc8799512aff302e405b97f8a49302dc879508fb1ee423ac45d88b205a255ac45d88b06324922c45c95912aa622c4a9965531ca255c9cf930d270159566378adb2502622cce691df1f6e491cb85928d17ce610ca7b8d3b1ac633ec4ac8cd32122352487189571c22414419695a5309a320cb2a918b2d76256c65f96b321425662c45c95912ae50ac828988b1c2161b69349aa13135630eb5f90c2a76b439cb815663a84a598aa0bc2db039a505a8d8d0c323626a845af93b4b57f2554d5f962d31862554c3689531e7a6afcc589656b417682cd369a1f27e962c6c1098b09e7b418cb2b5abfb1862554d5f995d332255c44ab5abfb57e3cf4c61895530da60842ff86750972418cb825abf9e7a630c4aa986d357e5ffc1f2986d12aa630c79e904f064a17fc33a995d27960f244ab965907ca413c1e493cb064a19d4a779941054e12e4b48999d016a4b22b2cd659339e38cc37a9497318e0dac243837b072e3f1c93194ed2a4a566ca8e82f330b95966c369abf07ca2554c61995d209e0c942ff86750972116c348959d2cb2601c87f832512aa3cac243990b1f8e1af493199f329da3da2c03d33b0d6e67ccd3693dd2eba5d54c0399b8afff3b7482b9aa30cea12e424397031022657447e88ab0bfe6b1487d907312ae144c28a85170d7a4c74d309a2b3246234c44a97feaa4b4ad4c7c827b26013cf64aa986d31866afc4a996571e7a604c36b952533220c64d2a92d4aa4b630cd5f8f3d12aa61b44a99657122e1b5c25c98130cea2044a928319070248a4d2a98c726b24fd489b8fef0ffe3f9ca789948aa4b3cf4d5f986d318625544a996570bfe23f4a92877b102212e4c099591201e2834b1094970ff2150caae960733d2439c3ff9124a01f2554d5f986d12a6595cc618f3d302612e42ff88fd2a4a19d43db900eab231b5c33a9ac51002567496a8fed115a1bd4ac897c51e4d3cf64ab98c312aa3cf47398e6f064a254c1f3995d2eea152497595729e7b255cc619abf30da25544a99a5f021e595c33a84b9358a2004ace93f31e7a38547f64e05a0724b2470290f0b0db2554c36962d12ae630c4aa83e931226644874995cb123255cd5f986d31224e7c1f4845b12b2630c4aa8edd2ed2412c874960f29661bccb15974f357e52cc67d8d630dea4fc4c36895731224e7c4ac83e9209643a48718d3b08b622ac6a48be72316320c6378adb25020cbc19699252b4a63e45d58b71339a491c804903d210a0b1c8089037254a662ca70928703d6073436c8f4730864a4c14e96bb055209c4a6496b3197e430c8d3574f87824afcd0f98c7079255041bd90fb2e9e12ecad486f511fa10fcd08946d0bc6179c3fc87f70fda1be482e92b5325e23c474f9082ab533c9c24697032a4e47240f595a930c23d241798f0cae9f2564804951d05e656a28d3d8ed320a331c8d354b3a7e22554d5f98c330da255cc48939f12b20fa482590e921c6583c69d8edd297e2bbc6a48be72316320c6378adb2502358c5d592a52d3650747d8970b2526610cb5d96b324d639b473a848d0a2255ac8ec952729662f04af48c77320a33ecac3998d234d49ae22d88ab28ca5b7c7f39a070ffa10fc80c85133422615425d87f70bc6179c7a397a120ba37ac2d6907aa3b35c0c25b91d8b40f22aca3296df24b24062825d8c332ba25529f8d86d12aa4fc4b16543bb34664fa9f8c95727e20f9cc61895532ba43a4cc8598d95b6331c6648cbf3346654c9348b5f1f754fc6c369abf12ae624422d8959318625549f890631002663437a86f3292e0c941b5943b343e5da48258391072e4b54cae92d90d964f2cce8971d340e0b4c37c926b058d4fc64ab83e7318625549f886f5064a413cba7995ca7e361b4d5f89573122116c1f3895931862554192904f2ed265749e583c92d52123428893f109765c0ca9391c91eca07acc308ea5100e3c34153999ca7e3255c1928955318665741f3904f07924f2c9f8598d88b62004cc6982127e64014738843f0a2668442d485b30b5e497c898598d9cda39d4d0356a992b20f9c874904f0792) (q (ReplayFast.packedGroup 6 0x1524d5f881710e6581cae683e912ad3846cc88e1112ad5bc6c459abf2de225549ea91810cea255c25c95711fb7256c7ed84931de31fc4bd856f1a7aa5bc44ab5181863219d4b2b936112a6460446188db12ae3bc44ad96852b8e124c3f898f31f3a669c35a84d509ae5dac99d8f230ca248e28c0d6f112ad4f564aa988b0cea6afc9ea9181124a23644678923304212e4b04962912aa622cd5f9181118627fc4ab93d5283612e4c7288db11b242b4a1883c92c125e0c95f985312aa622c33a9abf2302230c4ff84b92e0e1bd4a0d895527aa6afcc459181118627fc25c96090cea5c249fa86cb20914fd6a0d895527aa63944ab9abf3116460446189ff11b6236425c90ad2c1258b4bc186752e1253bc95f98211e4e114c9fa88ad06e638149f45853ae6e0dac169827b30a607940449729260243dc8dd5629ac521b5c24393b52a895c1e7368e752e0d5e0ec10978320c6116c40086bd0d966a8c8089a6d2e3958264aa9abf3116255c9ea9181118624944ff88db11b2248ca0d84b9215a19d44a996093416254c0f998e5257e50c49d7839b214e3cf4a7794a10792094cc5899a9341a41c48dd82cab417604cd0595412fe219d4736848d2bd55fc6bf8973729aa1fe4bd18feeac132554c459591358a20041f3810f2c12697c77b851308a268f2856d821064a0cbc1969591237642b4c10867530263fb4b9450ad92a6415cd5190ad329e5af27f6c6f525b65c2479598e71fda3d148f2925931ea135aa0dd88b357e460449188cf11b224944aa93d531ca255c12684b92ca63e84a0d9653049a12e449188d9124a230c33a83a3312a4e741b583b3065a5caccf89ac533ea1a3c79387ed20aa452c3629a6ea837254c774978128360c0cb9b80b101665b0416d90f32f464afcd55836b10d20e7c1c9896703ca0fa4044990eaf036b143489780a3034f548c0939f1fbd5af6b0d90572d7a3c9c37894971dd23dd4b5384870f4e1ecc8e34fdf92ae3f7c70857f184a61bd44a981f31fce5fc49fa8fed13ae22b4a219259278246ecbc5810920f2498c9d34fdf92ae2554c4593d51fbe4604784959112a60cbc19691bb2fea4054c0986d72926404445697c533e95fd64aa988b27aa255c7ef918112a61bd4bfa55918dae19d49cf88012b3a254cc09905f2022564437a881729a93c2625c988aa303255c708824d23020cbc196972ab3eb6b14cfa5181b11625549ea9abf0972255cd62824d1fbe0fa47e89ac12b9a205ca3691811e4e4c44784888f140669bc4a98ee912321f243e18913224d4e761d197c4b4df0e8cd3753d592aa622c33a9abf2cae254c9ea939d20ae22acd3a88cf09723b7498e9aa3090e43ecb815a7592aa622cb2b939d1a924f54d5f895707d257346698fd120a2441c1969a752f36588cca082fd2376390c7c8823122ca395c1368277304a4bb272bc2cb1cae392ca2c579b902e254c45590e32316320c56d9281339a477c7db8d3b18de2bbc9f194bf2e1633ec94692932f3619d4ace9ac509261fc4a9e97b126121c0c9b5579b92b632fc850909517562f04bcd8bc91f8263b46b193b6b4eb12e4c45539db1162554b2b895327aa586cd5f89570cea3f7c46d84b9273a3f7ccae8325286269d4b2b89532c5a0fa433a962332820bf436c826d04ee0b3cb10982529fe3cb4d259aa3090e548a9cec69108b6415c4558edd345e4e7471e53d592aa622cb2b895312ae6afc12682f90972475c9ea88db11b2233c99292230d22595c4a9857f20ae6b0433a9ac528da4604ab78f27262269ac2db906f2a8e1b24d179366a7ab2554c45965712ae475c8718d4918de2b6c94099cd23be3edc728928d049a12e417c9ac107d22dc46698d3b1fa2414440b832d27aa42846f8973b33ae543c577998b17563fcca5f9ac5230253dc44c8d6316be565c63b955b343a45b29eac4b916e219d456d895b26fe0b146b18b5f1f1e4f5c9ea516d98de565c63b8cfb309a4edc7c794f922d94f566378adb250267348ef8fb71ca24a34c2194f71782254cb168d3b12b632f4249909519f65cacbd88aef27c643845e493b730b247a2ab7dac528da55ba8f1dac527e5622ed5f89553116255c8f188c311ba2364769895928de6572769c5492c0e3b4c9ea89e12461478e8f1993312a225547818956a05b1bd43799497343e402ea6a902920153c0eab8998312b5478ed5f895712aa64ccb168953285612ec4a8988b11b22264cef84430d0a152c8f18f03296a65747eb88cf11ba230c4ac902d2ff2635499a959d10de1fdc37c91a1288a6acac99c957357e622c46e88db118625644aa993328de42a2c99d93312aa622ccae895726964e7cb6b50a98702256cb4286bb0fe2124c85490fb27de5dbc9319402adaf5b5c400906312b2254ca5a942b03ce53eca9398d5017202dcace90f30dae5984c6386f50de6049ca6a98a920154d2e4ab8955311665749a5966d12a54d2e4ac97f9285564ce6b1895531166574850895707d2334c69d8959357e236c5f38c6f15b64a04b6b8aef297e64cc641918b2696413cc3a84bb017202dc87983c117564a94b4d941d2e163ec4c2192932d765accac39abf3116233c46c88ab30d243ec76e845b12aa255c1f494b52a4e4764ace848d090e49aca699497087e48442d598aaab0f2dc493a91b118ee6414ac392d3331a1bd41b58cfb2b56) (ReplayFast.packedGroup 6 0x4f4cce29589320a5284b458d4925515566b7d9908a4a72574a68827124a655648ed537192b64dc4ba555f1997e58545af5a2392ae688c708895d2f9257c4b1399911dfa2044c83939f2d3a12ec84159079c222574b1388113322255caf89063344623f44ac895303ce59cc8e484bb2a4e4bfcc83895334464f32c83d8212b3a598437a86f3292e6754a6a9907318a1be4a365627abe2589c9cf9a231d81589e4ab97c9344625644a981e72ce6589c8e455f192ae5f24a5f8aef19f634ec5f38e1112ba31bc56d92811ac657c4b168dff1a92438c4089a771906462c99a84bb2c762dc4ce692473316477cb858fb7251a610c94996bb2d66579c5d591b0a66b69dc8c58c831bfe57c4b168d6312ae5f24a5f8aef19f62f9c7088c6f15b64a04a158b71339a491c5d5998b23be5c2c94391b130864cd2d3bce1112ba37fc40890e333223524af8962d12ae5da46b18cd32f9252fc5779a2319f623f469d8be718de2b6c94093cd34d60934d60988b21ba69dc5b899cd248e0dac8aa84bb070a43eccc591df2e160e7ca36946b309e3edc946984329a655ac22194f71e664bfc5af95e92de231dca87955b343a37c49934dff9c2225746ff8e11332225726ffc81112ae5f24af889593446116c708895d11fa37fc25d80b9016e4c4c28892ff2a4e1a0434391c91eca618475288072f4245bcd475313abe258b4d118ec12316320c6378adb2502255c6ff9313339a477c7db97c9248e5c2c946929317ce610cb5d96b316e2662c25d88ab08b60fbc5778cfb1c2225747f390ab2c5a3b047f38c6f19065aec45590e31ac6334ca5f895d11fa34ec5f38adb2a4e2eac8d88c77320a62f496995952b56558495798ff24fa45a46ad98731a7a5a2c24987f130de499c98450aba39242acd0f949d2e92517c1aa851330c20a6a855cf651fce5504d1590fb21fa51b4c3088072a221bd4c2a516fa2de581a6ffd5f12c5a688c76088ab21c6255cbe4845b2316320c6b18cd3297e2bbc67d8d3b17ce38444ae8c6f15b64a04a159a4f16e267349238bab3316477cb8592872362610c9498c77320a5aecd0e92d3317a4a8cad59561255e63fc93e91691ab661cc69e968b092661bc8f791d921f61444aa09a1f2dbd4c4e4ac94b527420e6cabe8373025a4c4aaf8cd6312ae5f24d1189591c2225744a993cd2ce652d4a7d9627102257c2b13c0b912a64f340f39627073652841b98dff2156396c7278f87335a4ac402e50ab8736049c0908375215655f2947d18b190652fc5778be718de2b6c940895316e63ea4a06998b23be2eac932928729c23fcc99acc77357e4a4cb5d9a1ca4cf687c9b55a239c222574cc89a22a1af2564af6942aa4cb4994c118be7240a671486b8b5caecf57b4c455a23b4465d9c9cf8e1112ba688cbb3982131ca462c64189572f9252fc5778d63102e33ec47e8d3b17ce25646378adb2502254c5b994b5285653ec7d4998b2a4e57b48ef907525fe56746a48fb72e16499c87189170dae3ec4c2192932d765acc99a918b17ce2564a069205320a4a3ca618cc7328a32fa99ac951266a3f5c2a588990df252dc744905eb28b124cca29896aecf688c8c58c8312ae5f24a5f8aef1ac6205c67d8be712b238446378adb25025d9c25d95ed2be258b4b1d8b71339a587ccc591df2e163edc946984325265aecb599abf175646c2bb3ccd33446462c64189572f9252fc5778d63102e33ec69d8be712b238446378adb250250ac4a98b71339a587cb16998b23be5c2c8048fb7251a610cd278df3175607ac94996bb039a46c4b598c77320a62f4d5f92d32b2a0ca4ad58bc11c2e5d9c67d8c6f18ee320cb5d990525a656acd5f83ef1a7662f4aca8bab08b658b4669918b297e257447e8adb25b6472c79580871cda39d4246851125fe55ac8ec84b724d239ac35b99a329ce3f5cb3f9a7116be5fec9e25767858a529c179812702620dec5c28b5f2aee5d9c939967f278958eeaf8962d2316320cbe494bf15de33ec708895d11fa2f9c6378adb250252d47d4952723be2eac97f963b250e538494998432d765accd5f91b11f562d7c221854b11323ce4a5b94251e2157c68c58c832f9252fc5778cfb1c22257447e8be718de2b6c940895316e652d47d4998b2a4e477c83a92ff1f6e5c2c7d8984325265aecb599abf24ce4814be8959fa81a2542933cfa920ea435c4a88b5d1e7265ac93350d7a81a435ad11c9572f92205c708895d12b2688cb4e84bb2bda245c841824d1c22257447e89533582567a841cee921f66b04a368f27093a4db484186810d0e200caf85a23849a255cbe494bf15de358c40b8cfb1c22257447e8d3b17ce25646378adb2502334cd60988b097657b4a368d4921c6567c4a98b71339a587cb16998b23be5c2c7db928d308653dc5e08bc930b231dcaad9a1d317a688ca1098e133ee3ccc73a848d2ad6515c9348b5f24e2690cd20950f2f3e37c4bb059f797823c9c79c8b5f30da2eaccfb5761aec24f4aacfd46d296a0e8ca93959ea3971bd4d035abf9a76352487195e6b1170be412682c4ade32f9c637928124ca477c7db8fb11f7a5c2cc2194f719f62f04add8c772ab66874d1198e124d22eaccfb4e119c225bc44aa988b357e472c9b096f31186255cab8991912b55bceb79903312b5472e18c8e10a06740cc8e54e1192aa5bc470889552de2))))) (q (q (q (ReplayFast.packedGroup 6 0xbe4126999912a233ecc459737016202ccab68d631a7650849e991e9197e586cc8154e792b65d2c24998f30eee415ca735903a9a2640ca1399e29f1f0be412694d72d4a2554b2b8b7112a638444ae85ff0cea31bc56d928133322d7c7d991df1f6e39449468bc112ae334c4a88cfb15de52fc25c9ac51ac66b04c45946d1f1e388ca409843345a523ca7b8c772ab615f42bf9a1d2b1262f485082cf2cc209344ae88fd07323b04b3396c9102e4daab30cd49355a32fc8f48bab27a6385cad5986d1e9e5b64b305aad92ba12e4b2b89530cea388cb4889230bfe4804bd18811291e15fc2be958911fa46e4a9e9aad29a209c4929851733c65b74791905d0db2223c452886729fe169ccc04f139e26563c21f90e0a9af5a9470894d72c363bfc4aa556d9bc655b2a6bd99912ae535c4a896a51c2225744a9937327b2256c7a9895530263bec3d48f7511fa17fc33a86d73042204417e84b910026b1496a88ad21b6664497999f531261d527a9c9531ea607cc04482fd049a400c71c97371db24bdcd06822907be0a92a6bd6a51c22535c4aa895d20c6586c40092d9206a1efc3e499e2a9af2f046378adb250266645af8fb323be3edc57794bf1f7a5c2c94696a509725afc4a88cfb1c2225744a98b73281a3e8c7f98c7729ee556cd0e94d71a92438c48b93d912b632fc85091e931ee2554c098efb3406358c3df87b70a0a194c5f2989b31c2331cc6f98512b5634ec7a798792875535e6378aef33322d7c56d94bf12a2254ca068bc116e63e8c63b8fb32502477c7de970b2d7e3fccaad8fb7251a53dcd0e96a5097233ec708895d07362554c729ac51ac639fc8508d3b268a320cc82982129ae63dcaca8bab1ee6254c1cd89572946541c0f3812702423d8ca53932d010e4b6a7b9cbe51ee64c5cc6f95ab23324b3465f98f31bed4d1647e824d35822044b64946d26d55e0640889171dd25e049a28e5d33213bfe82b8efea1b7436c9148e5d063a4b6c8dd98e733ba3fb29ecc95d122e204447d8771212d4e0e181824d07324e0acccd6a5333238444ae90c512aa12e433d8fdd1132110cd6299892b3a1af4cf990450dea1fe49ec905ab3335a944a999992cae2552833d2cb259e358c9e25383858a0dac05880b32b896666708895d2d4a12e4a819821207e654c4a98801113219ec22189573332204448b86d72706419c2bc85411e9a6534cd58163316d6666708895d204a5a929c1c95b100225747919027093e4e0cccc91db0f9643fc157920b24121fe4822502592aa66ec24398b0b16f62dc81256a5ad4a25528fec44323f950eea1d91f0a017226c9ad55edabda4272b30d68b23e14106ad58f4f23e3617c8f85a9385f20b12b39cadb2ce555665b894bf15de2b6cc368bab1c2d63ae8c598eaa553438c9545673a97e46c2d16cbc115b63ecc57796bf1f7a68b2aeacfbd1791688e6f1938d049a0c6cad294daa393124c47f990aad4b5a948e4939f34462564b5291c92c5a63946f195d4a3935a94d1189591c2225744a9895703ce4724a93965b2ce612ec05c80b720c64bfc8d7955912a2110c44c9a93122e41047f396610dea1bcc8059496b5276a4c9d0834121d55a966699a2321c633ec5f389591c2231bc56d928123165a943f887f912b632fc85095c915de52fc6b19ac119065d6cb16895728b62dc4ce693e33316477cb858fb7251a610c94998ed212a63dc9e99085017202dc7008d4925525a2cc828bab23614216d6087f912b2572422d88ab1c22257447e905b05964964d2790850dea4f743a68e5f0eb25dcc87d86d323b1516e4ac8381305e516c9ca942aaeb76b046418d630ff225643f8895b2b9252fc57790a1197e334cd1190e319f62f9c7088c6f15b64a044a98b731f52662c8ef90751f6e5c2c7d89843252663b484a98f727a6255cbad942b12a22d74b7d80b9016e46bcd49810f2bb20d04a5e56fb9a924aa4b4599052fa22eaca554e01abb23802badc95912a659cc05b80b90fe2256c3fc94172eb60e048d796fb2afa5694b60837505e63e5497d56a5a316334cd1190e319f62f9c4ac8e1118de2b6c94096a52c5a22ac4ab97c915de52fc1c08d63305e5da425d80b9016e5694a3696e52fae454c70080f30dea04246418d4917822dc4ce693e32cfa2f2483690232d1a3ffc9498c77320a5aecd0e92d3317a4aa4b45967f3306570ccd18b5f1f4e626abb4cd632c5a2564bb497c9297e2bbcd1188ab231638444ae88fd21c633ec5f38c6f15b64a04a15988b2012693c81e8b71339a4f8c64181eb039a2eaccc591df23624a1ca708c77320a4a4cc21955b343a4b4cc5e97af0c061814a4b8bc12032385ca71838106220fbc92b837332120e44ae980871e8a42bc70354e39a9259f4a7192a8af5f358c22d88ab19a6257447e90e319f63d546a492a92d16124c8f797af203644bc21c990b29a23dd4d178ef49eab58b41c088fd06220fbc92b837332120e4479595d3010e3d147038f55215f42bcc2596810db2463aac4c95b29a25d2a8a0c549288e4502b52d18b19a6688c8718cfb17ce25647088c6f15b64a044a98b732a965a948ef8aef33163edca5f90751f625c2cc2194f712ae079cb3991c9097602e405b952728da4bfc8d7965b19065aecb598d632ab225445ae84430a962264ca990452196256c65f86bd214263b4cb58f272532) (q (ReplayFast.packedGroup 6 0x4f344a9824d07320be47fb988b2a225a4470789251c224e0c1b595c5102e37e4a3696c920b2517499190ef1e4e221c444873f28d23902981cc6f15b64a045d5969b254a4f34ce694e1251a2ed44aa89532c5a2dc467d824d197e256ca6b895917ce4c0cc218aef331653dca5f90952ece3524871933712ba5d9c40890e3197e31bc56d928117564a949e699cd29c22f9cc218959049a4c0ca5f8b7133162bbc4aa89532c5a2ed467d88fd29ae545483189171dd2476c6b191b10ef231dc8f4966316be688c9a2533799a64284c4592991c1e02e46b1956d1a7650849e991b123d14d166a48cbf18de2b6c940969b254a6734a70928d308653dc84a94bf15de2dc44a9895b12aa34eca618cc731c253e4d5092691782385abb3c959049a0e64bb3836aa79b25549e6867512ba23f4a6b95152cb612e4b8383a3268a25529e6c3a315b64a045d5969b254a25744aa88fd049a32fc4ad8c6f12b22f9c9818fb12d922bbca5f8fa929c22ed4c2194f7212a4f344089337281a596cbe2955f21f6652c99b83a312b209341b783852cb634ec4aa93cd2f8a66dc6b1940d12ba20448718d49197e2b6c9408bab2d3631bc5f38fb1254a256c98194bf15de3ea4a70984329ee425467d88fd29ae5454831891723b61de47d0989d12ae26acc0b8bd32aee064c1808f5cb02f598c5af96bf2956481463b91e92986331cc7092691782605ac4ec95d279a2044a6b951512aa23f448b91db0ef22564126895b2606418c1d196c92cb634ec6b19337281a438c6a48cbf15b64a045d5969b18de2f9c7d892a5297e2bbc7d494e1308653dc84a8bb519f62dcccc5989d240a31dc8f494c3198e6384a7c8b5f0886152c34299df23423c442c497592c3220fcaa08956b297334c85082f92a224a64b4c994b28d64f4c22191e916be630ab31c54b0d0a4eac9b79662aa83256412689ab02fe5504d0a80b900ae569c6f98125209955064ae8917049a557caa090fb05f21efc3db87bb2d321434ac08860a66f4f348718d49197e2b6c9408bab2d3631bc5f38fb1254a2564126895b260652fc5778fa929c2610ca7b909512aa0e8c67d895d11fa535ca8a895116ba58b42a586852d7e52ac5b98d632cb65f149b78d3b32d64814a7c8c7723d25b6499b53cd92b25d9c9e6543f87364b6ca1f906106dd666656d8aef297e3eea7b6cb7312a652fc7b656e399a65b8a847c95b197e423aca5cd4921c6652ab21d643302d539e6a490409c67567482f5427b0466b14cb558d98702595cc6c98130dae4d6c96a4e1187320c441b5594b9ac633ecb2d994aad4b02d41624e2991ee225471454d7a9ae5a94708895d12aa19d42ff88fd2cae254cb0d942712ae38cc17e8e1112ba5a94a6b89552cae254ca738d63190631bc56d928133322d7c7d991df1f6e3944946918b2526586c5b893d711fa17fc669895119f62eac5da8e2f12ae38cc04482fd2d4a535c4aa965712a6586c708895d248a0abcb4b97ad1e415a5ea6b8cd32142539c8c58c8318de2b6c940999916be3ecc8ef8fb71ca24a3494996a512aa595c5b893d71c660bf4b4b895707de490ca878ff32d765acc94c8bc11756605c0449245055e54345da8bc91c2233ec65f98ed27a656ac7a794ef35163dd4b179a7f17ca62e4934990533465a2c83354efa142535c66994e715b666645af8fb325023944b5289552cae2dc49eb8e3305fa5a5c4ab83ef2486543c7f98cbf31da4f4c8c58c8318de477c7db928d25265aecb59929919f656ac7a78bc11756605ca778bb5179238444ae89531ac617fc33a895131ba50848f88d3b2d166414c2c98b917ca404c80f94171ea938be6a490e31022415c71796bb2b6e2f045d58bb51792254c33a93ff097202d422d97073462681cb2893ed2aad56deb598c77320a62f4adb542792b6562424985430c3138be5e08bc91ffe6a8471755b7a5a656ac7a791f12d161fc424994d12b6e50cc157942730cd4ffe4a988ab17ca19d4add8b8727fe4fb4d62948f0b4e5362719d6a529ae2554b2b89532c3638444ae88fd0cea12e47198bc115b666645af8fb329ae5a944aa9657248e2f24a5f8aef1c2225744a994e71ac6320c637928123be3edc728928d23164a4c5b88cd319f642845d58e171f825aecb599299283231dcc8292d32b563d3c8e4968b1cc6535cb5289552cae254c3489ac531ba31bc56d999916be2f045b88aef297e506463b94e719063ecc9408e5112a2491c5e48bab1c2e3f04b5d990525a6334c850918b23be3edc94692932d664a6467d95ab1e9e19d422d8e1112ba358c47e85ff2d1655647d28be5255e22acc7f914124fa45a46ad983f1a7a34ec188838122ee631cd034e639a92438c8f84e3392b656243f891dd0d82124c719881b1cc6150ccfa96b7124a1f6c77c987b111e20ea8e4c45b0972586c2ff86750fe2477424991c92f5a5344adb87db1dd653acc3d88a7331e3bd43789a2ea83350649ff8fa2aab332fc85096a5297e3844b2b89531ac62f046699a2d320a5a2c9e292cf25965564cd154e7a9ae5a944aa965712a638444ae88fd29ce255c7c7808933322d7c56d94d72d4a2554b2b8b7127ae254c63792811f66477c7db8e51251a2f044a88ff72d1e2f946a4984329ee2eac5da8bc930b231dcaad9a1d29ae334c850929918de5a94b2b895320ae38444ae881121c6) (ReplayFast.packedGroup 6 0x226465f895b1a764f34cc996491c4e64fa849c95929ae424c17e895702fa05fc96d96a4a127424c4ad90a119a6491c65f8be715b64a0493a8b5f1f66477ca5f8aef2d7e41d4b85984331da4f4c8c58c8318de3edc7d89293212a4a644a8895912aa535c6b196e31a76438c4ab817d02fe2eac96d9a9f2ce63524c828cc722b23d3c8f88cfb2d155b8e4ad90a119a6491c65f8be715b64a047d991df297e2bbcb5f90752e16610cc7693d32316320c6378fb71f624a4c84a929912aa4a8c5d59673320a331c8ac999319f65a2a9e2c95112a650345b994bf15de2d7c5f38adb175653e2849ccd3197e491c56d94bf24ea2d7c577895112a650345f38b73338a64146638cdb12b642845d594f933464b2c84992811f66477cb5f90752e16610cc7693d32316320c6378fb71f624a4c84a929922b23d3c6b193c519f65b8a93ac95924ea0bf4a6b895702fe05f496d96a4a4eb535c4ac895702fe05f44ae89552a2a49d496d86850886152c44c88fd22be121cb3190450ff2416c26584c9256a569481895091e5e4eacb0c85ad2679598e35e9662a4eb256c8508cd3248e32fc5f38adb2502535c4ab8bab254a2bbca5f89531f525384c2198ed27a6462c6418c6f2d363ec4949909525322dcc93a8955251e2d74a5597d1320a331c8ac8f4f0d0a110c4ae95150a96226447e915f21963ebc89f8d631d9e3f9c67d968b278a5b8ccd194f934866904b24996b1ff24f3435e94630ff21c8a947c95312ae358c9238aef15b652fc5b9927517563ea45da8be7281a430cc82895b2142334c65f9281254a5384c2198ed27a6462c6418c6f2d363ec49499095253233ecb45928f21c639fca73528f92ba535c4ac881119f6255447e88990a9626ac34292472a2a468494791fd2941491e923895523ba660c4a851dda3ba491c4aa91bd31e619d424987f129ae545425c97b1121a627a8eed1dd326e31bca6b91dd248e25548de824d09724dfca578c772b662f9456d92812cae67348ef94e13086556c7db8fb129ee687424987f10cea5ec44a99515238242cc6a482f9059e358c67d8cd31a76243487199192bd643849db95f9119e2364b6995bca76f4edcafd8cbd1eea09f43c193412f8947768de895723ba0934708824d05f2255492387f131166ab416751dda48e25544ae88ff237a595c4a998f30fe2535ca8a988b0d82477425d91b91022415cc9194d1216e50caad9d1bd29ae06f4c4551bda37a2564a6b89570302491ca6b95152b6546f6a6b895912ae05f40bf91bd32760e04c1795a529b564ee17c895919f62f9c6378adb2502535c4ab8bab2d363ec4952924712aa660c5af8fb329c2610ca7b993b197a4254a5f8cd302fa05fc8de8d6303022574cde84930fe234ec16284bb33fa02d49c78d49345a66448718c771e7662f48708f00b277535c4ac895702fa05fc8de924705f264ecad282cf045261facdec95929ae255c0be817f237a66f44a983a312b2569c9f359bd92b2255c92386c112aa535c0c0895d11fe05fc0be91bd1356254c1d199bd332e124c3f895152d9256cc17c988b097656949c78229345668cca4196dcacc71adcb3153cdb4562572923d24712a225549e689590cea535ca8a84b91f96254cb2d93cd12b2491c126930319f62d7456d89552c5a2dcc9eb89530746358c69d8be518de4a047d991df1f6e3ec44a88cbf29ae594c843836b076e0cb4be28ed9284e2bbcb8594bf358a610ccb594f7338a2eac84a8c7723d253e4c705247a60664dc9e68be518de2b6c94094d72606256c4ac924723ae4ee44ab8bab2d363ec40c28d3b049a3e8425c8cfb1ac632fc8aa8bc132564334b9b8ed916e2673416d8f2f065a41b41b590dd30860e7ca7b9577212a55fc63b91e929ae2eac4aa89590cea2f944ad951518de2b6c7e593e916be423cb9f93d72db20f14934964321e164ae98193cd12b2491c9dc8bc117ca31bc56d928129ae475c5d5969b1f624a9469d84b912aa19d4a8a824d19f6358c65f8aef283a52fcd6286911f965c2cc958b5f295e610c7dd8c7729ee47a484a9a6b211e5b64c36926916e24e74ab553b9a79a4c0c8eb824d19f6358c5f28cbf29ae31bc56d928112a62dcc1d1940d277237ec866954b06de34ec1db832d15de662c8ef94bf12ae608c7db92fd2e163ec45d580573086430c86094f723d231dc5e08f0b212a626cc70d8e1211d491e98194d7248e61340598fad12ad491e9e68be518de2b6c940895512b2595cce691df1f6e3ec44a98d630cea4c0c65f895b29ae54549239ac509723f2cb8594af30866b04c9b94f723d251b469d90952e3263dc9518cfb23ae56ac9c59a6b876e69acd1553cda606535c0c08956ae33334c85093d2ab4f02e402b95a72e3237ca981c955260619d44ae8e29279a254cb168bab049a256ca6b84b92e0e3fdc4ae970710222554a6b951511fa4c0c25c8e29279a254c1268efb122e4734492978106065b04bd187bb2a893fde66982f91fee622ca8882cf2d22383c16d89252f464e0c6f183812ada634c6fa818f271a43148b38337237e47d471b98d6a707256c8508cbf18de2b6c940969b254a6734a70928d1fee2f94c2194f7212a4a644ae89551ac620448718d4916e233ec47e94d72a2a34ecb0394210a964f4c5af91e927ae4ffab83c95529ae54544ae88fd260619d425c97071c52))) (q (ReplayFast.packedGroup 6 0x56accc9993f334653e45779ac52e3a4eb2c56d6b5255262b44aa58fbad6a4aa44a98955213a62b6d628801315940968128950ae3b255447e96b5255212e483194970a865c7477986f933e954ae4a9839b021e04accf294a12a5663eaa1fc953037205fc329943f2e4d3b0ecea94d51d866a42b5ac9552552595c4a9962d29ae54544aa92a92d6a64644ad94d72a2a255492392a92cae254c84996b512ae638c6378c8315b64a04ce693152d7619d47ee94af18ee6414969918b23be3edca70928d29ee5accc5e8549135a21cc8528d3b254633ecad596071ac64e2ac8cc90d3231581eb22832533a6581ac71c5492c3619d447e9a9d358e3b74c7156b592aa5ad44ad8493248e462c6418adb25024aa4b2b99cd23be3edc63794d72126255c0c08be51f624a4ca7092212d765acc4d6973112a619d4a8a890d26a659bc6a4832506d60d5425c869108b6642ca008eecad6b4284923918b19062b6c94089552552595cce691df1f6e31bca6b909312ae06045f28fb12526538491096bb2d665cc466990e32d6a34ecc1d94d712ae424c954935312aa595c4a99057135a19d4a8a832533a612e4b849953292e0dac24383550d22116cc858eed0d9a21c4b74583b9a92358c67d983b1f165a7ca575731a126491c95489552cae254c76e84b929ae19d44ab9731119e230cd51909329ae4aa425c81812f9a4514ca95aa3a9ae54544aa92a90cea22ac82b931d3546121cc85566f92b6124ca8a867523a659bc6698cbd320a331c66d8c6f19065aec63b92d331da4a744ad87f119f6358cd6495ab1a763d3c78992d6a1274aa44aa867529ae54544ae90932d0e256c24988ff1d955a1e4ae89552552595c4a99687248e462c6418adb250267348ef8fb718de2f947d8929319f642848498e731cde427ccc888ab12ae4fb45b88cd30cea535ca8a8691218a116ca2391011ac62d7c7c293d7197e608c84a970b2532610cc769719208219d418899d31c3141066a490412d1620449ff9904ad0f2554954895d212666441c0895729ae06f40da84b902fa05fc4aa92a92cae254c45586750d22116c8399687288e4b6ca249101245647dc70c905b0bbe111c47a88f932ad424e4aa92a92cae254c4ae961b2126415cac4509392aa4aa4b2b895d2126255cd5f83812f9a53d437a86f1141a12e48e054f5a55212e4a7a51c1a552255433a895329ae54548e08923124a491c455961b27f6116c93c924d090e5c0c87d85170a2a1b3485e874f10d62334d1754f5a1262554954965712a6491c4558955255219d4a6b9515358a523cace975d2e921b4c28994f526755f361c083112f9a1bd41b657cda55212e41f797ccb57f25744aa92a92cae424c85092472316320c56d9281339a477c7db8c6f17ca3ec49498cfb16e2334ca6b95151a76438c4088d63228a6afc4ab92a90972654ad5fcd4920da610cb5d96b325326afca1093ff2e324f5caf898ecad3f585465f514592aa4aa4b2b895320ae2044714867529ae545437894970972451424389252d3e5c0c8739ab10e061bfc26b595387de5f364aa92a92cae254c92388ab0cea6b14348845b2b3a5d24c2a85131e8e02246f55093a552535c0de895d248e2554b2b895312ae05f40bf92db21262834be65093a9ae05f40bf92db12aa4aa4b2b8953115606f433a951511fa12e4b8493dd05895f3645584b9058a201c17e8e4121f6116cbe652d7b0be438c96b52a9a9ae2564954818112ad4aa692392a9273e2554849995333062542ca9d4d712b2255c0bf817d32a602d417e92db0589654e923918b19062f9c6378adb25022564a6b895717565a6c7d89293254a424cca98b5f1f665384c2196bb2d662ed4871817f02fa358c954895d12aa545457796bf297e59cc96d8c77320a62f49698bc13332636c6a48cfb20826afcb3f8381305e3974cd195a524d261b46f982c5202643645b881cd32a1636e40886c123de636ca538f7107025234bf7912d26414aa684992a912aa535ca8a895d10225972954c95521264aa4cc18950a5532564a6b895702fe05f4954895925b602d47c052a998de491c6418be715b64a044a98b732a96477c5d594e130865aeca068bb52126654c5af93d7218631dcc8292d323163edc7d892932d6662f457794bf29f2668c67d967f2b563d3c6b192a933263524d2e8d3aad4b358ca10509392b2535c4ab817f02fa424c96d82fd2d49424e4aa9093297e2bbc65f8be712b2491ca6b8adb12ae05f40bf8bab25b655d4a6b8955248e424c4ab895902fa05fc96d89ab12ba545447e941d07023974c179987294e22b4ad28fef1f06577c36b882910e23b3485c541d92ba424c923982129ae25544ab8cbf2316320c5f38c6f15b64a044ac8bab2d363ec49499095283a4a94b85984331da358c0be817f25b626ac831895b2a2a34ec5e08cfb22be4c5c4ac94a7113623f4408909d2bda5714806944f1e52049c79194a10a86468421f8f110b5616c4b0c53179a924e7c87193172985457e923939f12a555d64a88b5d2d7e52acbe89905198e491c65f895515b64a045d592a516ba3ecca708951297e2bbc7de96bf2aea63b44ad98df2316320c637969b1f624a4c84a98f70d0a110c4ae906329ae5454b1688fd22be22644a98b73227e12346b1906919f64f3472e88ad07364fcc81694972052401a9e6d5ab1e9e) (q (ReplayFast.packedGroup 6 0x53ec9208437306155eeb5a824506f255ea8ffce9112b25ad44a891ff1ed66134a269248a3ff5ad44a8895923fe64047e251ff9d2242644ad95f912a22564b5a824523fe64049a097ab26f1691e4ac8181348e4afcce8509999a62b6c94096b512b2604457794bf1f52477c7db8b5f1f7a2f9cc219955197a2544b5f9099281a48149f0909528a635241228cfb21c647fccdb99012b260e8416392771a7645ac16f984f27a53a464ac8e91309a02dc05c90f31dce2564748984d016e02e487984bb2d6a6abc3fc95f32b3e2044b1289549dcf544c4ab562592b65894b5a82450a963b9c988964f06d93a46b5a895912a6567c122895508b6255c0c083e91d223f1416c983d28de02e495a8f7d2bc93a464aa959f3306256a7c4c95b0926254c4ac96b5048a64047c4977327f9567eb5a895912a2567cc80984cab3f2f9c56d92812d6a2564c088aef297e3ea48ef8b5f1f7a610c4a890e316e2662c4a98fb7048a33ec6698c8332aa567c4aa895112b25ad412299012d4654fc163895b0ff257e4a339340ab3f37a4ac999011a9234eca9f82c5058e2eacb3994c9997a0bec16f949f212a45ac9e9928919ce5e7466d94c929f25462a48ccd321425242abcccbd2af1683e7369a0ea32f3ea45e08957232e567cadd4e879d0e1d3c7488e94b54b6a94915597592a660648c99974a923462c94c4ebf9906602c75f5099a81a2eac84c5823a5023ea48ef982329223ef27ebd6b51fae65e4a694faf9f5e60ac74b9146a19343244a959858a226612d3fccbf16be25444a99a7f345a5462d3fd4bf15de2d7c4a88b7112a62f0456d986d17566662c1cd83912b9670e669958f3386339c674979d25961f74d3f92c6aaf355e4739980caa33320ca8c5579997a256cac7957930193e8e5e08b5f17ce3e8ac06cc8330195f0636697c09f933f24bbd5aaf847a6abac75cb5f15b64a047d991df1f7a610c64196bb12a232f4c75895b22265ad2c4dcc832d6a2b6cc4d9a412fb53fceafc97ce9f4749a45d599989f573eac7d495bb1f462f9cb2b8b70abab4a047d491df29c22f047d595d51fe66a847ff4ee78d0a5f1a75fd18b1d7d4a6e850929aaf0f5e1c89c88331dce5d729fec95b09265eacd2797b127f945aead58f4f254e62248b598feab2f565cc01516badd6445c7045597ab2e53e463c916aa5cf25542ff92e6a32344848c898aea4ff357493f51719aba45c288bcd5b222d4a7669f8d4aaab731e4aad58899ac66222957cd63255d49ee6b1927aad675acc94e5751aea24a7284ad09525394a66b599298a5375d4494d4fbd9f7a5c2ac11d8232e153ae640b836ca58f4b1c75c4ef39de62552706ce0d12b145068a089549bbb377c6ee4e659cca6a62caad28b32a95cd69439954af9f0a049a0567397562b6c5af8fb3176a2544b3989549d1f3a3cbe74ead9d5a4462cbec67512b6124c91991d332fa5cd28aed51522b9696eb5a87f134b5383625c96b50d2238348a88950ae7b5cf4bf14ef392a2152c34296b511364da477991b4b137320cc4d97629ea3124c25d84b7225e5a84a278f50a36b46d480b566992aa5ad44ac966911fa152c1cd91791022079c3428de9048a0dbc86b96c926d25454cf2982b087a4ec480b85f7294160f605b8f7ea2274f4c9448ce719d2502c66d87e3222660f466399c526354dee21b937ab0731ddcc1c4fa99f5267328a8c387294d6906d209150a33b09148ce8fc5260a5692b34c39b062245e2a44d4892cd244bcbe354d7aa2a4572b5ad6b512ae535c73f8fdb12aa4aa49238f7b1cde4d4c7224e6f91561b5c7398e6f0aa65ff4b0d854910e6581cce99733358e4c7a923d4d712aa491c95496b512ae3f6c73f98e31f620c64aed935312b60db43f8889b0702597c4a899f90d6a65b27d8cd63248e462c64194d712ae39fc0c08be518de2b6c9408bab2d363ec49498fdb12a62dccaa593152d765acc4aa92a92d6a5454c8c8cbf31da152443996072a2a646469d98e32ca255fcc828cfb211d638ec71891726a666441db86d7204a0db41c089510886151476158e3aa2a638a812c953030a061ca8a90251fd6204447e8ed29cff5ad44aa92a91cfe586c77f4e7fa552255473f94d72a2a5ad47ed895d122e19d47398e6f11fa6a74a5c51cfa6b6473c1b64e7f92aa4aa4b5a8fdb12a62574cc88e7f20493f6e92396b5273e5ad44aa98e525523f6c4ae895329ae255c0c28187135a255485297533026491cb5a86d72552255425c92d51c66564445686f52c425f143fc99f49fb75ad44aa92a90cea3f6ca6b98b1076e255c9a9895329aa478a7edc4b91fb5478e92396b50dae4aa44aa92d523c6697cc0958b1ad6a4aa44a989551df61decc5898ad302638a4c6c86f51c65636692392a931b22552714d2a912aa254cc569813248e5ad477d891734062494714881111fa1b5c33a94d72a2a698cace86f50f6e1d52aced2a912a62554c56981310225672719d2472d6a1b5c4aa92a90cea12e4719559da48e5ad436b8955255219d425c959d20be4b54805971cb15b62b4a6b98fb1c4a5ad495493d9197e491c8c58c8318de2b6c940895316e6552c8ef8fb712aa204477d877b31622eaca70928d252642545da8e7f1a760e6ca068d63122e680c67d89572f8a3dc4a539157287e54ac5f28b5f30864f5cc7690c331ee6414aca8cc731be) (ReplayFast.packedGroup 6 0x37b656d895315de2dc4a5f9419190664749408bab254a3ea4a70969b251657846698cbd334a4254ac989552d6a0e1c1228eb93072320c56d895315de2dc4a5f941919f6334ccac8be730da546466d8ded2b563d3cb5a8de91a923ee41228cfb297e2bbc1c3959315b62f9ca5897a4b50333ecad596b5048a564cc1e8fc5292202e47a791af1a76438cd405579997a546466d9578a2ab5ad4af98cbd070e09141b7839f22aa0be48cd8de91a9233eca5f8aef2b26334c56d9aaf22f60b5416f80b9016e55dc8a98d3b21c6565495392af31fe49f488b979d2dd5673e4ac85ff339d46de9579117236d6566ac9895d0972656433a85ff0eea5c12bd2d85f2f4a4aacc17831d255e5694c7f82c7058a37cc93e82d505be0bec0e4913d222d56b68d795acaf4b617c69d90e32f4952c65d594b112a94a7694e927f31fe49f48b890e31ab15ec6b5a838726b54d3e641991d0d0a4f8475f8cbf24d25f1c9a7584dab563a46b759116b3973b74ce559c39dba58aaa58d58f2962670ab4cd2892e32336c65e9518ab275ad4ac995f312b66abc3f9824505f25a647488955092661344ac86752f6265f440b83192176696c990597d92aa3a44ac9984d12b2595ccbe8952b09b5ad4af9984d048a0be4b4c895b355e1fcca3380b7017243cca898956a8cf256c4aa84931186237446d9467229e3a34b5a95a5065e56c4c004e8d9d1a2562c00c95126826002ac9d5932482595c4aa5241ab264904196832f324a255a920d2412b265bd4b2b8954aaf755ecb5a824506da0dac1c195f4a8a35ad41228513087a5f1c26a87f32ced5bd674888dd2b265bd4ad8895b197e5142a14d429250946468c89428ab275bd44a988ab1d225ad4122959332c215d4bcb895707d2464cb94808932e9658674896f52b262554b5a895912ae4144a89832d2b4a54fccc1895aa32725544a985750d0a5ad425c895707d222ac122997d08b61a448c9881706326584b1b95cd0d9a65ecb70895b1dde0b64caf874eab272554342895320fe564c46188db1dba254c45589552d6a591c4ac98111f7264041db953f08b644bc7c4559392aa58b44a956f592a25ad412296f51d22564c4aa96572c0a2564b5a832d065e5694a9f9098ac0b25644aa89512d6a091446d88c32d466404a9f82c712b61fe42499604ab275ad44a895931d22591c56d928116be3ecc8ef8bab29c25e5c5f298432e6a255433a8b7127ae254c641824519f6334ca5f869132fa0cb41978325063261146a48d3b15de438cb39991d2ee65244aca92a7311263fc70491172dd656acb8c8ebf29f26a849348bc1290d5dce4a98b5f15b62dc49eb967321c6116c9408fb323be2eaca7098432e6a22ac4aa8c8312b632f4249890d2ee6527c84a9595254e6224c7f8e09222e5bacad593d321c253cc3f88e8eb2fb19d4b5a93611ece523abcbc9550cea5ad425c8953048a6044891865d0ca6116ccb0895707d241448c995132b9a0cb4bcb564792aa19d4b5a84b912a622ac12285ff11b2233c76e88db1186591ccbe869108b649e4706848723a648cc76598691c7a4df440396e709b565f6b5a84b9048a5d5ccbe56479186236cb5a84b912a622ac1229811224619743298fb93202591c1db845b27f9564e56d928116be3ecc8ef8bab29c22dc49eb895312a2320cb5a824519f6334c4ac8be730225cd4c218aef297e59ccac989532d6a2564c08845b12a222ac4aa8e911dba237446d88c31f7264041db953f349e256cc388f88ab2737a4ac999011a9234eca9f82c5058e438ca644e919d226734b2b8954b39b254c74899cd0aea19ecb5a84b9048a25544559831102e0cb419783190d22255cc13917503020fa489198f92fd2256ccbd942cb39b3a44ce68fbd264a2552bced5ab27a64a24a05979d19b6543cacb5325865a5ad419798270632205cd5787f905be0b54af9895b05f24c944a8838712a612e41228675339e5f7c249953d26da2434b48934912ae5454bde97b1088e4c44990836f22aa0fa435c8f41073e441cb5c9a052a425d7c71a8e371e9a635c8f381db256e492a7dec9531d2260c44aa59cd92a65ad474884b9048a2554455845b339a448c16c97df059e5ef440386d32021673674889550cea5ad4122895330621a4425c832d065e611422d996115b64a04ce691df16be2bbca5f8fbd0632438c69d83251a92205c64189511f6e33ec669895b197a124c486979717ca5a44bef9843345a5ef4caa949f0d724254ad19595254e6224c7f8e09222e5bacad593d31de24382bcbc95512b6124c4a9845b0cea22acb5a84b9048a5694c7c97ab2f2e5424be097791e4e1954d5258318cea5ad425c93611ece1a443364e9192b23a44c1897f9309960c64ac96b5048a60c47e2983d017243ccd23983123fe3a44cb48cbf28a1691ea898956a8a3255c87196b512b20914c1e8fc5017243ccabd945105e60becc0890a115b64a0457794bf1f52477c5f38cfb19a606041f4946f348e52d41e08d3b12aa2eac5ae8e5929c25cd4b5f94ab2aee610ccbb97d12b2a4f84b8c95ab2ac2429c6a496eb222e49ecc7f95051ab25014ac78cdb2a3249a45e09998b06347fc748895b32d24904196832f324a255a920c9592a26255acb4cedd32d20cb4197992512ad65a6b5a82451022675447d95ad32f665a487d895512b21a1424989570302)))) (q (q (ReplayFast.packedGroup 6 0x1dc436b99af12aa1a14b5a8245092667541b79abb28a24c42c1ed5892d6a57ccac496b5048a60f47bf80b921e63ae4ac496b5048a60f47bf80b921e664044aa84bb0a961a1424988ff2a62670c9bd878f2c220db275cd51312ad6406ac499012be65ad2c80d59312a264044ae891712aa5ad41c382451d72255cb2e95150ee223fc84b84930dae20049ad99af33765394a159a0129f6549c7f78e87262166eeac9939f12a56406b5a9589048a64047bf4e91ab2a3a42ac4d59331ca2552748d2a71d21586eb0d9588ab275ad4ac995f33375666656d8aef333267facddd9bb12b62544cc18954ab2766ec4aa89512b262574bab89592cae43144a94e91a55e56ac74898feaeaf66ec5ae975712a25ad489192ef33765ad4bab895512a26a0c7e252ef997e25544ab8adb2d6a4bbcb5f8bab1f662f049d48be72fa24a0495294e130864f84b8c973519066474a488cfb2b563d3ca5f999915de4284ac9895d19a64aacac78cdb2a3267fc9348b7121b2404cb34957b1a926a02955d5932d6a4aac6a4919d1f4a0d2469d8d5532854d5e56d99ff26ae49a2babd9bb12a22554cc1895a9f4b5ad41bf8245294d650eca18fa4b3772f04cdd895b214232fcb5a838715b64a045d592a512aa564c4ae8cd319f65d5caf98fc5048a0b6457784bb059e52fc4038fa929c24ea470b96b53376256c8c78fc5017202dc8d78fb89c2f25645f296570cea17fc83997353086254c70b96911f9665dc7208e471246529cd3f93e12162352466d98df324e4a827d2cfa5236d463eb5a99bb12b65d5c12282d9059e201c7e284bb070e2554ac9895d11fa463c8718d3b17562f0456d96b53376256cbab8aef297e3ea49d49281254a538412282d9059e201caf98cfb214232fc4aa959312ba334c8918be72e6a610ccbb95951bd2352495392af31fe49f488b96eb2b564f4c9f08e4733323db45af845b1ef9463e4ac96570cea17fc4a988ab08b61a441b79141231e43f2cddd9bb2b2625744aa96b531e66104cdd58f392b25d5c33a85ff31e64dc2c20d8412d6966ee4aa99bb12b2595cb5a959312ba09141c389530bfe19d4a4793fb0afe53441b792e70972124c7e482d9059e5c0c8c790fa9f932554ac9895d11fe124c3f88fc8a31f1b348c759bbb376255c0f389552cae564c4ae88ff09265ad41c3824532420dbcbbe9a29063a5694cca97ab289e50ac01f8ddd203654540a193eb33615df6bbe96b5048a0b64b3b90a11bd23524ac9895d070e3ae4cdd992117562b6c57794bf1f522f049d492812d364a94a7089552cae2f9cc219abd32aa320c47f8cd3269e33ecb5a82452efa0b6495a96771bd23524ac9895d070e3ae4cdd97b106de255cd5e940d12aa23fc22d814932f61fc4cc88fab28da4044302912d21114d3e7b68e47323a6a049e98ebf269e4f12bbed6b51bd2352412299bb2f626af4a068cfb12aa660c4aa959312ba23fc3f886c12efa3eaa950d2a12b1e4a9cc2f91b6a557617c95592af31fe49f48719116b3775ad412283871f725a8ca5499bb05f257cc12d9ac1305e0c74ad29a92b377564c4ae96b5048a52a46a48fb912ae254c22d88ab12aa124c1c399bb305e56b418e95a52f564534a4395852a4e19d46f95585ad6a406cac2871927ba45eaa43cd49337633ec4a988ab2b262574a43895511fe124ca0c8be72d5e197c973867527f248cc7e49021119a4c72d60c95712a622acac9895d290e25542499ac131164d0cbdc84bb119a51b4b6e931d0fc6534a8a6c95511fe124c34295b5203610f421b858d0b2e53448a68eaca833334c6418bab15b62bbca5f8fa917824ea494092a529c2385c7e096bb12a62dc45af941928265a6ccaa8cbd27c25d444aa95932d6a63acc36989b2b563d3cabc92cb30be4aac94e92af259e63fc6738ce9281649f43f1952f222d66ee56d928117565a6c9528aef297e3ea4a708bc12752385c7e09955190633ec5b8998b12a6564c4ae89550926334c69d90e333766474b0a91c923162d7c5f3986d1d7e5accaca92a7255e63fc93e91172dd65a64ad559bb97563ea45e093a912aa6164a0c8be733762d7aad6d6b5048a60f47e280b92b59521e4aa94873072595cd438958b0732554ac9895d12a660e4d439486b073256433a84b92d213a46748927cb50f5ad41229a86a90f2554cc18955290e595c4ac959312ba5ad4122881112ae079cc1c97b1281a33ec47f8493070e64841b78de9357a35248f78fab305e0c74cca95a51e5200fcbd48df3289e5a8409098fcb2f7255434281e7092665ec2a594d7223253ecbe396789f57564c4ae91ef23161fc456d895515de52fc5af8fab25022eac9528fa929c2595c5f398431906647494395e112b2255c0f388ff19a65ad469d999121c63d44360946d21c24a64aca92a7255e63fc93e91172dd656ac9e98ebf1f4659f4382992eab5b56b4b5a548792aa660c5af959312aa254c57796b5070e2eac1228eb930722f04a4399cf32b22f9ace7d59312ba25544a999cf2d6a255c5e08adb15de52fcaea8ded2be632f49408bab254a3ea4a70969b25162dc4a0c95e119a661b4aad99a5212a45526f6cadb12a62bbc5b894bf2832320cc8e928117564a947d494e12d364a2caf096b5048a33ec4aa95931bd23ee46a48ded224660f47e2949117ce02e4c3691af1d7e34ecb8c90e32d49) (q (ReplayFast.packedGroup 6 0x473c7f3874e9efb564cd22895d2be620044ad96b51f8a40e4862895330263df2d07d5931002683ad22da4531ca564ad22d5f32b2669149cf8952b48b564caf9939f2d6a0914d22945312a24ccca565a45ab265ad45b995f3048a604c36b9a452f624b52d22d6b515b66914cc594bf15de564ca9f903917ca091416c95ff232e2f044ab9813341e3524bf095932d6a54fc81c8be515b66914a5f8aef3316608cc2195f3190664745ae89511756666475f92811f52477c7db995530164a6c2a590e3048a0b64aff867519f65b1c69d9595254e546465f907709261e3cb0b93f907d245749889237102e54e2bf0d5932d6a54fc81c8be515b66914a5f8aef3316608cc2195f31906091416c95ff232e64744ab8b5d178225445d599991d7e4a047d491df1f6e6554c05929b3026683c6a490e319f65b1c69d9595254e546465f97e12c2e4decbd6931f26225cf2a8ccd3b12a233ecaf996b52a32637cad596eb222e49ecc7f8f7d1c1157ceaf998e52b2557ceaf996b4b41f564c7399a0eb54f39144a859899ce22264cc45031a0626a9a9d4cbc119064ea4c2c941330054006b8c9000b0bf617c88b940524f63564a8298fea003504c800571b92a61a44b8d58cd88b639ecc669582a98b50e44ab94c5030241fc0e580af038e07ac0ee977722fe620c72283190702094c12a837330ca0fa4d30944134f2256cbda95032bf25b341a19340a2ff45fcbbb94c512ae41fcb6a93fb12a6116c4558181039602bc0e38f653192583cc648957298a060483f81cb015e071c0f5917f048a52a4b518fb92a6638acc1b832f1c9a69341d48f9b1f19583e9cf83e92c1e5fa4ad1917f12a6116c45580af097239ec75292f32b061bd4a4255a392b61b04ad192dd0dea0954c949a8d24b25794ad1895b2bf25fb4bc898cf25e65b7c245872b086a5c52af2cfd120a257941b398a1010e69247a280c72a9e542c88d592988b622acc94985b2fb94b768bf895312b64fec22d88ab015e493c16382c520224b74369911f2c0669ec282848b1d3e4e1ac64d17f12a622ac4ab94c5030241fc0e580af038e3d94b6a97770aea58544ad84b9278639ec37a971a9ccb254482b8e65354d41fe83f895112ae63244ad98652c2963264ab98c904aa4b0ac64c0af278541fe4a8895720fe63244ad92c52c29632605798c8a0ff45fc4a9895120fe5314bbb84b90bfe15d44ab8181015e3b744558f7b20623c8ca12946f0bfe2544339917f12a623f44089454a84b256c47f95f909164e8c90998051fce0fa4a1286912aca1bd4ba4542592a622ac22d924f1dea5092d36d14134da4852a62d4c5049a50daa81d17f12a6116c34888ff0aea19cca818fd51ff61644b1c54c5a2fe5ddc9fd895d298a586c4a958cfa5ba256c36088ff319e545c24599eca98b5ddc057917f12a65314b7b88070d22116c45593fb20221b4c3669603285a197499d8ea12e2d67b637999ed292d4b0e4ae81811fa24b0c8795777a2fe255c05797772c5a254aa12c953284a46a48648f65226550f6a1e8f78b54f6a9c791556592a6175cab2500199a632f48009288b3131104cc457f799a64284bfb5803a316600a8bfc9571d3602bc8bf964b02fe4b6c0f3900d01a20b1aa2ac54b28aa226422091a0accb255c087834d2cc94e869d095892be65ad29d0d58927425ad498c9a29063a56947e253a1a74235245e089572a262574408895511fa438c69d8c832b26245cad68cbf2b122b6c9408bab2d364a94b5a8cfb048a535457794bf1f5253849d4919d2b162dcc7b68fc132aa4c7445697b12d9225445ae978f33ca66ca98ecadb25022eacb4d92a512ae535457794bf1f5253845e093a92a2625544ae88fd274234ec67d919d2b163db47e0995516e6352440890e32b261b5c64189172b5a32fcac48861263a3fbc76393572a2625749d09593122e4c7456d928117564a944ab94d515de52fc7d494e117824ea44aa88fd19f64674ac58f6d1f823524a068adb25022eacb4d92a515de52fc7d494e132aa2dcccc595932b125ad416c824512ba25548718d3b190656b465f8fc52cee40e493293e1323a3a4497f93c4a6af25445ae99b3b3664f84c8e8e9126ae2f9cd0186532e4d3a4664195193016637c94d8e90ab1725744089593122e22acac597332a5251fc22d931d0b7e5dfca7d8e8331655356ac496b5016a3f128cec953273e564a9d0d3a1069656248ce96b4a7434e84a89895d1022255447e96b5048a3ee44a8854b06da5354cea93692c225e3cac98917263a204436b895512a2152c34288fd2d6a200437e8e8b1f5e5d14246849d0c06409c8159118a743544c4ae881112aa23f4ac996b5048a3ee49d0895112a61a142a597b711363bccb089017086e58ac76d947eaf6f5ad412294a6aa27544cac496b5079656b4ac982452f6d544eac496b52be6255cac496b52a7e02e405b90f32a265934ac496b52a7e02e405b90f32b26060477e895533a660f42a582d9048a0b3c40384bb348a66144a993a129aa4c7497fc8110d0a4bfc7eb59859dba564c83188110dae1a14cc288ab08b6672c9d5874f244e44e4a12564dab125ad4a9f80b9016e43cc122964cb07b5624b5a953f017202dc8798951048a5932ad6d5892b5a564cc1e895d122e1dc436b99af320256d44aa88ff0d0a124c2a588112232522444e9593122e) (ReplayFast.packedGroup 6 0x623c99d903f24b65e12aa6d20d12aa498caa699911f9e578c4379929112a50f44038deb1e8e6072b68ce9b12a943968729683ad065b44c749187100e50e4d3486c134b223ec408845b2ace67547228838ad075a0c4a956d1b1d2461c4038ec93382696478b9a6911f657e440893a112b212e41b5968312a61a4422d992d2da267049d089590d2263a48c38807287241cc76e9a690d82696447d8811097215fccea8e45207e20e4885892331955b4645696d1280d5a0e74d8954a1cb6704d3498e90d8223ec764881127421bd4129824d26a64b6c9ae8edd1e5657e44ac84b921ca25547a296831d3617fc92c895325ea659ca3288ab119e44a2ce0da6931d21b04afc99c124aa67049a986f534d263a43609a591e2e23ecafc8ec910225c34a9499412d621fc4ca3925d2fda0aecc88953728865534aa8906aa4ab4b6c92a87f12d0554a612693530dea69a43609a591e2e23ecafc8ec910221b5ca94920d12aa498caa68e9b243264d44a99443323554a67a681092a52254ace0d8e901465ca2b97da59113269a436088112e5e67044aa5a59b4d26964c744f1792aa63a416e9a692bf220449d0895909723a6c2ff8f1712a6696436091911dba22ac1f496b11cca1a4422d9031119e2444bea92f925ea19dc80e949b27466984d588f47343e6152818d1911d923a6c4a998e905ba5ac49cf93a112b21a44d348edd34b2399425c905720620fa4afc8f170bfe23ec408910b124660d440387fd230e4d4c1e08ff304f20dcc78697131e8e3c746f558359d36254c455845b0d220fa482b86c1306a4ce4282901120f667242a99a61055e64a4a4b9ab0a32350e4c745a69b4d23a6c4aa5a69b1d250e4764895316e269a45af895131d2256c6ef8cbf19f6438c9d08be512b2352476e919112b663a416e9422a3232bbc890919131de40eca14933b1e5655248798d3b1ece25545d58c6f29c24e7cc219955231663b4aca9719254e56acc2f93a92fed40ee4a9845b274225643488ec91156204425c9819207648ec7a68ed5285a63a4aa4895b10224e844ac8807230e54b49a9832f12aa68e42ff8fc3241a5e84b8f542da85a61a446a88cf230950b64a986912859377e6ef8de1252169a69d09a691d362552d34c9590972254c3489a6912a94a4612a92909d933b24c74824d286d3b26764959309722562764cec912a6529c4aa8f23064a6a9c22d909d2a9223f4a4e88ad34a2527445689551d92529c84e954911fa254cac989590bfe3c8c9b1895112b66a9c22d86f526a6533c796902f3496498cc8b8e6130424dbc84e95931d926a9c4ad8953294e25547919353299e645caa4949d12b20c94d2586f5115a19d44aa8a03112a223c93188fd12a6116c4ac85ff26c62544b4892012a463864d3688d91d325534bc38f051bd54dbe33a9691240238649b7892311b24454b35875327ba3cc488e5a51a30e201cd288ea50a126754b22885f30fa4daa782cf052879645e76494a712aa4274aa4895b2b266a9c1229353299e5274d259263072e0e444a989590bfe3c8c9b18951322e0c9479683650dea22b447e845b07ce51dc50186752a4669b49b784d109a644aaa3bc8fd12a6116cac989590bfe4d8c4a894a728ee15fc8d5903b2c6a5c6c91d91a52a3e20c4403880102e61c34b499848a93b255476494a7213a552447e895b12a66a9c22d959312b217fc791936312a20c941b59353299e3cb4d25949d24c65f7c84e895b2b263b24d53895312b225542ff94a71e464d8c4a8832506d64d4ca679a4b24c65524a4e86f511fa546c24184991d6248c2a8dc8fd11565914cc8951b310e212cc8d57dfa8ee15fcbef8fc3301258d4492949b310d3ac67588deaa13b6a9c76489532b2625644aa85ff294e3c8c9b18951064a57e447f909d26a65e64cae8fe1299e5f3c1b9949d0d82692c0978123025a554c50a9876b2bb65744aa5aa792aa529c718995c9e47564c3488958ac6b23644709184b043564c4ac88013042580cb1a8f229d933a6c4aa509d864a4274a53836b115a3b24d538807230d6a9e4a9845b10be4042a4bd4970dfe3a643d14ec9864a3b24456836a9d934e844ac8ec9354e3a6c4aa4ec987ce4e844ac83252bf223ec7648e9b12a93b264a994a73132606422d86910aea15f41b5919f33aa4d043608ec9230e201cd2886d912aa582c26095cf25be122c72093071d2609d477a5aa792a660642ba9aa6ac171b0447d95f928ee525c79192632c163cbcd25996e9deb3c9c77a9212a317462c6418c6f19a65aec94c96b321424ba29d0c955298a4e82a53da4512a9564e9ec94c512a93a6e74d9a44a7b369144aa4e9ba98a3a6c4ac58e992aa6916d2284b927422562d22da4527422562d22da4531d24f64ac958e9b1d2529cac99a4512ba418cc74895b0cea5ad41228efb0ef23f1499890392076488c7b28953073659941b554a792a25ad41c38245294d63a6c74895b34065ad47be837f048a0db4d22895d2be641ccac988010bfe245c36b8817302622ac9a6954508b63904d04892330ad604e7be96b506fe564caf98801348a257412286d712a6604cd07935b239d680ed018950b1d3256cb5a824531d1680eb5a83872b2669144ae90632be641cc40085ff122e091436b8efb34061de44918fc5207249e44a998132f62683caee988d0e9e21cc89d9054a39f))) (q (q (ReplayFast.packedGroup 5 0x38c67189a4501465ca412a86f530d64f0c4ad87f11d36254cb5888ab0dae646c7ec8e7312ae154cbfe91609fb33a6c4a986f511561b5cc8d93c312b63f644ab98a11e8a5ee2b58d3c31c62255cd2280a32e520954c3582fd12b61fc4b58923d07d241449a998a12a86458496d91072fd24f447a280c9018e205c1b386c12f724dd4a854e31a786256c71893a128723a6c4a99a5912b24cecd2c89591d36254c93798f09c635d2c9e1ce9b12a622acd2c8959278649bc74d8953348a38c4862869108b60b7425c8e6d32e619d4b168fd11cee1d6435e9755319a4f7493c952d059e121ca9182452f2a226ccf94fd19d36254cd2c8959348a1a4422d8fd10cea49bc6f584cd21f61524a2386229bd73a6c4a99a5912b26914718869108b612e47e8867524de37ac8a09a5912b249bc33a848d1d4e3e7a8a0d1411e4d39b6cb99a4534b225649e1926f2c5a3a6c4a98e6d1ce23cc422999891c6212e434898f129e6144ca6f97850b52201c73d991b2a5a030c06086d923f24e4c0778ff8b2e769147189a450dea65cc74d895334b22564b16845b0d2212e46ef9187100e537c75291af348a461c40393c32692226cd155349a692404436694d2a35f0e048d7836ca787255c9e19a451bbe69644ac8e9b12a622ac22d869107d24144a9695bf100e0b0c0549011267243cc36c99c92e7e09ccadc53c3b48a0b74d2c89591d36254c26293c305961bd4403905734b2256474d940f12a558b674d962d12a5462e6418c6f23164004aca92a7309a49f2c50d051314263a2cc4ce6d33114d869b09a45298a256293ed27d31124aba93cda5924f1534ea69895cb45768ac4ae58f1b4b263c293ed27d31fd6966a629a44a4fb49f4d2c8e08b4d36964d34561bac362572c44da59311148f6d2c923ca0a369648285107b4b2441a8b0da5922c14246d2c9090ae7f6964b9f5523aa462572862d0c512b950e63bb895ca7431dd44ae4fd191fa2572d34da691fa2255ad34c95d048a0b84196832f26ba0b1ad2cc95734b23a6c4aa5a59b1d26964d3493a112b2254ca1c8edd1cca2552d2cda591e2e69a447d95f910224e844ac84b90d82670487281852d061bd4122907307d20f04b6889530d22116ca9488ab11360e04c9a9713272e545cbc69ab524c621bc3f79149241a50f47a68deb233e60142f197b2aa534e844ac9683048a0934d2c90e52da2254cce08691030a54a41f483c11d9241cc76e86f51bce3cb4d3498e90d823c5c47d95f9102212e4a21837326824394b68895308b64e844ac8691030a5f2cb975341a6820d14d5a95cb04464ae4aa6895308b61a444088f4d1c3a618cc0c9899233e) (ReplayFast.packedGroup 3 0x254cd22895726765f9cc5091a5019246fac8ace3122424f0c4ad9a45322a4f748c3825504a645844ab53dd9d36254cd2c89590d22116c88093c3100e4f74808875935363f9c260992d1dc24cecb018eb73031448667d8e9b16e238c457791212852254cd2c89590d224f0c65e895b17ca69149cf93fb288e54549b09a69212241b440b83192c2a3524c2199551a764ca45af98ed121a1b04871918b10e663bcb0995bb325222545c28b870bca5e82a23da5912b219d4d2c89591c623a6c9fd895311561a4422d93c312b6511c9e1895b348a201c8c3895731423d14c425447b252511c91f5915b22a255ab0ac3192c29)) (q (ReplayFast.packedGroup 2 0x3a8499d944aa24369644ac912124de3a6c4a998f122423a6cd2c895912a615f49e1961aa2433a6c4a988ab2242498c74d895334b22564718869108b64f0c4ad9a4522026454196832f2c2a4d749cf93fb325224343609259351a201c927996306ce3cacbf386d30ea63f9c9c88956afcf69644ac8e9b27f6) (ReplayFast.packedGroup 1 0x95527864f641269436a7874f0c71891210dea69148c388072e961bcc74d895308b61bc4d2c89590d22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a00400a00000400000a000000004000800088400000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a00400a00000400000a000000004000800088400000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a00400a00000400000a000000004000800088400000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 82, 87, 91, 107, 122, 157, 159, 182, 205, 207, 218, 229, 231, 234] 0x4a00400a00000400000a000000004000800088400000010040000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j14.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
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
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j15.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)

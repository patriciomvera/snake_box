import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xb6565234)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x17a2744d895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xed5d33a4)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x15e27c4780f) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd55a3246)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xea1942a845)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x106e0640a)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xc6d8623e)) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1322240c809)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xce19431843) (leaf 0xfbdf03de)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2744a815) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe0dba372)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1de39c578a7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x111e1c268)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 17 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 24 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1021e434839) (leaf 0x126645274))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x5702e)) (.fork (leaf 0x14227c4781f) (leaf 0x148860))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xf4de2258)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ea3cc59873)) (.fork (leaf 0x12e25449883) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdbdb035e)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x2023e440879)) (.fork (leaf 0x1722c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x19a2744888d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xce595242)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14e29451883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1025fd260)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1422644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe6dc6250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11762744c)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 19 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33857) (leaf 0x12363f272))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xba56d236)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x2023fc70881)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf0dda256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xd85a9248)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xba16c2a853)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x109e0c416)) (leaf 0x1b2354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe15c0f817)) (.fork (leaf 0x1822844f891) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xfedf63ea)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe3dc037e)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba354668c5)) (.fork (leaf 0x1da2f4588ad) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x114e2226a)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 22 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d239c64869)) (.fork (leaf 0x12622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0xba14426845) (leaf 0xc357f23c)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x640a813024043084)) (.fork (leaf 0x13e25c4781f) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xf8dea25a)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f63cc698b3)) (.fork (leaf 0x16a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xdedb624c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1348b8)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1da3345686d)) (.fork (leaf 0x15e27c4888f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd1d9c336)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2bc1f82f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x131832)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x101127) (leaf 0x2023e4748d9)) (.fork (leaf 0x13e2744d88b) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xe9dcc252)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xb255d2b8)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2b5))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11b62f26e)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 9 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [23, 31, 87, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 0 5 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb8569236)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xeedd63aa)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1de39c6786f)) (.fork (leaf 0x11518f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd65a5348)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x108e0a264)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1d638c6586b)) (.fork (leaf 0x11e23445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc8589310)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844f89d) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12f82e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e27c4c897) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe2dbe37a)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1622b45588d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x113e2026a)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13b846))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc157b2f4)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x79072)) (.fork (leaf 0x1be27c4d88f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x12d8aa)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc718d3)) (.fork (leaf 0x1a625c49883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x10de14426)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19a2744680d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x122894)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x7e0dc17827)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x1035ff260)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe7dc838e)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1f63cc758e3)) (.fork (leaf 0x17e2bc5382f) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13783e)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 121 [123, 113, 105] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xee19c2b837) (leaf 0x125643274))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xbd5732e4)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x85)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12c828)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f63d4798e3)) (.fork (leaf 0x16228448889) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12581a)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xda1ac32863)) (.fork (leaf 0x1d22a453889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x10ae0e41a)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x15a2744688b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0x121812)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xba16c0e81b)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1005f93f0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x144858))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x1288a0)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x1a233c668cb)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x13683c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xda17426845) (leaf 0xc4d82302)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x12620c09803)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xfadee25c)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e638c69873)) (.fork (leaf 0x16a2744c895) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xdfdb836e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x19e27c4788b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe615429813) (leaf 0x123896)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xee1cc1b833)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x105e04406)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1762744d88b) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12a824)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0xb4561234)) (.fork (leaf 0x1622bc568a9) (leaf 0x2bd))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1388c0)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 24 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 1 2 (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 31 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ea1d42a835) (leaf 0x139842))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x11b806)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x10ea1b)) (.fork (leaf 0x17a2844e895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xeddd43a6)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1de3ac6786f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd5da4246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xde19c27847)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x10760740c)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc758730c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x19222424809)) (.fork (leaf 0x14227c4e891) (leaf 0x14a864))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xfc5f13e0)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2644b893) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xe25bd24e)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x1358ba)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1021f42e83d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xc05792f0)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x6a054)) (.fork (leaf 0x13e26c4b88f) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf5de4258)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1a625449883) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdc5b1360)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d22e454889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x10d613424)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcf597242)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0x14227c1081f)) (.fork (leaf 0x16629451883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x102dfe260)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b22644a889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe75c738c)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac738e3)) (.fork (leaf 0x1de2fc588af) (leaf 0x15787e))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11862926c)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 13] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ce38c638a7)) (.fork (leaf 0xee1cc2b837) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbc5712e0)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x2023f470881)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1478de))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf1ddc256)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x16224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15422815) (leaf 0xd95ab248)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xee1cc2b853)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x10a60d418)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x15a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xee15c1b817)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xff5f73ec)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x146685286))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe45c1380)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1de39c678c7)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1021c437869) (leaf 0x11562326a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1de3b47586b)) (.fork (leaf 0x18622c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xc3d802fe)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x12e82c)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1f63cc59873)) (.fork (leaf 0x1aa2744a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x110619268)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e23bc758cf)) (.fork (leaf 0x19e2bc4888f) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd2d9e33a)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xea1cc1a833)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1646c1580))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x105603262)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x13e2744d81b) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xeadce252)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0xb355f2bc)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x11c63126e)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x12263d272))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb956b236)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12b8a6)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fe3bc678af)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x124898)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10960b414)) (leaf 0x1e635c69853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63ac658ab)) (.fork (leaf 0x15623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x120890)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844f899) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfe5f525e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x145683286))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xe35bf37c)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622b45288d) (leaf 0x1548f8))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x11462126a)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 22 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3002043f07c0f01c030040) (leaf 0x128649276))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x11e88c)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x610a212422843084)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x10e615428)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13e2444788b) (leaf 0x13f84e))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd159b244)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x7e0ec1782b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x103e00260)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023e47b8b9)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1298a2)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xb155b2b4)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21d439835) (leaf 0x11a62d26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 32] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 26 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 9 4 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 0 3 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e43b859) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11d80a)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x87)) (.fork (leaf 0x1be2844f897) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xf3de0258)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1a22c448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xee1cc33863)) (.fork (leaf 0x1722a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x10c611266)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x19a2b44688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xcd593242)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1c22844e891) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xd219431845) (leaf 0x1308b0)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe65c5250)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1de3ac678cb)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15687c))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x116e2626c)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1f63bc758ab)) (.fork (leaf 0x13224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x11f88e)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x18620c21803)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xfb5ef3dc)) (leaf 0x1be33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11161b268)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1de3ac738af)) (.fork (leaf 0x19e2bc4788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd4da2246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x20230440841)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x106605408)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x17627c4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xecdd2254)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xb5563234)) (.fork (leaf 0x1622bc56891) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x11e635270)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [101, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 24 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 1 4 (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d639c71863)) (.fork (leaf 0x1ea1d432835) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb6d66234)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14685c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1de3ac678af)) (.fork (leaf 0x19e27c4780f) (leaf 0x140850))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd55a3344)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xbe15c27847)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14d86a))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x107607262)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de3ac5586b)) (.fork (leaf 0x15226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc758723e)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x15222414809)) (.fork (leaf 0x14227c4e899) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xce19431823) (leaf 0xfc5f125c)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13e2644b893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12781e)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x111e1c436)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 10 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645488))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xbfd782ee)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x6704e)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf55e3258)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63dc798d3)) (.fork (leaf 0x16625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdc5b124a)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19a2b44888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xced96242)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1422741081d)) (.fork (leaf 0x15629451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1025fd3f8)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1722644a889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe75c7250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x17e2c4578a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x117e2826c)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13a844))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbbd702de)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc60881)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xf15db256)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x14224446889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xd8daa248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbe16c2b853)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x10a60d264)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x13a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xcad8e240)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13e25c0f817)) (.fork (leaf 0x1c22844f891) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xff5f725e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe45c124e)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a))) (.fork (.fork (leaf 0x108a0f) (leaf 0x114e22442)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 22 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d239c54869)) (.fork (leaf 0x14622c41803) (leaf 0x12964b494))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xc357f2fc)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf95eb25a)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f63cc69873)) (.fork (leaf 0x16a2744a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xdf5b724c)) (leaf 0x17e2bc4f83f))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x10fe18268)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd259d338)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x7a0ec1a833)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1318b2)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x107127) (leaf 0x2023e4748b9)) (.fork (leaf 0x17627c4e89b) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xea5cd252)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb2d5e2ba)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2b7))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x11be3026e)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e63ac718a3)) (.fork (leaf 0xf21dc2b837) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb8d6a236)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14f69752c))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x12b826)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1de39c5786f)) (.fork (leaf 0x12223c46889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x124818)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xde1ac2784b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10960b264)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d638c5586b)) (.fork (leaf 0x13623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x120810)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7a0d40e815)) (.fork (leaf 0x14227c4e821) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12f8ae)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe35bf24e)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17a2c4568a5) (leaf 0x154878))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x113e2043e)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x11e80c)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2102202402803004)) (.fork (leaf 0x13e26c4781f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdd5b324a)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1da3345688d)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x10e615266)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1da3ac6686d)) (.fork (leaf 0x19a2b44680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd0d9a244)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xde19c17827)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xda19422825) (leaf 0x1035ff3fc)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1b22e44c889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x129822)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xb0d5a2b2)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1378be)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 26 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 2 (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ee1dc33857) (leaf 0x125643484))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x7)) (.fork (leaf 0x14227c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10815d) (leaf 0x12c8a8)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f63d479873)) (.fork (leaf 0x1a228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12589a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0xea1cc32863)) (.fork (leaf 0x1622a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x133836)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x19a2744688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121892)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1822844e891) (leaf 0x14b866))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x130830)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1422644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe5dc4250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x185703604))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1368bc)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x18628c41803) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11f80e)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x14620c11803)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x15a6ad558))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xfb5ef25c)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1e634c59873)) (.fork (leaf 0x1aa2744c895) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xe05b924c)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d62bc558a3) (leaf 0x152874))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x110e1a432)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x13e23c4580f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xd45a1246)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1722dc1c837)) (.fork (leaf 0x10e1a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x106605262)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17627c4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xb4d62234)) (.fork (leaf 0x1822c4578ad) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x11de34270)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 48 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 31 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21dc39857) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0xb7d68236)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xee5d53a8)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1de39c678af)) (.fork (leaf 0x10d18f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd5da4346)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1328b4)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc7d8830e)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822844f89d) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xd619431843) (leaf 0xfcdf225c)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ae2644b893) (leaf 0x144681286))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xe2dbe24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1da3ac568ab)) (.fork (leaf 0x17a2c4568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x11361f26a)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc0d7a2f2)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x72064)) (.fork (leaf 0x1be27c4d897) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x12d82a)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f63dc79873)) (.fork (leaf 0x13625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xdcdb224a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15a2744680d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x122814)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xea1941a825)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x102dfe3fa)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722844c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xe7dc8250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3cc738e3)) (.fork (leaf 0x1622bc4782f) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x118e2a26c)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c53867)) (.fork (leaf 0xfe1dc2b837) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbcd722e2)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1a224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x20238440861)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x10ae0e264)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x19a2444688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xffdf83ee)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x16e27c4b817) (leaf 0x146685508))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x128820)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x115623444)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 22 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f63b47586b)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xc4581300)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x11620c05803)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x12e8ac)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e638c698b3)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xdfdb824c)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x110619430)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e23bc678af)) (.fork (leaf 0x15e27c4788b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x123816)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x7e0ec1b833)) (.fork (leaf 0x15a2a452825) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x105e04262)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1762744d893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xeb5cf252)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0x11a804)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2bb))) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x138840)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfe1dc39837) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb9d6c236)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf05d9256)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4748d1)) (.fork (leaf 0x16224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xd7da8248)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb215c2a853)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x109e0c264)) (leaf 0x1e634c49853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19626c45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc9d8c240)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xea1541a815)) (.fork (leaf 0x1c22844f899) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfedf625e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x145683504))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe3dc024e)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x114621440)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 22 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f23a473869)) (.fork (leaf 0x102181) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xc2d7e23c)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x2402803004003004)) (.fork (leaf 0x1be27c4b88f) (leaf 0x149862))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xf85e925a)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1f63cc71873)) (.fork (leaf 0x13a2644a893) (leaf 0x142854))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x134838)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2444788b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb615429843) (leaf 0xd1d9c244)) (leaf 0x1161b9))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1622bc1882f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x103e003fe)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x2023e47a8e9)) (.fork (leaf 0x13e2744d893) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0xe95cb252)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xb1d5c2b6)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x11ae2e26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 63 0 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 0 4 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e43a869) (leaf 0x125e44486))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x5602c)) (.fork (leaf 0x17e2844f88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xf45e1258)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdbdb024a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x2023c440871)) (.fork (leaf 0x1d22a452889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x10ce12266)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15a2744888d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc214427811) (leaf 0xcdd94242)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x101dfc260)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1b22644b889) (leaf 0x148689288))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe65c5388)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11762726c)) (leaf 0x1c23746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f63bc7586b)) (.fork (leaf 0x15224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc658523e)) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12222408809)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xfbdf025c)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xe0dba24c)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11161b434)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13866927e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd4da2342)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0xba15426845)) (.fork (leaf 0x16e2a4538a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x106e06262)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1422744d895) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xed5d3254)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xb5d64234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x11ee36270)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 6 3 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 21 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(prev h 10 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x175a10ac215041e0df2291c91f08c617f42ef451d91ca1912284c3b90c4615cc2b645078386051c0dc45059242162c2f54503877215cc2d9856c837b04ec0de450185be0b6c1d2412382462482275c805100e0e5a274c33f07d113963de84e4850f0a1c144837c89cf13743d684e58f820eaa271c9210bea27042f744e18ef61dfc1cb44df850a0a0c1be44dd924a1ea418a87ac88df09cc137837c84f30864237427784f209dc1be44db84a609541d244d99bda37f2220c441182113362208c0e898f110460644c18882302a255c44118110ff61fe8b2489530ff459144a787fa2c82252c3fd163d128e1fe8b1c8843108458b44a188422c5224ec4211625126e2108b10893310845874427884e2bda24bc42715e912562138af28927109c5784491884e2bba247c00b15cd12362198a94891710cc549448588662a42241c433151d11fe07b8a6e885b10b452f447d885a2972217c42f14a110d62178a4e883f290421a841f146511e621a8a2e88eb24642bc4473923a121201ec917007911be18382f488a709fc1be444f8b0a17ca226c9230776112e1028244889317e42ba85dc888f15442a98934888b30a46158443840e248a220cc050002301a21fc6530caa195c32c83ab087b1dc43ba89348877048449044399012202c1cb4431923e17744d385da8853299c5348071898201c4492442795d60ee4576442196161644586441d964e2ca4202c109123e16bc49043fd96320f1c58d40f995b22b5c4b18aae818f031c561400b80162b4c56183ef001610942198ad301f22a1454a8aa7001610cc07b8ad301f22b5455d8abd155e2a8c549843915010fbe54c8961153503e65618a7712a629e2005c43b01f210cc54b8425151210c453a842d14ca10141fe841d0842109c1f7800b1bf637e44fa400b8016280a1f7c3ef1421109e2138a1a88431084514441d883a28e21fec3fd149110162148a5681f310cc21280f7085a10bc5558aad15362a545428a8714f229c452f8a51087a107c2028a31146628b451080f9143d10f65208525147910ee219842501ee2afc5608aaf086e2a9c54a8a87087329bc533894d14d110de5578a9912b62a6a21ac435143a0ec450f4435880a2882219ca8b07822a32212c0f7086229ca07bc433086a109420f84051486291451e8a31146628b451080f7143d10d62178a52886710b45304431886210bc2148a54886310b4531442f9496000c526442d94b20ed452d442987fa109452343fd883a0ff451b441d884210745134421884e108450c4427884e10a46fc8df713e510a60058a00884f0fbc507442587fa107c51a43fd883a0ff4512441d8842107450b4421884210946fb8df513e1109600589fe88430fbc506441f87fa101451143fd883a0ff450a441d883a107c6fa8df313dd107e00589fc883b0fbc505440587fa284c202841d1be237bc4f5441d801627e2202c3ef140d0ff61fe84051be637c44f64405801627ea1feca0907df246c502400b922e27da004c009134a002a1f6c0091346002a1ebc0091342002a1eac009133e002a1e7c009132e002a003c00912fa002a002c005128a001a1e3c0051286001a1e0c0051282001a001c005127e001a000c001127a000a1dcc0011276000a1dac0011272000a1d8c001126e000a1d5c91d123224c21d2c91b122e24ba1cbc919123a24b21bec917123624aa1b9c00b122a00221adc00b122200221a8c8f300150cee477800a8673223c00543378dfe001a194c6fd000d0c9637d8006862f1be400343158dee001a189c6f5000d0bee379800685e31bbc00342ef8dda001a167c6c700050b063628002857f1b0400142b98d7a000a15ac6bb00050ab635b800a8557169400342a78b46001a152c5a1000d0a662cf8006852f167400342518b36001a121c599000d09062cb8006845f1654003422d8b26001a106c5690005082e2b380028413159400142038ac2000a0fdc4eb000d07b6274800683c7139c00341e189ca001a0efc4e3000d0776270800683b7137c00341d989ba001a0ebc4db000d075626c8006830f12ac00141858946000a0b6c4a10005058e24e800682bf126c003415d8932001a099c497000d047624a80068237124c00341178922001a08ac48f000d044e24680068223122c00340fd889e000a07dc44d000503e6225800281ef112400140f5800e111c00240f3800e111400240f1800e110c00240ef800e10fc00240d3800e10f400240d1800610ec00040cf800610e400040cb800610dc00040c9800610d400040c5800610cc00040b5800610c400040b3884a0022055c4210011029e1eb8008813b0cec004409b8672002204cc3370011025e1058004812b078c000409383c20002048c1d90011023e0eb8008811b03f4002408b81f20012044c0f70009021e07a800480ef034c0004075813a0012039c09b0009017604c800480b7025c0024059812a001202bc09300090156048800480a7023c002405180ba0002024c05b000900c602c8004805f015c002402d80a60012015c051000900a60178000804f00b4000402580560002011c029000100860028027000d007e0028025000d00760028023000d006e0028021000d0066002801f000d005e002801d000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2a9220fc4850e861d14216842f0e82107a3a2c42914d91d0e2af8a7c8e83248c3a08a3d090228ea3a0c921147a013c51d400797ee001c5fc473f987a001461f473d9246312c1128c4c8e77344c19a8d1487eb36444358d928417249c1058dbd07ea36ea105c20b12511ce66ee83ed1bbd12366f280091bcd122e23f8aa9091a157c2128a8488ff122c39c842908fd1ce62af8a808e6f2ebc0d08bb08abf29dc26b8a788ab32b5c56c855f0ab20eaa39ac06900bd1cce1e083a48e6307f410f81e48e5f16142f8471f8fc61f7449a471b8002085c38d471d83d60a6a38dc1e903c90e2e6b7838b1ae11c66278845908a11c5e27784f1072d1c5615a83968a0b14141cb4713924a1c444f087ae8e231e9c49245ef9242174411785ee8e1f01f41d2470799b2336c37187d912491c1649488bd13c22312229c27b08a50fd61fa892687c70f8c49440459246136c1d280450ac11ba649488e10ffa22f22ecc5d9123d14e629c86e90e0715141d54701816e0cb417b46ff827a04fc1be438187020e0c1d246f986b20d5c1be46f78ede1de41d546e98a72075c29a46bd8f522492359c3f1068a0fa2309c191074918363ea87db075517ae0b8894b02e917462f589208ad310542e84553896a1432200c60f0c1624d2090c60d0c2624d2043c92112461afc1e185ed048a048404b808707490926379858f11c613ac40c420b9b7636f420088d51249081e2f989ad0be100e63e687c9075500de1ff829a805325a40924027904e20ac49a4025804a00a43748027125209f4179403189761b54492402f90021ffc1cb402780461ba401480310ac200bc37480310052008c2a983b1004e00bc01186e90de613ac2c788e3006200a440c8443049900d61248922804f00bc01280230dd200a40138039123e00c40de8923049a1584124888b088600d42c2856310d218a201ac91f10d200a43748031004600bc12685610886248c124888b006a00e401280370ad2009c48f81bd00060ec42b386b30756082c37c8027004a008c01a80390052000c01b86e9005e248c018856104920ec448f81bd0ad2159c126844311161acc1d586b104160ecc3fe88230d7a16b42ec85fb0dee0fb447b890b119e081a37ecb6116ed1bee5d7819517611be6358891f0b5a1ff42ec885b104617ec2ff88f70def236446e8631126a143c3b584ef0e4a1c241cb46bd8bfe1db444946b38d7a15aa333c5a70a0900be48f8869005d18c62a385490d6500be49086e9006200a4011802f124609342b0824907a2110c35242078daa2492017c921004a008c3748029006a00dc2b4891f006200bc01c8003004e199c37b86850d2606d40db86310d5e1be4491824d0ac209241e8820711c61ff441186b10756077c37d46f9804a008c0148027000600d401c802f006200dc48f86e90cce248437b86850d2606d431881b70d5e15a41d88923049a158412483d1040e238c3fe88191046163435883ab0a861324289864b09de07ec17986d5072e0a0437c89248df7132432546f98d9e1eba37bc5690ad6248c12685610492081c1e888e30ffa208c35886bd0755199e49089230cce072c356458b8f622492105c58b041621f435c4185830a08241cb46f585720b0439146f38d4e133c31785a28ddb1b9c37641e383c6077c28546f187f205d2377c38d12650a5e14b891e8b2b08342ca46dd8ed61b72376c8e109d620721eacda507aa369a0dec6850d2606f4375c97703691ba619189228dcb072c2cc46679242072c49081230bda0f4433346e399b20b8466d46df9ade35c4418883307551b762a487fa8af31a142bc43e184d60f8236cc26b07c51b5617b899105e51b462d688588d8f32ac66046c59a420f3c69146b79b8e1ada361c27d05e51b061a283de8ccf21a43fe86668d7b12ec35e89248d7f248c1e182488d7b099c17946bb8f1a0bca35cc2ef0d62207a2e3c5c71ba11ade2e38dce8c47188c4924335866a248a35ac5a70b161422359c8dd11b224d2358c31706521c82356c1b712e606ca355c68509e6143a177c2ef05e21c8234cc91f0d0a1a62354c4bb124a0fdc14e81f383e6249a352c7fd0d3f238c2c388188d3316dc128c91f0bb209442eb46298c52247a2b1c81b13ce207a0f0c1e10ac50a5e15282970ba9199e2db890310b5158e2b183aa845b08b448f46638646248a32ec4ef095918a615382990ba916763f582f48acb15942ce85790ad5158e2b183250e41189e1fb83e28c470a7c4c082a08ac707842b146078bf617ca2f6c9210786048a2f3c85913d2215a2e9c5fb0bfe24d21c2cd6f070a35c2200cdbb080236f22e8c14107d117263e589348b8f372c1eb8dcc8b6b163c40c45af8d4e168a116c22d045e17522d2c6350c660e5a2d1c8e30b1e19122c9c78b0b25168629a89bb0a6d167e317862d072d167634284f30a19166e4c982f4830f061c1cb459982a606ca2cbc5ad10bd165610185d68b271e241cb4129825224822bec64f139e191a2bcc693028e06d22bbc5eb138a17b22b5c50d1376142a2b4c7eb05ed06f634981bc8acf247c2eb89c50ba915963f287eb124a09c417a4563862a0eaa273c4e712491586491824d130a09222a9c92311160922126c24d12451546315892888470f5c2114541865a248a06ec0dd124d14c648f86850b6e1492293c6cf0e45149648f846510d2)) (q (ReplayFast.packedGroup 6 0x355a41bccff099920b666b8cec904f3354676482599ae33aa40accd519d5204e6558cc2902331fc64a480f9902325a405c4a718d111065ea8440900f2f5c2204805975a2f023fdcbab17811fde5d68bc28feb2e0c5cb400b80162dba254cac70921107e254841f154112a654e8ab487eb37541fa44a19ba60fd224bcdd51bb111e66e98dd8814b02945ab400b814a002c5ac442d88f22cfa052c7f5092e12a425080a5085a2c1a3fac47916891fc623c8b4087eb375c1fa45c79b92171a105cdb904151fbe6db820a8eaf36d43ab47d99b661d5a1eacd8f07a91f5e6c683d48e1b362c38647d39b121c322afcd870abd1cee6c2855e899b344426644c79a1e131a362cd0d0d8a1cec68d46c58d8a34a23e8ccc70f9b32cc3e5cc9d0f93321c3a4cc710e7f111462d44a7984a129a252cc210949127660e849c8e7b306424d4445800e1cf439f8c17088a30b239fc73f18811cf639e8c4e88832f9c220449397ca124a241cbe3090512ae5ef847c800f1f0c255800717ba1d245f64007800e2fea3e1cbc70f7f2ecc3decb9d0f772e243dacb750e832d7c251cb4d0933107459c449195ba10d220ec739083a128c24c8afd15b6124220ec41d16551ce656284d9953a2ac2214ca2d08511236515842887eb0fd424687391bc512362468dea87eb13641fa87391bc10fd62468de887ab0f546d183f51b310f561ea8dac8e1b1c346d083f51b2d1c361ea8daa8abf157c6cf83f51b29157e1ea8da8899b133439d8d1e899b1b1469644c7898e1cec68e44c78d8a34aa260c4c10e763462260c6c51a4d129e25384c1088a30e2260c73f1891129e39e8c56894b129425384451869129e39f8c46894b1cf462a449d893a12942228c30894b1cfc622449d8e7a314a24dc49b093a1114617449d8e7e310a24dc73d18a11106220849b0e922fd224dc0071805124e26684930e922fca249c0071801120e26384830e922fc2241c00717fd11f6260847d0e922fba23ec00717f911e623c84a7014a2c0c24e4479883a2cba21ac435094a126c2498afe886b107459644298906157c214847d086a11e43a0434b8696249a018c0310ad51506386854105e51aa603886a881ab0ee408180e701a91d1666c8cdb0e0e1d12397c9210bf21cba02fc3b500ce017a398c0010e6101fe1da80a100fe017a1f3c92904d60fc41f3471987621c623d8c3b50106017a0f2c00103d20d040f247af879e1f443fd47ad8772040407480d48aa713dc2a946678cce24823d5c3b50cb91ea6431887310b11126224891e8e6b02c41da808104da051439a47a78a1e26cc28a4797836a25b40dc45958b2a247a35ac8070d69027e1e0809e8beb17d449043e587ca24a21eec3dd125117c62f889208be717cc49045df8bbe247a14dc29b12491b2600086c88f230f5c47a44ed878213b23c7c7af12491e363d589248f0f00040f247818f5a249224fc003093d1de61e787fa86db0db449347758772035214ec29d12490a7e14f892485470a8c49242a1854224923b8c3b500bd00ce1d88032824b0494490437586ea249a1b8c371124d0dbe1b7892681ff0f1c07f456d877215b2123c2471245176e2ed891e8bab175448f45dd8bba247a2ebc5d7123d0fb61f6890a849f093c4914245848a248a3aac8c1125112b64628928801300244874495917a24a2242c8c7125111ae4618928885f22fc49443df87be24a2215c3b509590e26004842a870f0e1c1c4893287df11ac48f40a5892a02945708ad70a962b62052c755090a2b0c1f7848515861d54052842f156a2a74241855f085211f421a874108f228ac4a38a2c87df2abc55983ef085d029654c80a515351da609d81cd037d00e666c803919b5089e10f822706f91d9e49488e30c561c123b2c683097e1442355c4650d551d8e5ad860116b91d861a4837c8ebf0024215444f924217e422745ef9242138c2f785fd07551d763e887d712691d6e43e875990b6276c42947418e8228fa242c4851595082e1058dc08eaf082c6df4755890a2b32214c42914d5157e2af8a7a8ea721cc42d43c9817205143a6417782e6259c0bb43b787920edc49947519b3621fc6ce474f9906095c642474d876a09cc39a465b975e196c5d8474b99b21f0c66d4661975e19845d8474997d61abc5f44747977a2ebc4bd8bb08e8b1f4c49a474385e6256417e43c5878a248a093c127124116ee46888cd126914d613382f88a330be44c382f2808b248c108832d008913fe3df87bb1269123e3be8924863f0c0418f82fc8917135428e447f8e161174391415b8b6616e41cb415982b605641be432f865a0cbc26a853488a324842c785d0886f03742f542ed85da1f0c49244338902092e1258922884f170c2e28396884b0ec422844218b7e16ec1cb43fd8592331203bc07701260df216cc5870caa192207bc2dd05b224ca063cc8304ca3212005c7430e8a0ff4210842d1612109c245847f001603dc212843315ce2b5c5748a99086e031c54d8ad909fe29a2063ca6f150e031c54d8ad90a3229e2063ca9515022a4c5548abb018e2b3a23fc47f1546123c07c8ab68917123c07c848b15762b440058ae88e8b10745994743966a2d1a24bc41d166110b624b8743090a2b44216848b15791d0e572848515962b0c5718ad912ca2b5a242c42d15722adc21b842f883e2a7a216c41f08fe) (q (ReplayFast.packedGroup 6 0x1f4e3a887d2908f24bc4234839925e20e2263c9c5098d13364e28d010999282e4978d388fd324bc69e44f789ee13e41cb46d78fd20fb20f9c6d703e62492075c0eb0ee92826080810506f9281e492839713fe1b3c35e45bf89e216fc4454a05821a043c1be4a0386460bca500c6a10b7a19fa4e8c78d13a21e024ffc7830f0a0e5a4fec3bd01d210ea4fdc92504ce140431149f9975e067c5d849f792061e5a4fac9290c56239424a4535861614d24f9c1c30f2d27c6471858f0c99152e56c854b15ad27be54c84f51535107e4928cb10dc6107a4f6c107039606ea22cc91f08b227ae34685d693bb073405181b888ab10a4246841d0dfa12643b18b4a884b11b422a842493b31d3c63b89d598b231824e9cc8d191e1d3c62c87489387171c3ec86b71385272e32389cb0c892436434890c8b3702bc0e18796885b166c17b400b891a2cd4216800a925f34bc4018d30891b2be406e8afa885310a4234848c925b24b44978924938b34143f58d029387376c1fa442d885a0292189c45d08fe0c4c39249b987760e9a2eec6f70ac1010e05785dc804b010c0128032936731bc63b49b1820e042442a49af91c61ff446449ab8d961b6c36442fb85f620824d2c30b05fd268e102832305a9242e485892093430e5c017858d0a05047648f839702b615cc08e4537822a057429b499f9252239448e49978a8a04cc28949918a8a1184455898d9362143a462c4c9118915262a385491269261e3b688610e5526162a184c90a7d162e4d9858a930301c425f86228083009402080328f57133c3d5497f8d1a11942b5459790d2165a425c851109612524bec10712f30744356433990e60ce44114975923e1194434815b04a125ce0f585a092e31c94189872292db119448f496b923e16b422445a183fe1e1a0afc15f0266142a2bbc4d50b4101ee2bb892080c301ec03042fb85f620622a7c40707d70fac1f4454d8a9e153449a49698442259619187428beb24842fc85830be9258e471891692c3135432845df84ba0e92209c41307d1112648f85f90aea11244d585de92bf0ea4499490f8396243a4aec5f90755256e6bd8d7d070a356c6b149598d9a1b224abcb5b026e2d7221acbaf0cca2ec220fccb9199a338a07cc41f01f210d24a9cc6118ed25465ad860916b90ba666c82e919b5237e490858510420a9c2f948bd88c622f446f491b923624824a6c4790941196649084510b1e196220dc41b082224724a5cb87171d251e49085830c9a0a942f9494583b20eaa4a1c3f307d125060ad856e9273202449c493f975e19a45d8493d99b2183466d42418c960904322493b90d2215249cc6cf0d9124de111821d06f9053e0a7815106f924c60a1814506f924be60981f3182924b660986d7182915be2b7856c9257239426a848b0482192a48ec46b13d21d5248dc58f10fa114432cc1150be5194e3298658923321f442c49178caa22421e5c1d307960e2232cc659126924566688ce69227058c08b85f480c301843b8491183a2243e08381b28437046c0888536842f02bc18782f50436085c0ac4599839a16622eec30b05e904762eb811d0bb924360ad8854921721f422849099ace35ea483c10712410bb617683a4920b1f5c3e985c70fb211e435b84a091eb195c1d548f383a624ca478c223043a0562477c2f913120bd22d5c5a70b560e5a476cb8f1745237e23188d491bb21a439248d590d2231e39289d10e4d231632b864a9187118439280ad02be26c428948c1815e0c2c17c48bf88c61c9445ec1630bb1115e22b8424916f0aac121864c915711842a285129153150c265853a914b0ecc1d348a38fca119425f868d0a19225e2d6891e9127163c26a88e90c89223e342888e8807100c49340ad82be04cc28740a9815202b41be48918b0e1932447c5a90cfd07be49281ef05b60a8a446c10d021e114a445c45b0849222622e8424910f0d0c1a0837c910b03a43ba48838976150c28848818d0221fe2db867e8c9f132432b81318c9e270c325412b825604c4280487b829e035243bc1c3015e04ec0df4029924200a4091403b843202b401d4761868e1d820aac929082a0f740ab815506f921d60f5878690e3039c3ba47f9869e1f461f883e882170fcc2b4403b8076042c01942cf89f610aa114c22904560df215fc2bf059e20623e6cce719d21b8c6668caf1971157e6b9855e8f97352c6b247c99a96357a260cd351a1213023e1ccdf19e51efe2228cce8f7b32d466747bb996a33223dacc89193d1d2662e8c728e7b317463c44ab89561cf23a0cbb517911cfe5da8bce8e73128c5cf46dd97162e7a32ecb8b1749126624c8b768c4b2cec5aa457b96762d3a24dc47d0fa2338223ec4450f9a332a222c4450f9632da222c0070f923282003c0070e92322a003c0070e7e31d2003c44508fa126c0038c1a888b111462f447d8af611f43e18be08af713643df8bca89b312a43de8bb68953128c3dd8ba08947128c3da8b8c894712643a08b78893310742518b62883b107424c8b50883b0f5420e8b3c879f1f841e786dc89231e2c25983b50c4a134432e44898ff212221e9c9050af500fe1e9803e883f107c2544435883e2b1c21a873915bd0f5620f849109b22b22105c3d504151fbe1ea87ee8faf1f5c3f7486d9ad63602431cd6d1afd21266b58d7e908f35046ac48399a82) (ReplayFast.packedGroup 6 0xf4e35781cb0c950e86481869d09e621fa1a5c903084e1a7404ac4f30cfd01460288709012904566718ce50e9633143dd40cd8f8e172204aca25012a03345128267124a014414084b6819b09fc4c98d8307420e6c22182451246012c3b08926812b28944c9862b1b060e8c04a84f5123e1ab435789cf07420d2c490858f08ea013c51b844d12f502566c183a107a6110c028839b144a04541d180950db603341a48926819b248c31586030d5a1abc48f8993048a114c066804b08ce11d2243c87d12ba16b42fb4475924221f403d44678c8619021e9ca250502360c1a580510d92045431589cf07a6360c19e892687a70f4c23385870d4a207441a8843054e0a6421844679b060d2c4bd8921026a052404a84671b060e8c50c8703124e0d2430186ad036a1abc2b089850f4e294448f446784ce24921e9c6cd04ce249208ac62b139e360c1a58a6314ca04544be892112f60cf449341159b06045419e8926822b360c1d1862b029229940da85610c361ab4357834b144a0a040288a630d92013c50c891f0192273c31683a112f6249c1a4811508ce00cc2294115822a206441186a50c860c5c381853b0f4e0cd436a8924822b013c6c18835108617642eb8251022a0374239847507a6121a532cd83144a02543018349124d298e5128993146f110c0278d8307420e6c122497b8b1e21f440c46418b0e190451b45478d2e151c29f40519b0628942cf83b112f601443b0892694c301bc0b7497b9b06167c1d883a1124e0d244bd471981921c6223dc47b048928f623d8034944b360c51280b901761d844934a378e0614fa512cd830742248c19182f29433070c05781b494170c1c17e494f92421a9c22843558976150c289435386a60d543014135816e25f2096c12d026a140238cc15b0e310a8e5d7819b17610a8649282a1129e0a8a4bdc45305e60c8c491480592520fcc1f247f7900a1fdc5d78bb1174e25ec5cd41dd8a1e077428649fd8386051c0df497389f613f421c484781b21eb241cc27b14051d1651b8928899b13343a2449d899a20e2241c48309391fa60528b6a8e8b1fa442346058fd23552253c60519be33e2252c4a5125a129c63546c5894a319a349c4a518c918163628a0a898f33f42634603817228f22f6c6e3124a24f430286030e890f4643e83d112411586349891e878b15841e240878bda021a2cbc87d0ffa165a113c22706fa1d845124939843a09bc4b948758efa2862081c10313f9187e1a08972896f1c2449c42cf8c3e12dc16742018682080443a45a1843e16822dfc70b0b7d1206068848094230e4450849d1868e09a40f58730910b0d5444247b193a22492261c151017209fc3d844b18c3e130c25882ce8c4b1fc431249a384ce268a52fc8e109092976434897094b702dc17c4a59923e1194434856694af18842174a5580960912529c69b0c56223a528c45f075516861a985a0949f33ec2634a4d83460bd2525c8030ffa0f7a524c105148f012c0194a45838a07044994a4390d229062328722947f186c4cf4a3d81760df251dc7fd125116fe23b85be94730bec1d5491d923a24a2370c6e112360eaa51bc3df0ee220da209c1530825286646989a18c3628624cac481072d20de1a6834f06f91f463e887f9069a0df230bc0b90ee1120606580c50c2e2682130c8371071015613089951265013e02784811241014e029805502e528d66718075941633dc362407396b604e45ae405d80ba01d40b9405980b201cc0b94a338a22269c289495d8bfa2572518c69d0cfd26566418995190909866428c8304c2248a131c26104c624ca4cac26312451f0e3e184c087cb24a41ef899507c928864908107144126fe32589bf0c9108961128922945f247c23286930bad016e0b7805b02e928b65cd865b17462ee24f5c91f08ca27aa309c18f0c2528ae13883f707d117e605789f28b0724842fc85830be528a6269862f0a39289e5d78bb10cc219ac49a495f875a257a3a3cbbf0e8e2e6c5d149138e4a25c448983aa9307248c1258983006928960fe826910e910d621a893f075502c60588a248ddf35bc6b8838b0ddd0b9e1738422944b02043b84a11871e0e944188a1094471fa46a94a21878610ea50fc07102e1287625d83aa910b040c4424a1b8b221dd250cc8e51191285e34e86449383208c4e0881c8bdb248c4908047078600d402485ec878b00d412683c50886206250ac62111a62322509c00305ca0e92508c00307550b0637386c8830f03641b640fd81fa0b040c34a0f861609d447749c591c61252452c3a9114926963f287eb124a099c17e492f84ce02bc19189a48e07150c381408b82de022c0b946c192520fc4360404f809e248a482c3f705351e361e383aa8b1724942c5878c8ea31d444824837938a20da260c92f138a13022afc7510abd1cee3a8873a8d8b271436247f1891a1fc2255c92d09551276496849c89b3123421484d9179d129649684a4901724b440540a5891a0292222c429125a12342228cc88e73123421487388953123421484a888fb10a4496848d08f9001e214848d125a001c64f4a0d8852123426c8bc8893312342148498883b1234214841c87ab123421483d481f3123421480f88947123421484a317491fd600587f48f7f123449684290f7d1f5e3a887d684171d4410547ef8ea21fba386c7510e19)))) (q (q (ReplayFast.packedGroup 6 0x338a2b8c5710b02263a260c4c106f91da6469887e85ff09f418780af05fd134605181c30ed1061e49383f3030d0b3e26882ce93271d3c62c49458ffa240c4708a148fab1d243da46e18d9e0b022ccc8e912421b844bd431d863a1f521cec92911a6295a047c1b3011e06d2018c03112520e6c54c892686e310e4382403180620e541cd837706e100c601883c3124500c62cc839d073e0f4448f87fd124216b44a284f509e62b3450c83d1123e24842d687fd12460c8c55f8acb08ca00c24a2c92109ea15844de81bd036e06d435781490b1e1964471844f0b4627c417d89448f57167c3d546a58d4a264c55f45998fca1662214c42908fa33143a587c292b32364242492d91c624b22ccc5990ffa166456889591246247c49085ad07360e541ce839f07a226e45664959923e2b444ac86850b320e7c50c87cf123e24842d6839b072a0e741cf83d1124626e45654ad18786248a567c0d90ee92b26465891c92b30f4448f8599159216b449183c3073e0e6c1ce839513721ff456689588b4b16945004acd829204ec2d784c91595256648f839f12b228641e88599159216b449183c307360e741ca89b90ffa1f3c565445f88be15143d34acb91c61a9c2c782fb0bdd25665648599123e240c50086350c66165e54085968db71b6c4ac4ac992420f0c49143a18c560e82563c62d158b16242b64ac1923e1194434825086e30dc449345ef889e24841d584710bdd2a9e05b8aa6922302dc48845999252051c1cd8805124d161638187a68a2316144198892864302dc2cc411b82361442181c32106060bda352c7eb05e9134e26986a4957f1fac17b4abd8e1a270a4f6c0bb1261274e09d89ec8f8f082c3ab87c68fe731bc4918c6318ee274a004c7f30011284e66c8cdb05d2284c49e4ab3896a1eaa54fc77502f605d24dbcbaf03362ec229fc9b70a7d28761e083aa9407114c17949ef8502280a4cdc61b11c62472204c4530e610fae20483ea929b20a44178934925b2acc1cb46198c321eaa3f4c7c308521f663718cae8f8f171c35b894c8983137c398449b9ab6358c50e448d8fb21ada214c7c713de266c3f484c1125a10a4246849b19e511564cd89ef08a91d4654f87508f6b1f1c3da44d993de266c26c48138f8e204a363c7c70d8d11163e389ef13361fa4222473993de266c39c44a993de266c254447d8f8e266c4f787e908f928364f7899b141912664f7899b093110764f7841c81f327bc07c46fd93361bf2251c99b13de128a3fac99b0fe9002e4cd800b17062e623dfc7c7133627bc3f487be8b8f2a7c2e346b7953e1ada55dc7c719452ae64cd8b7e956f266c5bd4ab58f8e329a559c02f0b1a2062558c32d016e0bca556c5850556224a47ac65511e92aae474897a955303843ba4aa7864e1b0a003c99b0f8e27bc637800693872a7c3f789c2954b1bec5cd4aa397762e1c36e446d8ffa1d6a22bc46d08ad1cfe39f848295431ff43b3438981b228da198c33107112a7e6e188eb1b891d1e5d48746953b1bdc49183bb04420814191824e825b24a448187fd095904ae095812d01ed2a6e28889a90a29066e0cf819b07492a660a38804950724943698a8293372dc40a48b7292cf24a41f8827107bd1dbe494827d082a0dd2360c92904e21b021eecc830ede32121bac92913360f721b8c37512ce0dc254bc61302ed179620a8a7c8bc7178c2f282fa952b288c6b346d190d21b42549c50105392a462de875a951f1d243a0c74109552556169895505a92706178832913812a3606c80d49517248c1e1822104892a263f582fc950f27bc561854b08390f564f783d48db3105436c4a858d2631ea541c9250fca12fc3884a818e121c2c1cb4a7f80e205ba165c37d01060b2a53ec34504fa250a4cdc99b07c50a3e14782d494f70d144024a7981b605c21eac54b07a9275e30182f28f7313543dc498f8b8615b2449c81f13ae20823eac30505ed1e36353889285cb0b943ea878c8837167c20d4085810a263a53bc48317722f324c7c2cb131e0b324e6c9cd092929d620f807489071fa424144ab8fd212aa249c7e90925201e3f4880688831fa422040078fd2001a539c8e312f529c649288d30d7927364e684848f1b1e341d241f783ee1e1a537c8f711fa1522536c1cb036529ae076837a94d3013c23b843a80af0b5402b82ca94cf238c2c682fa94cb21ac4b88465123d298e3f284650a191d5649488d30efa1d52142c4f30d0619fa040c14d050a020402f494b977a1d1c32d894a94a30fcc208827d028e0fa251bc3ff02dd18465ad861116b92896353858f0ca128766bc8d470f911bae6b78d7110661baa505cc83190a031c2ef44e789ce24924e7c0050755271e0c78174935f05d40b8856100e21432273ca1d09cd064e23b894e831b064c0c68932934f0424372497d99061bdc642496f8d5e1a6c28348838b1a15b243fc61b135d1f3e1aa89a71105156e36987cf0f1d15562aa855b0dbd1fa65ed856117b102963f480a510a62d4a052c0a516d1214e5ad8b5d169625bc5a447c799360a0464c46eb9ade28446b843d187a2248a27cc4f911151b360ae83aa8d931abc34e86ac89fb13ec27e83968d4b12d4215405980b20174029809e8c8721744e3885282b3056441b87748c83099c19185d68bef1bac0db45d78422282a2e4c9310369119e34e84f30a75) (q (ReplayFast.packedGroup 6 0x1a7433f4b418d3a18ac04a4b2784f62c9a129c25316811a1e363881481c7038c1d2425f8c26097c0c643ed8d0e0fb2479c1c911e52d060fc824e9003117446340c795ce200412e80c7136e1d0210dc21b120624a22c2c4431515086e481827d0436249a128c4f30d0a09442c2409181d2040c04881248b0b1a142c24b138c2605c2198c41706612a36494862111a610ba02cc61300b20e9247cc41911f129ae1288b1293cf04f454648f9840a29aa37fc37d0dfe2a323b3c9290ffa1d9a04ac68501291f8e2f5817100e2298a3c8c107074d1dde09783a48bd310941d543ed8fc623e446783ec83371f9440541598006066a06fc0d701be05622edc3851aed14de3c88934833b16442f4843a833306740cc83a4829b1ddc49a405f829a017a10dc3f3068a051c1ef406b843614dc2ed405980d60162121c2430556191a15bc2bb056e0912200c4eb0581028e05184008c1f063c30745818b0215ba414c8291add202e232886915021c8a307c0db0bd500ee025803a8803041c0e889fc82bb183c200815d02c613fc405446b85022592217c46b13ce10ba59fcbb909252bee385842715f528364748a0c967b180c28c4b3b88c215142874b3989aa192a599c5610a1d2cc6230850e825b24a431588e302592cbe6488812965b2abc5618a150a961fa63a0865b0955111622287e88e7312ac39c865b0e81064e0c9892091e306c44784b2b8ffa2a9a594c9210b1e196424bc645092e1932593c21d13792a9e47189210b1e168c4f88659092f076424b422984522a9a592ca0b078225f2591c3f3028e0f7a580cb0109cd2bbe4918c6f0e9e2bba580c6d30b1522de5118d4f1ace358c4ad8b00892f208417d88b7075505b60b6855a87eb125c1fa4b2189ea158454d4b1f8cb61cfa263cce3098d2c7630186e4963704542634b198d8a31ea399c73312f9130637c84c0962f07741d54b1587ee09ac2b44b138dee1c82400cc6f1246318c4008c7718b21d3c5734b11828e189a250c58f05f511e623c84a08c4f09ac3134a2d945a28e2587cc590fa926764ce83de95e303e42bd4acb99222992142c61505092ae66a88d631afa1f4c105849707ea2b3439d8d771af20e146a287c8956b3164400470f970e2e3c32e870e908f334c673480b8e3e1de2400c73d157631bc3a446b79aee1ada255cb8709521d0455284aa8f5703c406984e68d870c8c3614159802a004c0ac461d819e02d43d543a18d0a0e822b8c8010c3a15c23eec1471431156e49287dd0ab512961a18143108d110622084a4900f201c40545c78882202a24bc5c7092d11e62e3847890272ad44094ab7956a32fa532cab5197902960528ab889272f4c2494a5196ce2ada0a0c1411595169648185a480ef01dc494499b95e224a2242c48512510f861f0892889a71dfc2694939933624a236cc6d9125117960a085e48e330cfc5284619875e299225bc0b50e3111ce16f841904ce0c8c03e820505ad02862598618810302840404341868224e2081c103124109a63c184b6840309a4100441f809e11ca08ac115083d01de13e8965044601da586c02f161928362c68a0c80ff019c03f453f91d214fa03bc21d00ed285e138830b11dd28465088892929b25346b84a0d89aa285a4b0c8e90b1a25823c3c3f307bd07d60fa878689572834255497992f235ba414c8291ae119fe30a867e95b731dc5dd8ada89b303740b7448389b2120a4edc72913b61c8246fc8e90b0e224c15586488b330fcc41b83de8a7f237c2cc44cb899613b229cc7030a7e14e2586ca810dc20e5a585c6fd0cb92c261088700960f09c42eb448591ee233c2424b0580ea2c0e5118d4f1ace358c6bd8b019aee1f1e3e9873b0f8d2bfe3e986b692f723a437387ff12f5272e47484d50d4e163c4e54abb991e2aea568c27d15a1219632d8bb88d1f23dc432868f0dad1d5e38187170a251ade105873b0b8e1d5c24b86b707e92bf649b8ade95f700bc3ac439d9252240c1ce4af98c9e245c1d54663844a198a478c32311e21b0a4dac9b505b12bde47588e315eb24a413e83748e670f1c50541578a922a6a0aacd6f1ae21b7c1c8838f0e6501de494827d0ede05540ab807682a724a40a9837495e718146b342ff8646084417f4af1906e259a08dc11b0a1928464198a1095df31dc5734aed844a2594491437f924e0fe41bf836e8e1f1c3c37d8bb895332a6449448099012167c559843895d72f4424946638cc61b0a574cb65156d0b2e22982ca87c30fdc1f04ae7991a2aea572c92911c6167c3824ae38af61bf2570c22515bd052e0a5814d06f92b7e13e896495bb32e46664adb979a120c63049c990b2272442e497992f235c256cc0710ad52b5e561854b09452b5637e86dc85ab140416a46318c621e9a569c32312450b9666c8cdb05d20b92568c327016e1462550caa112512b363ab86b6951f2a3c3da4acb882a263a3edc08307910b963ed82e48a0b24842108504957f323455d8cb884bb320c12e8c848fe71fcc55d4aa38cb2242252bc9b7000a10d2387cb910e1d270e5118db113851c3e5cd8a2d17462a8a16ac2d505a207e43874a39979a120a50acaaf1586152c39c49c39ace35ec3e989c2937b07f43c3498f906e250a484c8df14711d464248a2312121d424bcc38f07220e9243fc0b712f11f662308724822b32ec66681150fb2) (ReplayFast.packedGroup 6 0x249a035c77d124a0a046c1810700a20ef402185930f12167c4f186d505ea0cd4184830102e61abc0e981d10392072c2bb848b1256013c26a8591041a080c1e98125123e149443482ad0d1a01ac2188139026e04bc49983d707f6068404b83c101220e9204bc66d0cde025a0b9cd83020e1ab41d0891e8207075435640e98afe2502071c06d02e1029e4d48726812f122420f4091870e0bac1618422810f013c2bb40438502010c0438d830442248a043cab112450126385842709f1010e6c180430442248a021c0510efa24941408789010e0bf435d87eb060e248c38589251b06010c22d83530b7e24841de879110d61c8c0f98107018a1c5c26a85a10c0603a402485bf1b06116c3858097096e247a024c0a7009e03ec5348091024a074c0d4888501ba10c422c891f0c120122053c70b096e247a04bc69d1242041c02786af0a3e040c30181b70b3a2cca043c3231245014614c87890f16038c3fe8aab12421df44f182811b06041c043814900a222c4315861b113e13c404b815b123d025e22b888b124608841e183a710d6217c4398879012e161c5a3881c812f24841e18221009e041c50c845b122213c426a8925012e1abc0e481d30396029c110880d10ae15f40b987030c32249a0b9c53b0a260cd40ef85d705e20eaa053c81d0b22049402483231511025e1108921020e06ec51085610b221b5c40e885703ba143c19483aa810f1e243c5808702b6247a043cd8305321e243c580e30ffa2aac490877d124a278c14080870556161c04b81ad04f2248c21d8b410339025e1558591010e1ff455582990f121e2c07183171b050126053892504420c7c22d80490e0619044b840498a76144c287833500e2158417e847b147a0c2404b8049126606641fd8172865320ac2a4431789f2013c51089228557021c6c182990f121e2c07187fd155624843be892513c60a0440c881d124620d4439887904422ac426a834b0d3a13e40ea86890ca2013c1a8831708ce0cd42eb40879b061ff45558921053203143c4878b01c61df449289e305020cec21d808705021df449282ab061602bc477892285571e2414089e30efa24943c580e305320cec21d85871b061ff45558921033a248a043c819124620d4110804309aa1c5c22d888b009e075418b851f0646248c1108921020e2a24178850f010e158415581bb0276192218bc92304422484083865105560c8c42b8b5083ab1abc0e5851c833b116c2c88107018a08841e1871708ae222c0278a69033a075418b83290e520c8c54441d58e060eac3b981d51512144a21dcd830ffa2aac4908107018a207441185910b0e0f4441a89230442010c38b845b111629a41918a89147a25c43ab81d50fb10cee6c1830704320bf4191892285331df449282811b06248c1108299060e0c8c17e429992460c8c4f187fd0f121e2c07185930b1a360c4968835103a0a0449182211086167c2b68ab10efa2494021885705e2037441f83b90d762a943018299067620bc256892707e20d1435f4299925a21cc43c87fd1246163440e8d830442210c2cf856d0532135442b8aab1242041c41a883f07a2038c381853d0fda10ec26a89210b3e14cc28e8691123d10ee29c85470d5e24d421d891e96a30bc40434b41815e283a35fc1eb06dd0bc617883170e55021e49086bf010e0f043ecc3ab0dee1f6229ec9230a7a07f4027824490af0c8c54446918396360c083859f0ffa2d04232843b0e4615240f989d30d5a2d442b080bd169d10ee5a0846512e21c0c35680bd08ca1a4428740e39b061c2c420892c805300a4093804701c500ae093802b08751d9e3b3885696b301b416f829e96af110c12241e583fe07920a9c92904fa054a226c923064611325aac6530c2a04c249dc5b712752d4620183f709592d3e3d385150a1e01c43f5829a969b04ec08080d910e12b8e5a48921123e2cd43b18ae294c3070c1fb814714c12d1e153829908612d160578a168abf1f242af47cb894628e22edcacd0ed61f2c2ed873a9687339403a4aff83ba25724a5c1eb06d9096612c818c8a6f194c29b476b9ab635446b1849b1afa2bfa3b3c9e510a90bc61788329103910fe3b3876b087d1cc61ab8730813f0df410a809e8c87200c43e8642813f2824523409d853e027404f428f971e2ea44a5428d851a0a3a300c601025e248258fc2250da92c5e027844c954b13d4179486588320b5a251c3d50fe22d4c5748b910946219424149dd92520fcc19f83de88cf152423349c589522c7a4a6c94d1add262e3f285528dff1d8437f48998976086a44ac899112a208a4abc923048e262c12641d583be07541e9477180d21dc23bbcb5b16ba247c3b1892112ae1dda454c9290c56271239fc313075502a6054830b04ce0bd2387c14513e516ee09b85d88a6f16ec29b46fd838604ec4ee448387aa1fc45a98ae90af61bf43878b870952120c552873e8ee70cd419688a8833708840cd47678ca61db421f421b8fca1194285419b8336086c3b3414d8ee60532586c60f00b1223e350888e881f11942ec419b95be1a142078927068a0f0c2db8107074e21ac1d784650fca2b0429885530412066c54086cf0da622fc27b8b168bbf09942ef475f81b20df2270c4e1161917ae275888281570d9405585ea881f086c2db869d01290cae195840f0ebd0676357819c8cff))) (q (ReplayFast.packedGroup 6 0x248c2af8323121a056c434822515c22a043ac8aa505fa0ee449383d10fd6119430181fd069a093c59385810f9e176a30bc6af0a39176e37b86ba8abf119c3618225121904de48f881b026e151c1d5442f8fca10ba0f1c21b03c61b320c3c34f030d148e43c843e88c709f44b44449924e351c6a7895b0fa6082c2ed83f482a31fac17c40798abe2b32032c06500f209cc0a88616819f03442c980ce86db247c4ae85a90d0211241d584630a46176406e886b06d9206e23281dc9033185434e864e901f2a0446e480d8292267a3ffc06f146d1fb6491825b049d1f9e494827d07c51f2e55d8c6f0e911f1643e8b2a8f830f3422545898d4e162424547b98c5e2aca3d9c8e90f7100de4928069006d1eae2758928812b18cc35080948f0f23942cf84948a272634289477f87a2013c225477b90e6218442f451f8336147a284c5890a111c0611087008ee71f942a3476b98de248c35f881113261a4a225c9230646112a169c1fd05a51d5e4728b388e9b236c564421f924607f410f82448d3324845a487630d311cc61478aea8e532bfc2ec4711941229b2372c7eb11dd1b861dc8a808daf06c4493440188021b7235fc80f18de31ea35dc1f30e4115ee1ea857a8d4712cc2b5469996a62ba21aecd6f06ba249a348c92904e20f8a328c923003e00843284413867e104a347c9030ffa2a42344c1c7039e24ca337c81d13ca206a2a3c46514b90f9e4948411067e0f9a109c2130a8d19b65d38bbc881f21a420744ad8c2212b2106c2670419094e19182528ca30c8c0db4517897e145a323c6e3124918c611085328c4f06c4493461f8d3a1354120460f923e11942ea460b89662a02265c4bb099517ae54088548b970f4423d45a18b22049a2cec92318de282c408400991ce1a8c43c800881b7036c4e3459b8a8a11845a741b1923e02ec0d880b9106e0e84494459988ca1a141628630836f248c10881b68aff16dc04a45278fca149a2bec40307e606822b9c399075515b61f884e68a8f0ebc4dc43e9825600a2046c3f104d610541f44089811a0224093453d83d62c9a299c323134907be492826703dd147e19d892083eb0ebc01883a683cf079c0fa44cb8a861f04265434b8d06240c1a587830ed1147633288908363247c1d081b0828309f40a041b1836220120fbc1e703ed0a5649487fd0529035e06b8aa88a1f036407545038886081453944e981b200540a583f300b5137e41b837d09be07a60f489bc89cf104427441d98c9a0764322448f81e6034c078840307e60ffc273848f1251045e49083ab12ba045c2f844f9815e02f445144e391461a3425f89bb04350efe49084710bfa138a195c1cf077e0caa26dc77d141e2492178c7ff05e104a635781d11235049e4908127129204a2256c951143a1dda251c1470b35127e3158a30893316dc2d6840514da2482244c5ad0ffa21f442d41258072000c092421984321e42233c2210d85116e490887d089d116650486e488af2494133836088ab04ec307444d925226741f1443b92520d1454c44318aaa2532217c7a703ba1b32213c903087224ea165c4190595107e0cd891e814f029c395404180820df2091c123089910061ea8ae281c70ffc07143fb88aa247a0fdc7871251076e0fd81db0c8d0fb638887e705f90c6649287e7063100f6234803c82bb182c0ae41bf92ee06fa014c02912410f7e4e2848284a3094448f43d7924a1f94580434b8c560d2a074c0cb01d10f3e24c84a2877b03142f543a389321f2a1ccc8bf123d031e0638922870f166449440cf819e1002100c13f040104be342812e80a303440284049816a01221bfc345100621f4368436196b22492055c36101550d4e1e688f884a7094c491433b89e6223a06fc00f01bd0cd658889288653189c494431795721daa142c69d05090bd607987aa85e31dec37042ed8efa2512175c22516ad079610781e4859f0a0c39842c590de0fb2156c34913cd01fe09f807e8557234434742998efe0b3a092c12519b10a5652f89288037006c00b877684f3008400e8776841b14044aa420181061d320efc8690b5a179a016c24f005a09120eac149080622841ef41c9948a06ea0dfc1a303562a7a0dbc4db035b248c1268949049d06862178928833b158434281b883331f143f683ce831310f424f41739aee36bc55e41398e062d3a09bc91f10d2119434c412f8ac2274a028c91f02b621a4028412599b60ba417641238442248a04bc39715021c5c22d89710e06143a048c0470245010e3d9804280d724842c48ac50b9617ca028c57313d5010e028804300d6024449186af1242164c3c584390f12167c2108ac501ba16246c1877d124a0a042458977038e06240c081cf024a0f2404b892704420c7c19e83ff137205c40ba895f149a0a541bf41258b2624842c4878b08721e242cf8503123d040e1108ab08123010c2c983b900a21df449282810122040c30189230c3e249a081c77d124a024403589210086164c3c584390f12167c36a84d508422b1406e858902060b141e44103812e1ab434d851d027606fc2b0834a812f360c1cc8a050746249c1ff894a8123360c110892280d7360c0358221124501ae02185930f1201443be8925050201ac48f859f0b12360c08383b9124e248c30f860309aa0e84081406b8efa249402185930772014403586030402) (q (ReplayFast.packedGroup 6 0x2b3c06c81bf0b220bf42eb87eb10d205c204cc9d10646088404c83490c061b5204cc8690c82054c016805912421ad43a4868d044214cc2328099017a144c28684b30b5a2a044b880f10e05026619182210da9016611083c30f2100b60a98221075e266443583ad123e016405d80bd015e02e4299802d13a2099c1138a05029e026427c897f132201c425c80ab123e1a34232887d14b203742ba877501d60eac2c886b105de158a055c9210786072c43d833105b60da41b5829c8133016405d802d13a2053c05c8a05044e247c1d780af044214cc0d8886b1332054c1ff86ff027a2b3c06c81bf1242164443e8170805b0ebc02c81b1015e247c1108533017202ec1d683a910d626640a9813b013202ac0bc81a502f608844cc832303fa09ec0fb8613072a00b20bdc6030dfe04f456789210b2221f40b841798276088402c80b903620eb41d4832303760e4c502833103fa096412740ab923e016449284f9027602f44cc8179164e0dac1b387ed015505e611083af133221ac1d483ad123e016404c81b1015e04ec29980b90176054c3018a050dfe04f456789210b2221f40b8c13b0376158423287fd0b5a1ae435680bd0e51026649284f9015e04ec29980bd0f9e054c35781cb0356068c490887d02e206ac0e7813b01760c8c0bd817d02fe063456784530c0607f416b809905f905c60bb807101562c9c30183b9159e03640df8591080601ec23b89ff09ba16b42f740ab86d60d9c0ba40598646088417986d5111a249402c81cb083e1ab202cc13b06460884179888d124221f436a892505020bdc3f586c302a602ac25a84bb03420c8c11082f3111a054c1d7886b0daa0bdc3f58281124221f40bc891f037a02ac49284bf00b2071c0d9807108ca159c06e8403030205c20d0c91f124221ac0de84650ace05e40d08499109e18642f741a192420684104859683c3248435085a90bdd071e49284bb123e119449084f30b522cec22782510bb2078436982ef0d6217fc2c587210b322a744e08895113a0cea055c32304420bcc446891f037a119417b87eb0ad60166110831d06460bcc446827f1072247c1d683a9143221dc05581c7039e1a24340805882f31abc35081b28157088418e832305e62234490887d0daa249413f828105ee1fac41c86c3123e0eb41d4886b1332054c50c887703861a842d481c7039e1a240c6840b07f202ac22e805911a60b1403884bd02f217bc1b286d305ce162a162c7eb124a247c4698a710fe213740f984b106d902ae492891f058a16a42b385d9086e17ec2ff88d3151a18fc35e84dd0f6223fc0f9875d06d901661fc840b07520eb40c681c308aa19c405580d908460df4171802500b11fd635785ee85a3105413e82d082a724a420a81528fe31fac3c186b5124a234c5034025821e00923f6c5610fc51f160dd89ed0d591ee6112893a8f6b240c550460184fe09ec504827d1252099c492887f12062a821eac3d515d22944429857a81ff02dc0e881b281c3180407080fe85b70b6c4904795961629dc31286f18df61bc23c3cb3501a10fa611282fc85b70b7c16d83e88f070c2c3f5897e8e4f2cd42d845d1924607e43f6406380c6130a129c9230422094a1f0c3d10786216a192c04d0ba10c5618a83250e4d097e494841107c1096612c825e8de32e6c56a467192660634378457d838604ec34086710afa2c32068c0d115d229444298af088832cd428242a58fea11020f1c2a503c51d366498a648dbb324c55b46c59926204a35fc6c50d7d1a4e3628c7c8cbb1a4c35f44939776124a312cbbb147102960528b928c2f02945ca400b814a002a1fdc3fb0cb916c61fd86dc8a0b0fec5c843d587aa189207cc3d50fe1034607c8624818b248406280d1019621f428240f181e2185a2d3c177124d0d2e35d834a87db0fb449240958b62025226fc78712510f7e3e28920842b085426f43cf879e0f7a284c5a70a111d26110892e8e63051c406450f8e9a24a209ec13d0a1d07a610781e88adb09ac2b646f994f624a2074c0d101d10ef631683bc890f121c49440cf8192033a366c9cd12511aee3c287b88013240400444e9801e13a2178c70905e10126064804880a3032c02840df8202037a336c3b5005d185e4ae85750bc1127e4818973093d11063fb87310881176e07c87f08abf2e6c32d866c8a3f13544748a2489cf164c4fa448792061ff4454423988e2121a118c7b50e721d2208bc117124507d625487e8822f247c08b8211123e22e445987850f06157c05c80bb124e137c0ad81f510d20ee4540885483eb22cc3c2892306460a0448f811704221e0c17e88b90abe02ec05c81f51246043450284c103fa08c41cf824e83eb0a043c18785116622e448f89230abe0c8c08b8211117602e405d86f905fa139c11c8923123e045c3c18785116622e42af8211017202ec37c81f5124d139e4dc83a702b60f441e18921124e17943538aa6822f0a043c18785116622e4491855f064622b445d85db0442118c55282fd09c61fac232851f028e02e405d8617124e1e1405d80b90f9e248c08b81f309820ee4540411787e60a043c287831176051c27384651172202c491822106460ee42c6860303fa056c42089db01d2299c37b81ad022d185e49383f30bca21a4391897103e61e542608a631466043406c85610e0606ec30b81748bb7) (ReplayFast.packedGroup 6 0x9f416182f8851b16dc3408903093e21d2136c43f1001096e0a389dc8433248c5a28924834713f433f416384b632e2089c1630ba902b62188557034500be0568925124e06c401782e3124502b60568112822b0ebc10c4113805e10ec49340759ab6331408a87bb00ea353c6b1895b0fa6082c23c8acd0e7635dc24d8d6f1ae20c943e141118a9a1eba056c903022500be48f85b7063624a4017892305fe09f436b86e506461d0c11288690ece19f433a892702a60b14478837511d6245c40c822f015a19b4017831b1252248c36b88f1123e0bfc191827d1182249449385b70e86089443487670cea054c162837511d6245c40c86e5015a0c9c340839907561b4c088813109ae017a117c869084a1cfa056c92904fa0c8c3a18223070d00be49186d7123e16dc340831b125223c4191827d04da01dc17986e5009208942a3886908ca1d9c39287230cfa02b4451881b0a1a24941d584b3051a15c42ba802f072e178415a822f054e249c40e834b91d60dd2188c9510c220c4219bccc5066d0cee1c08352851b24a413e83230822081436b88f111de0a3422643378f9a00f46684333998a209c40a8cd10dc632bc01f403d807a1b72118c833072220c42ac8b2504610cc65cd87f30a961ce2193c5b710ce23ec3b3432590660e44509431d864e296a18dc927123e240c49187fd0f720c6c49282670646073a18dc90306460c6c0e741f983f2194218dc27d05022a32020c93700810c665d88665175d0086010801f017903be06980ef12f903d607980f512f9006600b801901790c464e78776860b316455a873d0db902fe05f807485df293c6d8875084bb2b9c3e583dd04ba0b9e2568738837b1f04491407789e601da088c9c90a461caa03bc077037a0d2c49489230c2a1a7436b86630fca044449388f104da2bdc57c8773123d01de34e81bd1246247c451892700ee1884481888085c70c8c17141bd837a24a41d0891e85c7088436a42db83b20eaa0dec4f312461a0c36b8663064624941358b070a6a1b940de813685af25b42b542c58cf219dc3b3426d84221b5c36140a783e607c4053425b817a2b9a12cc43909cd091e58c81a0807f318401f42338a96141210fc29909c1044e0898aa083ef01c426141e184421ee20e7c1b105e5071e1a6853c837f24dc4b241798f6a24a2089c903022e1da201fc693007d0446089811102f106f60898b3083571c1408b88c88347155436f855d1299068656589d90e99063e5778ab4831b318c63787f318ee32e436e8cd3105a12746738ce90e963314666417f80de24120bec55f170e0a3a0bdc91f0ee615ca0bcc6830a2d05c60278324829f09ac359413d8a16075c4df40f18c461fac52040eb8fd60bda062c6af0d3a06ca061c8e30b6902fe6628114817b282c49140b3807a1b12055c3d50d322cda042c20508320ccc0424099831e29e201fc74d007b31bc63b403384962624123402d9502109a012c08304da1dc2011c91f004600f40198099124a150c3f288990f9e02f40de4023806600b4011803d0132249411083a7006207cc02c89210b5a26e443e81530ffa0094191803f013224943f2802d004601640198921004a00f404c892504420e9c01889b910fa054c3fe8323015600b4011803d0132249411083a7006207cc02c892102a61ff400081fd04f61c6c23288690b7e1c8c2f2884f15c902ae05c80bb06fa0ee40a780bd03e624842d6892508ca21a45678591015608cc05986af135a1f142f885610bfe25742f18a630f4e236425a8a6f0b2d02ce49289210b7e27fc2d685ef00f6013c4ab844304d2207c1cb8337096a1e3a055c9210b5a05c435c87f4807f1a940de86ad0d5e17bc01f846510d215ac35c84b50b1a202a01fc23b05ed00f6019802d004601644908099124a0c8c11085c1021a223401e80bd0c0607f4593871b03e61f9423287cf073e21f44ed824f043e1bdc027872e807b2234191822105e500ce0128221015e0c8c179888d038617da012c1530132249411086d712061b0c5504023868e0d243018221017e130c3b080250132249450280eb01e2248401186a110fa1fac1d889ef068a200c01e813b007e026449283470692180c05f84c3140a1d8407580f10442054c401834513de0094490887d00461a842d4803d0276001454b85610386114402780330fd611a42b5892501e22484350822113de08fc43481c6807f078401f8311060a21dc0e181cf02ee2a5c0c681f9076602ac12d8433018900fe27987ce807b0e744924023813224941a383490c0602fc2618a050ec203ac078813d124208844f787eb10fa1abc0bd8179124a009450285f7018602cc2b083b1100611942b584b502fe008c11f803d007e0c6c18c809b02f905fe019804f0cce0e5c38486da82fb0e6c4c1417b924216b422741798bee030c2b089250e0605e449085ad077d05e644c83aa827b0d1c1a48603017e130c50286ac81e3072c0cd86ac81d70d1c1a48603044210b205fc221068e0d24301842d04420d1c1a4860306460bcc05f87eb00e20d1c1a48603111a06f4232856a815716a4110887d02a60d1c1a4860313de200c19183b310d2240c42f85d10b2e1c242be84fb0b49026604c89d1064608841a486030da902660a98221005a274404c87db140a0ffc09d874904ce0c8c02c89b9124221f436a81b10c06))))) (q (q (q (ReplayFast.packedGroup 6 0x100c25d80dd032a05d448f856108ca078a016c92519620d9c561854b123e2cd43b1802d15ae12a42418bc5167e1d0458c81a1054a1dac3f980b319720a8a1b3c87d016e0cb458f81df123d0a8e6778d47124e356c3fe887d097a35bc6b8851107222c94092882504c20a8c2b387bc861b2abc56183b28607209451a826106cd0a8e1938a4f1a8e249c6ad82a309790afe2a48a32854735bc54a8511073d001e2a58006852717d43bf858284a702143ea4045808a249c4918921123e065e494887d1532200c1a6834f0c06155c3614085970e055436f801b06d901165c38aaf01562e3c2ae8bc5010a2e6c5d1804508021892022c921010a2e6c15f8aaf01f22e1c05280ab0aba2f14152828f15d61dac637892316922c64059891f0ec62cd42bd8ad505261fcc0638741165a31dc5d78bb10e6e27e415180b718c2065c62c8211008a0c0c5848253061a0eda149c9210d4e249c38c838519de331414983410ffa21f4379855905f6077a1cacacb075d0bee37086028527351c4928caf043e32e4192826105f502162ae8bc5170e2abc0558b8f1692248448f87630ae2248455789230a96157415f891f0b5a1d8c09d8419124e1c6407c8b87014a02ac5e282a5051e2bac3b58c6f16922c640598b350d4e0a4c0fa8ac3016e0734042819d124a119448585210a561e9a149cc6f163224842d68927070a0c8c6778cc51b06351c3f98c6308da00f419b88fd11ee0c94527826110fa163c22783650be60bb42f68479054e1f4c6bd83531a9e28d466681df197232bc658826713460a4c1f442fb924216b46c18d47124e33341938a4f06ca21f432c844f05da24f423c8a3507290afe17d891f0ffa24842c7887d11c61a9c2d68193154e167c15f81de85f724842ae8bc5170e2abc0558b8f1692247c3b18571155e03e45c380a5015615745e282a5051e2bac3b58c6f12462c640598921155e248c2a5855d0ffa140c43e88e30b1e0bec48f85ad0d4e160c07c8b87014a02ac5e2828f15d6249c04a8c6f163211b447b85f311fa17b423a804f0e0617bc1df8763027633145a48815166a15d40fa8ac3016e07342ac819d113224922bac87d1ab60c8c6778c6f198a360c6a389270fe6318c19b83a90ac6077c0aa8ccd044a006465d824d0faa095462c45718f2a2cd42bd40b3965e02cc3a789d48acf1f543208c588ac7351c4938d5b149e2a54266886d05da11e415387d312b6353c1ee86471469025609d827d082a250c1a6834f0c061b0c11281de805b1a84481857f0c6a02542df802c8abb240c49085bd08d90dc635d83708ab30c8c36a8557844a1b4228bccaf1ab633146a38517124d0b6e4a382da89272cfc37884928aab32ec20f452395ba111a28bc337197233341ee43d9999a0f621b3cd4f06cd0f761308a4f152a21b41d482ed1ade35c423c839110660a9c50983dc89b70e143de8327149e1c641ce874b09b50e7666283330f7609845a1839c87af13941eb45138b3e267a071c19101c5142e21c84de82e735ec0b943b38a96001a1b6cad5127e1d021b3c36706da0eca282cd5106ce256c3e987c70416126c23c8719054d13f62ac85b089f7150c54d44e7817202ec4cd4273924a09cc01b44db904a28d4130839c862f21b418b44bd8dc6107a055c0f9015512c649488e50ea905ce1b28172893f21a449488550d9a16cc234445d84d21172228c343079a221c49b8a54884b1c3415384788013109449184511252234c00480af127227bc111821d093d129e1118452891b123448f449f926227ca246c68d042d109649289230616099c05788ee872b353c1ca439f90da0e7c1768d6f1ae211e41c88425054d0e561b3895b072911a63c5878908bb2a04486445598c20ccc19b83a8884728fc49443d9898e12741d3438385da108a1bdc3d90f2d0396072838306f5114600484a2888f2a546bd87d3104a28d41308d4f06da358c35b443390fa1b42095c63907a5024609580910a0110c622383aa88572cd41ea44279b061f4a099c22d0c9102f613c80bc822704cc08943fb87f635bc6b88391064a09846668327149e2a5443683fb053235c41fa8833051a109609283dc877b1b8c4128847093a0ef21d9c2ed0765108e1ca83f4883f209442383a887f70c946668261064e0fea207cb3501a10fee4248a4f13850bbe40a891504c20bba1cfc86d073d0e766a7836d06a6256c176839c87f3293c45b43dd946a1f4c6a7895a877b212452782ed152a0ece1fa8d7b07290ebe48a83a984c2293c1d3c849152a0e7e1768d7b073b11e41cac7d3054d0e4e67184a687031f246bc436d8c0a218a1b3c6051ad10d96511886286a7288c6b4432799a633a2192ccd1104d0c6e6688ce88017002c3fd430f80161fda176cdaf0fad0b0e6d787ee854f36bc24642999b621f5a146cdb1091909b6038842a84671fac17c422f8b7208ba109c0d1046505fe0bf892483f30cf4109418783f2248a09fc187124d009609f8024848f08641fd40cb81960ef210fc247124508661ea85048013248c0048929005e240c31086e90c4e136a10bc40f123d00264938009005e08641768152834721a445e406180c20df2004c02f123e085c10c88690b6e1a0426a869d0c2a0a640048a0d02620bc40d1821f150223ec1364217854e00bc10c891f051a249c13e821715e90a9e187802f015e) (q (ReplayFast.packedGroup 6 0x26ec27784f502a227dc2a387250ac20b243a080bd05ea0bc444c815b12ea05ea150c27d124e0fcc5e28aaf170e152c56182470b6218946378c5918c231dc063892301f2076c2e380a507aa0a3c575876b150a02cc01688690646356c18c87e10fca1fac54486e5124a07bc10e82230172180c3bb898f01be12ac00382b1074a0bd41508003144e0c0c053431998de31645e28aaf01f22e1c05283d5051e2bac542854b1586091c2d8862518c231dc063803d1246076c2e3876b0166249c43484651ab6351c2a3872505921d0405e82f519761d2c3e78847104a1bac1888733093a293c42487bf19c62c12181c76d08690bd65e280f9170e02941ea828f15d62a1412385b10c4a318401e8d47124e249465886e3197220944238261149e2a5443687bd146a353c2828d6312b61f0c3e38d7712f2006c00c847c817b1f5405e830c85db09f445a88b31136249c1f9802d12461ff41918225109a20ec3858663154a269405c80bb131e050416382b1035a135446f82ed04fa071c30183b901be2a042ef861d01f6276a176c92507ae134c59d88ab09c2158403884d90195030e6378a85124618940598c6101861152175c92504d601b416f829c85cb31bc62c8c6118ee351c4938741018e0b9419b83f885cb331462c8c6f124602fc53a87d50f9e1cca164cbaf1762198421a866b087902c623281d10c0202dc3728243033a2b6405842bd93f224fc3754209923e16dc34285310fca119443482090aa62a043b342b5842e1f944348465103610bc0bd86b110762114540859511250a4e298891f042e173c1388b1f04660e6409b428785920af41f140d181a22e3c5578ba314ee189418c84fc849321a43fe81e901fd064e54a83930325090e3568101141224dc41c41199556046417541e9816e041408089b1050e15020edc0a5061d075637586df00b6158459d4125996224946a38927077a35c44198391024a209413081cd9a8e249c42387bd149e28d454a81939a9e21b44ad838282e31df435d850a81c3131c18140c398ee031a03dc46d0b5a247a035cc5918c2030a018c007197500b64908923005a00c4070891f0b5a249c19e822110d20d040b884650d4e01ac171853306460a4c27a80bb0172180c58b8931140a2b3c4c285911226210403d4171844203ca094c4650d562ccc0dd410392421a9c2c7807b08e2125a07dc1f300e21e8c14e40e1806200b449380e11252051c36040e181c2248c0168031124e247c490822105c602e405d86a70de6163c3208323134a089c1dc887d00f611dc1248397056a202a079c0b7065a1b52070c923005a008c4934031805a249c018843a8187040c55a4031805a00c4490892304420c8c58b86a7123e16b4485406b867a01ac0fc40318ffa00c2035c10d04420c8c44682f303d2180a018c02d124a1aec49080310b1e247c470892700d604a443e80f30186208437380e10bca03ea035c921123e00b401889250d7605c435d89210d4e163c470877d10fa12144bd853f104217cc0c984df0b3e12ec2658351072e23f42e98ac700d61f7c2e6856a832f158453f41038a9607d2070c14711c224943be892312421c0408180b70fd60a0c1448a0510fa038419081b30d5e163c0618a290dce16ac5518b2911420bd2003caaf000d05c62d588430dce030a094c9210d4e163c471887d0b5a064c2758aa28157356c65789251a8e249c0aa82e5198a32e419b83d8806324842c788e312460c8c016822119de2abc07c8b87014a02ac1478927124a247c0cb8bc515d60a946628d5b0ec632bc6a38b8f169216b43fe887d0942140c59a857b0f2a1afc36381291586152c353894f0bde07d422d83bf18de013c25d8c630fe624f458c83c5048a32e419b818d073600c46668a4f03e628d454a8d4f10da358c4ad81710e1a082c23c82a70bca09f41ef81db03aa0fb20b8cd5b1a8e249c6bb838102aa1f0c00c8255161e1eea094c9210ffa140c43e85ad0b1e238c1918221124a1c0408180b70fd6223435686af039a04a40b8890903b612ec389824503e600c20cbc9210b52008c471858f0c561a6c0ec887d0ffa2a8a07dc4d511c6248435381a104860e5c38b853901f6064a022c8cb12b100b6490802d124e248c0cb891e805b00b449080450342247c151c87d0de6078e54081de834318b42c44007970e1f540108019136e001a0cac5ad0d1617ec10b4175959606840108019136e29da070c90309e6294a04ac97b0f1a16fc2cf402d924e248c016891f124221f404a403992f6167c28f402d99de1bec49080451b06351c4938923155e03e45c380a501560a3c5a4802d070a05d44928cb1068200e40ba892512420d9c49140399586152c35385bf18de247c59a87630b5a0e8412384a9079e2f1459f874116320684152876b0fe602cc65c87fd10fa163c23a83bf08b6077c2f9804f007208943848825108e167c1308a4f0a3e0d940ca82ed08f20a9c3e98d7b06a6353c51a87bd0c8215642258c590c060ddc3ea80d901c22c920bac045123e119449085ad0efa16fc40486bb0d4e1f9409d887d05e213842cf8513158e2584035840301ba065450f856a805b1bec49080451b06248c5c38aaf01562e3c07c80a5051e2d24637802d11ca248443e87fd0942163c4bd813b0efa1f9435386bb0b7e1084270859f0a2614fc2f98ac712c2) (ReplayFast.packedGroup 6 0x1df417887e50d76056c3d4817b0ac21a2c0ce8a9709fe13d4038806d14661e044658a6e8073249c0168923123e119401e8b9b031a31bc62c8bc5166a2abc5c3854b01622b0c12386fb14ee318463b80f903b6171c05283d5051e2bac3b58a850166072c6778d5b1a8e00e43f28533124a32c410e83ff0dc6099c0ba86e500c613d405c86030a8628245a681bb0ac214545a7807106ba02640b1841e8073036c6378c59178a2cd45578b870a9600b4491891f01622b0c123803d17361bec53b8c6118ee03e40ed85c7014a0f541478aeb0ed62a1405981cb19de1ff419184651ab60894426883b0e161c2417689a50b3e00e45a580870e961aec2708a670b021c0c0a080ee81b7249c0168923123e119401e8b9b031a31bc62c8bc5166a2abc5c3854b01622b0c12386fb14ee318463b80f903b6171c05283d5051e2bac3b58a850166072c67788690ffa1c940fb874b05e21aec0ad812f0a86123c44c80db033904be59a8aaf170e152c12386fb14ee247c4348d5b005a05ec077812f12322d2a0fbc927005a248c232818d039633bc5e28c6f124a32c41ff86e302ea018c2a180db0402090a078c925054201b416f826703e603c2071c561042d019649282a1163e038c03281eb01761d7a0d2c91f005a21a4427863110a2067c0978547158215ca06dc02d0396248c191892709ea02e40948101034a282449b80db03fa177c0d6418d83960c8c1f9827d0ad20d341a786030466067412181f70ad5050644c87cf021713d40ce40ef98de31646308c77124603e45c381db0b8e02941ea828f15d61dac54280b31a8e249c37583110e6612ac57387d5060a1552043c225134a31bc4918927124a32c41ff86e3163e05d427a80630a86206c519856100e212bc0b78a8101ba032a031cd5b1a8e249c3758733157e107a01ec91f005a248c49388690ffa11940318d83109e18c441f810710a21c8c0f9819f007a0a840bd856113ee13d435d891f08ca21a439181f3017202ec3b08b270c060ee456784e10b220c64117403d978a2cd45578b870a96249c0168923123e02c456182470b6218946378c5918c231dc06387fd00c6360c41f810708ca213c43486310e4607cc0cf810b195e32e4392854711ee23f426a8087059203bc5a58bc5170e16c43a08c6f18b203e405283d5051e2bac54282470c4a318463b80c7007a248c0ed85c70ed602cc6778d5b1a8e249c37583110e661efc1938a4f152a35ec0858925195e1d2c0c68429146a21246a7814082f7247c434817a854324941ff806d05be099c14e417b958205ea0cfc631005a249c2a1819f061a24920cfc63105c6274427a8603103628cc2b0807107110506161849b0849042e49383ff05c6274405c80bb0c061d8406c8acf06de164450840ef909e248c11087fd064622d413e85e5154a09f44348923064611941108a7d0c6220fc16382b10a8e1c8c46f81ad0e061f643548a3280c7042c4fc82e90782007c00b8bc5166a2abc5c3854b005a248c48f80b11586091c2d8862518de31646308c77018e33bc19180ef123e1194491802d124e0fcc13e806304fa22d41f984d50782248c3fe8323044a20ec33189a5017202ec0a0898f106e237c16381ad0dee276c0f982eb137a1aec17d40638232067c2b4834d069e2c740318a08833f22d449383f309aa0f0448f802d10d21ff4232872303e60bac17886bb02b6067c27a871713ee16042b0817a833f247c016892707e60bac178815b116a238423282a1124e0fcc01680b9017620dc59386031412036456789af0b22067c32442a193ee158456082b481df03bc4918aaf01f2076c62c8bc50b8e029459a83d5051e2bac3b58c6f150a152c56182470b6218940598cef123e21a43fe884d10761c2c384803916960a844be8587063103be0188b4b10fa021c0ef4031970e152c55785b10e8231bc07c80a507aa0a3c5758a85048e18946308c77018e00f449181db0b8e1dac0598d5b1a8e249c15080ef01ea05542568031083d0c665a38892854316c43a080f9014a0f541478aeb150a091c3128c61007a20946ad8d470faa32ec20f88470dbe158c30887be82331f943f584568217247c016892301622cd45e2810b0232042c5e28b35005a248c48f80b10646089441d870b0e12269415080391695046608c8b4b10fa021c0ef411998de316455780f9170e02941ea828f15d62a142a58ac3048e16c43128c6118ee031c01e892303b6171c3b580b319de05443f282a0810f1ff4491832314e6140c35387b7010e2a2a01cc8e10ffa13542cf85af007229cc25086a7155a1edc38185770a76013c27a811914d90a866378c59155e03e45c380a507aa0a3c5758a850a962b0c12385b10c4a318463b80c7007a248c0ed85c70ed602cc677802d02a21d2c1508543061b1f3c44c84f5060715844fb42a198de2abc07c8b87014a0f541478aeb150a152c12385b10c4a318463b80c7007a248c0ed85c70ed602cc6ad8d47124e1bac188841f095600c20a8cd5b1a8e249c5c3892519621b8c65c8825108e107c2b189790dd61ef400d893f0619042e48f846505da09f445a8bc5166a2abc5c3854b124e00b449180b11586091c2d8862518de31646308c77018e03e40ed85c7014a0f541478aeb0ed62a140598cef10d223dc47e83231ab613540a885af06fe042a0a8cb4b0542))) (q (ReplayFast.packedGroup 6 0x2f143cb8aeb0ac207140e0876b150a15ac363817501f60bbc1c580f6803f13cc339867b052500764928929066a249c1f9814707ca0d3c1a6826b123e00b44348465050e0ac427383c90cc61b9450489370e4603ec2b2401998de18944a980c6802f00b44918903124e00640a18145126e00f45618cef11ee23f409d8b9b028e2f1462c891f166a016c6c1801d002e007c1e082e913f200c403c80951695007659a802d1246240c00c8143028a24dc01e8cef02762e6c0a38bc518b2007448f802d1246240c00c8143028a21a46378c59178a2abc07c8b87014a2cd41ea828f15d62a140ed85c70ed604ec5cd8b8f174611941918937134a33bc47b88fd11c6051c0a48095169601743a5877d123a143c01c8773118e1c8c164879f0f4229dc2b58caf0166318410f868b18ee053403181ad0f9e0aec552405d98de2abc07c8b87014a2cd41ea828f15d62a140ed85c70ed62e3c5d1891f19de152c4918925196203cc0ba86c7158605442d88adb04b9016e491886908ca0c8c49b89a5109e20fc39181f300a6249435d852700b60bcc22983b100961614496405b8176180c3b0840880a724dc19186d50176089a01ec601156100762a58aaf1586007201cc2f10d7613542328923064623dc47e87fd10761c2c54088df125a299c2c684430e06122c0d686af0d2e053412189db09ea1e7c519401d950e021200cc923005a249c48f84650ffa21a400c83c1003a360c4278631107e041c42880f10e4605ec29386bb03e6158447189f709ea02e405d8761164e180c1dc8acf072e16441178b47104100766378c59178a2cd45578b870a96249c0168923123e02c45618247003227e453b8c6118ee00e407c81db0b8e02941ea828f15d61dac54280b306660ba41e0801f002e33bc43488f711fa119400e8d47005a248c4938cef00722abc07c8b8703b631645e285c7014a2cd41ea828f15d61dac6378a850a96247c0588ac3048e00644fc8a7701660ccc1308c6118ee0f046628869064611946ad83f304fa063408c8b9b0b62031c19b8a4f152a21b4029892707e6046413e88b5078233bc3fe832308ca356c112884d1076198c552803d0d762a040658a670b0203743818b3300b500f649383f31a8e249453a81c71a9e180c6b1895b01b200f2029c0f10a4e1aec0ad817b0ac227dc02984e900ba0b4c301401d80f22e6c0e581a500da007400b8cef0ffa0c8c493884d10761c2c38480650b3e1aec540892d0b02110c592820d15ce145a036c0f10fca149c46387730d76056c256817b0bce15840ce887d152e13d45a5807100da01ac4cb80aa80f32cd45578b870a96091c07c81db18b2171c05283d5051e2bac3b5891f08ca356c6a385b10062030c5a58d6f1ae202b436f81950bfa11c44178188807b1f1c0ea8d76803300e4662802d1246249c677891f10d223dc47e87fd166a2abc0588a87158631bc62c8bc501f22e1c05283d5051e2bac54281db0b8e1dac232854b1ab6351c00c8d83109e18c40cf81a50a8e1c8c39286eb06221ccc5cd80d103e60b2456a8b2f18c20ccc3a082610fe61f544248337017e293c6a78a951ac6256c6bb870d041611e4153807908ce0b3c222860316960ee42df8a730de61c5200cc039198a00b44918cef166a2abc5c3854b123e02c45618247150e31bc62c8bc501f202941ea828f15d62a140ed85c70ed6036c05e8039005a248c4938cef0ffa0c8c59a8aaf170e152c48f80b11586091c6378c59178a03e405283d5051e2bac54281db0b8e1dac2328225109a20ec3858709134a00645cd859f0df6072c0c68a770166318463b80870d762a0453385810e06050401e4019807233140168923124e33bc59a8aaf170e152c48f80b11586091c5438c6f18b22f1407c80a507aa0a3c5758a8503b6171c3b58d5b1a8e16c431280b318c20ccc63b8261018e0cdc5278a9510da00646a38d5b1246249c6778c5918c22f146378c77018e0cdc5278a95064608944d2883b109a33143fe88b3116a09f43318aa5017202ec41b80e30d761f3c54086eb0772299c2c082e50c060eac5d78bb103ce0562071c6631a8e249c4928a75038e353c3018d6312b60ee43e38a811aee187425786ea8033030c2b18979199a000c00c8253197502f601c802d1246249c67788f711fa2cd45578b870a96247c0588ac3048e31bc62c8bc501f202941ea828f15d62a140ed85c70ed611946ad8d47116a06345cd85b10c4a02cc630833318ee09840638337149e2a5443680990a8624fc26487410b5e2d2c05e82f50fca0c3206dc08517361bec0e58a77016631841998c77007a150c06d87e50281036e6ad8c6f1246351c493892519621b8c0ba89150752158c4bc8ccd00322afa042ccc5170e091c63780f9014a0f541478aeb150a076c2e3876b1ab6248c6a389270b62189406180b318c20ccc4bc8c770006006406380850faa0cdc65d8ccd0ac50266662886908ca31646ad8c6f1246351c49386eb0e6635ec3e38d771ac6353c05f8a750faa231c3b982c90e8100f662c8d5b1a8e249c375873315ce115201cc91f005a248c493886911ee23f43fe832308ca00f45cd81cb031a06946c18039002e007c1e08099078223dc47e87fd123e213441d870b0e12167c032877d0d7613842878513125a032c533858108061edc06e83ab00b60574071409981e2) (q (ReplayFast.packedGroup 6 0x331449286e3155e03e45c381db18b22f142e380a5166a0f541478aeb0ed632c4363881518de2a145c7891f10d2005c2a58d5b124600b46a389270ffa00940108025003a1ff466289250dc62abc07c8b8703b631645e285c7014a2cd41ea828f15d61dac65886c7102a249c1ff8c6f150a247c4348465002e152c6ad8923005a351c08389d104ce0c8c04282211586091c0ba8915093a01145cd85b1003232e466684c7152a33bc1718aa5063e0bf453a80b901760c246a787611ac60164452806502e500866c18489169602142bd8ac3048e05d448a849d004235bc6b8883110660e3c1c88b25095a1e540fa806b0faa0172014c9290df21b641f2832904d6360c401840d09ce018c3cb86e50cc60714321872300522d2c1c5805a80bb32e43dd8b1b199a064a010ccc5124a1b8c55780f9170e076c62c85c7014a2cd41ea828f15d61dac65886c7102a248c6378a851586091c0ba8915093a247c02d83a70df6131c53b8ccd18c232e463b8020808b0ab4301890e804b24943718cb1123e21a400b8923005a249c0228d8309122d2c0e3802519de2e6c02e402584d610543fc8603004a116202dccc5124a1b8c55780f9170e076c62c85c7014a2cd41ea828f15d61dac65886c7102a248c6378a851586091c0ba8915093a212448f8b9b0b6200640038cb90f762c6c66683931605011649289271246016c01640298ac207042b580f701f5007602284f3124e00b44918017003a24a41f9891f0a62119434288690b6e037403c82f10336007c4c58a6304a21f8c104870b09c22bec0388005140215fc50683d102de1abc0c88613034e00a203cc91f124e005c00e80450b6e21a449286c10ece06c43318928805316ec0144045808a00b400e892712520fcc178803080c707a443f4045955e03e45c381db18b22f142e38017124e00b4491801d12520fcc2a58c6f014a249465886c112ce1a4413884e7123e2cd46c18803069a1e5c372846510d20f542b08085051e15ac5618aeb00e2091c3b58a8502ea1b1c0228cb9003216c45cd845903160f22022c9291ab6351c4938cef07f60ff436182230e89007600b88e100c61f9400e87fd008a007400b8923124e1ff448f81e103621b0a022c7050c6618d45408086803b005c031877d003a0a5447087fd090a0114178891f02e221a43f284f10e1616e423f885f0ef61e7c43c82be803b249c1f9802d002e1ff448f8869003a09f4056401d805a248c00b892719de01e465780630e96247c43482f10ffa2e6c04a86bb1696056c02e83e11b060d1411081070f2222941d681071246088413e832314fa0b1c20382fd081a06b404d801c815b15a41a6834f0c062c7433189b081571e9c0cb8a3280f300b44918017124e018c17888e1123e02b40e5807910d21ff43f286bb02b624343a987590e1621e42cf81ab119e232c3d280aa815b005c48f886900c60bc43fe87e511c2135435d815b015a249c016805b124502b648687530eb21c2c54088790b3e220c10181ab0c8a233c46587a50d5e02ae2a4821b021628ca031c0630742247a043c91f0d0a13cc59d813680c7018c6588925002e31642a58d5b18de248c0168d47124e2abc07c8b8703b602945e285c70ffa33bc04386fb123e2cd443483d5010a0a3c5618aeb048e1dac5428a770d8e05d46308c770156021c0168923124a249c156890f13a2180a055cd8309122d2c0108cb9097a35bc6b88125106220cc1c78391095a2c9425487e90fa9021e3fe8063173602545a58923178a31bc5c3802d155e03e42158b8f174632c462c80a5051e2bac542817503b6171c3b586c719de249400b854b1ab6351c48f8b3510d2021c5578b35123e11944918bc518de2e1c01680f908562e3c5d18c59014a0a3c5758a8502ea076c2e3876b0d8e33bc49383ff002e152c6ad8d470786088409a810715861c9c003801919761ef41938a4f152a1b8c133832305c6209451a831f05fa02e405d82611a9e0c243b08d630f2222940b98aa500c9021e6c1808515861c9c0038019197604946b784bc810b21fc19680b7163e26c2010cae7031e008407a84ad095501e61388107068a08844e9832b114a0fac18f8a4480cb35bc6b8838d06c620c441988f30e0606ec2b08b4e80c7019449389251246071c0168079162a0d3c301806280f3249c0168923124a016c6c18cef0dc632c45cd809516960172036c1e1039d01961d0891e80c70094388405d9a8e248c5e28c6f170e00b455780f908562e3c5d18c59014a0a3c5758a8502ea076c2e3876b0d8e209413080170a96356c493891f166a09245618727003232e44238a4f152a001c3de8a35088e0c5c6b78d710f8620c4419838f07222c9425682bd08f9001e62c8c6f1246001c00d827912a2184452b8b25151d001e5618c6f165a001a02dc271020e0d141108059029e22942a7831f075a103400ec8f30391005e493802d002e24a40a383f3123e1194434801d006200e638485268063247c49483e50fce0d341a786030cc6007c2b0868506f5007e3f2891f08ca15ac25a84bb02b605ea00ec925123e249c0168923002e24a44348c59155e03e45c381db014a2cd41ea828f100e2e3c232814707e6356c6a386d904d62e6c5d1801d198a0c8c27386630dca1c8c00f8cef1252249419a840d0876360c13586e31962051c1f98c6f1246) (ReplayFast.packedGroup 6 0x5c6a38b9b0d7616c45408019034232e45a5800709b501563be892310d2119401c84a50fca0f341a0860300aa290c00f87a10ac21cc44fb4055844a018a020c02d1246249c00b84a500421f9419e8221109e247c52181f3064601742298b2713ad00de49183cd00ba018c59380b906f9008600b802d12460f340108047006e095402a8925124e07c4183827314121294301804080ab248c0ff820f0495013612d8928806f247c493802d002e0084252846510d224944918341008e0f34102826700ba06f4019837d044a099439280a70fd600da01ec2210da9008600b89250042249c0f88923005a12941a0830704e601741be4021924a005c491802d124e0084494833f068224a412f805d0295008601083a1123d00864928017124e0f9c6588aaf01f22e1c5e280a50a960084561840f051e2bac637891f166a00c410f8055005a247c4938017009a00f202ac055005a005c02e892504ce248c1918927094a0d04301802115862f1462c8b1f0dca290c0f98cc5124a1b8c48a826712460c8c49380170e3208145578b870a96091c1a08cb101f2076c2e380a5005a103c1478aeb0ed61b1c25283ff079a0e146a3837d059601a41e48b9b053a16c415785010032039465c833d199a360c67780e080bb248c1e6804b0446112a02accc518de32c455780f9170e0294016840f051e2bac10f89250dc6245413389230646249c00b8719040a091c4348465094a0d0430181db18b2171c3b586c707fe0e146a388fd11ee08cc17186d5163e23bc6778d83044624dc52189710e4a0c2452782cb126201a41e481f3173627dc14e82c90b62070416e82af00321d041e58cb900aa33343ea839c807b129449289230682180c1ff83cd0896099c49b8069007a0f22026c02d1246249c48f8017094a24941a0860307fe012c237837d00d20f2401ec86908ca249419182b3053a0a7c0f987eb163e1c8a010c02d1246249c00b8925079a1294026892308961cd449b4017924e00b44918017004224a448f803d11c61ff402e87050c5a1aec191821100ea119429988691502011422e86cf08861cb412b81ac80bb005c491832304222494183826705f900c65c38b3507aa2e3c48f8247083a00c201ec923002e08440108929005a0c8c3208925007a13d45528839085a09fc11b823f035a027c22183b904d21c5a01ec923002e1d3c6378aaf01f22e1c0528b3507aa0084494891f124e00b41d08bc5054a204402e8641195e1b1c662828f15d62e3c108803d150e152c56182470062087c1928925030e0c8c47b88fd0ffa33bc4718d5b08ca14cc1aa80651b0601ac48a831b19b60ba43838ccd0eee32e43f981f500da24f45a583c70a0606da035cb35123e351c49383dd075233346b78d710dbe32e441886110fe612ac0358b4a80eb248c1918211078604541a483470c0610b4179827f08a6027c0258235130501b6434846512521aec22f88ab0d161e4c3ce879b087a2474396862d150101ae2c786a7047101961918211078604540838349068e180c21682f3047e291c229405d80ba13d44918017005a0844191842d154a0aec11b81ac80bb017401089290d76019400b802112521ff448f802d12460c8c108886905e2056c035827b057606b411b82f70c060ee42708a811116172c42c406b92460c8c10882fd0a3208dc0d681fd0c060ee42708a81111621641e88a3c80cb249c0168923002e08441e1811506920d1c301806392460c8c179845300960ada02ec923002e1904492405b81be180a029c5610f2d00864918021002d00c653b89f9170e1e5453b8029927e0c42012c3db169a0a0c144860308b1008610889270d8609f419180b901760bf410a823d047604fa00ec92504ce0ffc1b081ef0749005e00e8017028e24a200bc01d002e00840a4814711c61ff43824021923e0e846588c59155e03e45c381db014a2cd41ea828f100e2f14575876b0d8e2494371892318de2a145c7801d02762e6c5d18175104a005c016891f10d21ff40a3854b1ab6351c0428ac30b62006465c8847093a0084491801d028a050c4938053124900866c1807b1696001c67781cc803b007400b8923005a247c010819b04121a742bf4021923e007400b8923124e24940108925123e007400b8923124e1ff4191826700d9008637c8805100624ec19184e7163d00760168927123e11944348021007200c400e891f08ca21a40108039166a005c02d892300420c8c00b802d0786088402e89230042088401683c30646247c232886900721f9449383f304fa1aec2338aa5017202ec01287250e46007c0f9856109820ee406f84e9072e177c014405d8ffa247c232886900721f944718ae509e21c2c2dc84b70f9e11ec11784430b0e2d1c337405b808a1ff44348017005a249c1f9827d015a2abc5c3854b005a005c3fe886900c62b0c12384891696360c232803918de31645e280f9014a0f541478aeb150a076c2e3876b198a356c4918d47124e2e6c35d85b1121a189400c80070cc62a0463080b306660cdc58d8cef017202ec1dc8261152a20dc301886d00ea14f4657403192520fcc01840458ffa2b9435d870b121900a651e84b6804b1aec0ad87fd0fca119438588411502167c53388830b02037438180aa80432f1400e891f10d2119400b854b1ab6248c0168d47124e24941ff8029003a)))) (q (q (ReplayFast.packedGroup 6 0x229c462891f09c6249402888b301422a0413e886911fa0aac4578927075600f43f089ab132a056c49183b113d61ea437281c701ba194c05c86031412193441b8a1a80b709f41f88a9b169e01c40f5805b13f501a625c84fa807b1194346854700790196219892080c7290c07d897e80af248c02b8271123e001449384e707e21b943318a430d86139c3728375044625fc03880fb055e1d1202bc0411249015649284e3123d014e30d88e3136a258a023c5430972193c35780c5164206ea000c923123e0004271800480830014271891e8063010401840458972195c09e400180022494020892500620002020c005064618c41108271154a247c028868d08ca16b4434897f0e5212cc540854680630c8c3188921020e0f0c1108271000a0c7c01882fd0612247c028897f0966249c40586b307e20064452854f01f6103406f88f3012100d634689910c32206c1d54001924a000420a891f10d209ac49381c70ff2023430188030cc6126442a4001800a00d448f8869166a00046628041178a360c4928aaf124e15b46ad848912422d2c1248ac30a96084c5168cef124a1b8c6588c59155e03e41ea861702fa2bac01f8915149e31846a38927061e171c32e86c7173631bc0228c770036184412e81550a4500d648f892504d600d42d6892707e2292c3ad40359242247c4348465124a09ac02080050646249c1f8896715ea139c4018407081a1b94331885d1362290c39283d1011e07cc4bf807101f60a6c15783090e8a098c111804b006901166a389250dc620541308915149e2a544368c591736249c6588aaf18de0cc465c8a75199a112422387c31ade35c411887ba8073057c1d5400180720004490846d0b5a247a01ec3ab097215aa000c039000a000424887fd008d000601c8041124a09c449383f1000a0424248803d134e072c27a80b9017606ec3fe88370ac2247c02884650b5a21a40ad84691502000406789ab163a07cc43880e7169e037409387030c12183a01ec005007201040848491124a09c430d88e509aa247c02885b902b6164c21c89a1007a001401c849100a22a0448f84650d1a1354472861b124a09c449383f109ea0b6406789ab03e604e201ec6e5036604ac4bf403980822494493800509ce259c4018045124e054c002805300822f1462c8b9b155e03e4002865b0016171c4928271124e0fc42268d5b09ce351c6c18cb1021203fc04781b31586074c2a589cb081e2d2c30b817d15d6110432e8a2d0d8e318401f803919de23bc130830106121bbc424829907ea0a343e98d7b152a293c01e8cb9123e2cd44d9825c80a7272c49040458eb624843cb8561008a011e48f805110d217aa022c27109ce1b9425982d68083249413880050d06247c028853108ca16dc434863f0c4e1d9c38484f70dca143201ec6e3108d00e63718824806f248435383de80670894299892280630d5c1ac8603007900a64fc8028804b0fcc0128412805b24f440a80219a8e1b7c4be8394803f0d0419189370c061b5200cc9d10c060b8a00bc4f5169d0016002802d002e249c49184a500ba0c8c22981e5167900160168923000a011c0108017079a08140de8033044a099448f800788ca2352002c927002e001438c8928800b00b400b8927000a1c6448f8465004221a401c8107008a001c032891e800f247c1d0802d124e008400b8007094a0062003c02d124e008448f8017000e00b449389e9002e129448f8069004100160028927002e008438c87b4800b001401689270042005c48f801f005a247c232802110d200e400287e5006200b400289270042247c003801680631ab435781cb0d76239426a815b006215842bc81b502e20524278870b062609043e785e8803f00dc02e892306461c64102891f08ca21a401c83cd0d76056c02084f10e16222400f847b0ac208742e4404188722b9201bc4a500ba114c49183230e320814232886900721f941e684f50172180c3e7893708a226f412781f308fe276c37b83c70bbe015c475859f06e100c648f846510d200e435d815b0fca007c2b585250e162a040c282030915006648f846510d200e449183cd00ba018c112821d003e24c40294007817202ec44384a5124624dc232886900721f9438c803703e611fc0b84005923e0194016892710d200842328039178a21fc0208d83155e2b0c2a58cef002e2cd40188055195e01ac0168923124e005c01084a50fca13d405c80bb0c06221c03680210fca00b4493887f0f9e005c02a8caf155e152c5618bc500622cd43be886908ca01046c18cef109a001c09d81cb037604a42b08a2f0a8a15ac56080dd075601c41eb8005003101b652181f3164d01ae35686af0396001c35d801f02b615842f389f70292205c24540698d760174229892306460814434846500721f941e684f50172180c3e7893708a226f412781f308fe276c405859f01d21bda032c927002e00b4252805d08a6248c19188690042119401c8065124621a42328039064601742528453040a23dc47e89e90fca0f3427a80b90c061f3c49b845103ce26f412781f3148611fc4ed884d0dee29ac1e3868b074a053402b88cb0836167c2c3856f13fd01961798225043a007c49883028033100c589400798de2abc07c8b87014a2b0c2a5840f051e2bac10f892303b631642e3876b150a02cc12389270042) (q (ReplayFast.packedGroup 6 0x3744f585b902b6164c16089ab084607cc1d584030b35005e6ad8053003600c46b78d7109ea20c40348703002e1bac54d801d8fd60b7c4c0401b955e2cd4028891f178a316407c842b0c2e0c3c2e3855f15d6197465886c7124a2e6c6778927000224a40208ac30a9612442208a81145a318401f84bd19722ad4596801d12a218443f5803c800724844938035123e000c48780bb017213e400589228007000c491400b924a099c3b08921020e072c1e18631044e01644bf80e701aa035c038802b06d20dac54940039b062abc01a891f10d21a346628bc518b203e4490842b0c2e0c3c2e38cef124e000419180411586152c2718441124a32c43a386e304ce2bac32e86c7102a00946ad8003021204045608c6f150a00b427a80b900d224dc01085331321000e493891f09c624940128d5b19622f1462c8aaf01f224845a5842b0c2e0c3c2e3854b08821d1c575865d0d8e099c191868d0396000453681bb09ea01a4001800b003609e4039831105aa140403e8183082e102c0b58169013a2912001c91f09c624943718cc5102a32c4232868d1a8e33bc62c8c61007e1a4c48a83a91ade35c40448629000500b648f868d1582138c4928b1f0dca016a012c921039603b41e6802508e60d0c080802b0675000e0348cc519de00b437182670042000c23085451322140428a87eb130100d64918921124e00044948323123e0144020801f09c6360c49282210c62099c00c8aa512fe0d2425980591502014c01a4041923e1a3405b86010a8203fc37281091582016a00fcb35123e0c8c5e28c59155e03e45a5842b0c2e0c3c2e3855f15d619745cd8cc51a8e33bc4948ac30a96138c10c8925196228b437182670d8e00fc6308815122a014c01880b9003e356c2b183a9199a35bc6b88cb9071e2ad441882e6803f2484252801e8063247c271892510d211943468b1f11de1b9402d87250f06290c01e85b90966047408982b90c7a24e2016c925195e12fc3f288ab005900961a0860304ce0c8c102801f00aa23ba00ec739003609e400e400b978a2cd41d14001924e00040058903000a00943b7802f0c2a23a430f4025804a002c00089030ede249a012c00b124e06c40008005120600c44b383f104e20d3c34888eb12461b9430a867500ee0124017867d0d060cbc58f86d5126e0ed4012802f0cea240447d8615141a13540cc839716aa1b2c4c340318002002c33a867d124e06c40028903124a1f943b28683097e046c01888d70081011e490887d1651010649287e5000a002c34184bf0eca000448088fb0e06055c3698663130d00c649287e5097e185401888f5075607b40eb87810c960a2c1a54031924a1f9425f84dd1506277c017402596762be2005c0310016000402b88a7115e001448f868d08ca21a44b58ac1124e08b43148921107a00944104031924e00c42f2800a8063248c0028057008e247c0288063006210140028057008e249c02081050202249413b805109222a0402d86e50172180c41b853c80c7248443e81df09222a0202dc91f10d21a341cc803c8063001402b8001115e011c028891f09222a040328005001600c449340558986020c1488864808f002c4938047123e138c0024047924a248c191827d082a1fe40e3860311de1b0c49b84c301060a44168403184fa10545368055017602e43e84027923e195426a864910d208b200bc1dd11860eaa005c0050016247c27189250062248a005c00b123e21a423280050d1a000402b88a7116a135400b82970265005e0028057000222bc45980a1124e247c271892507e209c40288a810016119434688fd0556229c45a856d012a248403187eb002e1a5c01384d50972195c2a1804709da10143d480cc804f009c001854500b5005e0028057000222cc45a88fd123e014400584e3124a09c4050892707e215b4031809512422a0426a886908ca1a3415588a70c9601ac21f854500da029c00b406389c624940508a8110d2119434682ab0e4a018c01e8097087e0b8446186e70eae14b43d9400b923e21a423280050d1a015c00088a7115e249c38c800b158218a42c3883d1041002e002891f0d1a002c05b866310d209f418e87eb00ea1abc0d98405073200f203ac00100ae22d4002891f0d1a002c15588fd08ca02dc331886904fa0c743f58725087e27c449080ff02120e6401e400b80ae00140298001123e0014271892500ae22bc45980a1124e15b40288a8104fa11943468cef11fa229c5e280790d4e1a5c4908b4b0016034c25c8543007a145427a86e51245002e6ad891f09c62494050892707e21b8c6628cb118b22abc07c8b3507aa185c2af8aeb0a962b0c2208a2d007e245432d8b9b0016171c32e86c70666293c2668c6100a22a0413e84650d1a0aac6c18075004d01e648f800500ae01441518001123e0014271892500ae1a3445980a1116a229c46289270ada356c1f886e3198a32c462c8bc5155e03e459a83d50c2e157c575854b15861104516803f122a196c5cd800b0b8e1974363833319de293c2668c6104fa119447e82ab1b0624845a5807500d5009e050886908ca0aac1d5803d062a26ac3f0815b004e1ea429b4075800618442a28a15165a2ad453a8af310da01d43f5805a80eb247c271892500a22a0403182df0131016e03684f500b501b6372892280d700140008057116a) (ReplayFast.packedGroup 6 0x6042d384cf00e209b42ad803f0a522574126814d009900c6018816d05b500860008a3b10fa2a04368891e803f000451d887d003e2a04368891e803b000451d887d112e1d62001c9230646000c2d6891e800700040298a3b02f2006c0a28143126e02bc3a1827b126200fc0018a0900961ab408f82448007000451d80530276052401f803509ae163c02186a703b2000c00d8145028624dc05780eb08d6143c00b801910fa00744a780371236251c027851b0a5e17742258379123e012401040539246006c02a89250616014c477405584ce2492029c0af003501462fc801a809b0dcc1ad81108007051c001404989ca183416640478d4e241c3644045940a2862003c0070035001600289288087238c4944037806e24a2020c3df125100fe2818928807b032c494403984d224a201ac5af125100ce37989288063168c494402f919624a2016c785125100ae4678928805318b4494401f8c5e24a200cc8f71251005e47e8928800b248c00b8019124200142358225123e21f40ef40198032045c4f0812c8033001414080af0e1e17e40a181bf1245005e002828112d2248a001c9290292238c3824001923e09f4015802d0006000456185db0036001c5c380a5061e051c0e180af0b6e198c434803118b2249c1f987191ab6292c162876719de272400f89030ce621f44918c6f15ea054c4028b4b142e2b7c4758b9b069e024c3c38caf044623b457e802f051e019c02f880702ee022c26b83fd166a005c28e8d4714261674098868715e219a41308029003100c600d82ff124500ae13e802b123e000c00d84a3124221f457681de8057006c49384a3124200ac48f8aed06fd00b600d89250616001c03780af028e0fdc138829f005a298417c82a914560d7c493400384fa006c4b489228003000c56880008007000c493401f8d5e19d428340038006007c3ee810d010208a200fc0030146248413e8147068a07ec4a18411006618ac05b896f07e616f400f400380660fcc13e8147016e292c01a83f3028e09f452581c3016e150400181d113fa020401840358946248443e85410da2247a001c3f3028e292c490868f112e1d6c4b7804d06ea19e4001403387e609f40a381c3016e134437e807f0bca292c2a08031124221f4368891e8063041448f838713ee24ea017c93100c100a65c38b3f0052124a016c925061605fa00fcaf71496011a004c8ef094e10b2003c91f015e00244908923000e198c493837f153221f423181de800f120419180af001224844948535124a007c46980b51272001c11089ee80332a1400c402b964624a2013c54d086100666a3897d0dbe0062012c9210d2a181a002c0011246190448f800509c62492010c7790ba5006e002800100361904491401f9252234c4ff8938803b081c490401b923e138c49240199596212448a8019149e11e454a828d1af6109a00ccd830531005e0d1891e8003248c002800109c6247a000c019002e23c400040178032001400b802e803300040a380010276006c00c8005123e24a402882a28037000409d801d003e001449488e5124201444938001092213545408021124a0014000801b035e09bc372401d803e001449488e5123e21a4346846500a200040a4849112fe2a044078053007a007408986f50c7a247200fc019124e007c492800101e6088c10e8930803f360c00f800480431fac492816702c20594010814903520f4c372863b04ea2472010c7c504de1c7200ec869000a1a34232856b0966025a00cc9250002249c0a18018800723ac02340018006001401780010006001400bc92912060a1424885c30b8a0962001c0030009002e1918a028007000c00087fd1251000e0018922800f21f435a81e28007000c4938007123e0004494805100461194346887d03be2a0401986a2800f000c000800704ce247c49485090d1a0c8c2d6896b002e088431882fd00161e0a00bc91f1252142415189288017182c02d4007923e2494001868d000224a4284896b114624a446987e5097e186c471893901fa1a3423280070ee6011401c40039246005c4908927123e138c0018d83121e02ec05c800a8007000c00b80011252008448f868d00a224842488a81004a0074084801b00b60874299401d923e1a3400b892114da13d403480b9017603fc5618051000224a400184911502138c47080211a8e249c5e2897d0016007447e849e803b247c346806909c6249400089290556099c0138d6f1ae220a436f86eb105e055c00e8990804f247c2718cb118b22abc07c8b4b0856185c18785c7166a084c3a38aeb0cba1b1c34680690002247c2718cb1124a014449484911502152c6ad8869166a33bc62c8aaf18de2a1456584bd19722b9c63b8c61074603c41884025923e21a4232822d12ea18a406486ec8043247c49384e3004a249200dc91f09c6249434681091582006a00bc923000224a400188e50c360aac490891f00a21a3423288690922135454080171b06010c08380270846212c36688cd13d6123402d88fd0c6e1f841e986490242168200dc109020a040402d860308de1b9200bc051000224a400184911502247c43484650d1a186c2588925169624846a3892704ce0c8c00b8323000224a430d800309622494133805109222a0448f88690d1a2484493834100a600c427a80bb0172180c03488870f5a))) (q (ReplayFast.packedGroup 4 0x2a000c00d0762004400a800f124600041e883bb0786007448f40018036248c19180af001a004400a822b008e001401a8025124e247c0178001003600340088015000a00d4017810f015e011c01d81f900610006075886900020174091804f121500060028035005e007c0108923021e0ec401880370096291c00c8983048a0fbc4278017107e110c4b88723118e053401680290672009c000869f1251009e01387990f3e1bdc32f84c509d900a6000892d1251009600280350055003e00d80110456003c0548924803b00d449080250205005600d8149003a0112009c01b002600540a18044800b001402940258052009201bc001147500160008004806b000402140338002121a018c001008100be000884a805b000401c402b80022472014c0010065009600087aa80430004017401f800200aa00ec0010aa100660008494802f000400b400780a600040bc40038036014c0008179015e000c0e180070086163c43e801d0032005c028889703721abc2f9891b003e00a401e80dd000a143c48e8403124e10dc0b787ff123e060403885d30ab60b6a00fc053000205e4001801d00a2006c0578897038606e4357890b009e246c43e858f0be6005c00c8ad3000e010c51d801f004200b4287891f0da200942ff85d31246089458f871f0062) (q (ReplayFast.packedGroup 1 0xe00089210046000a000c001000a000c49040059246006c00380af13e61c3c0a189370012002c0608a488003248c00280330036088405780010026) (ReplayFast.packedGroup 0 0x1246249c00180010036001c09d80af13e5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8900400600000800000a000000004000000088000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8900400600000800000a000000004000000088000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8900400600000800000a000000004000000088000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 91, 122, 157, 159, 183, 205, 206, 218, 228, 231, 235] 0x8900400600000800000a000000004000000088000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j14.mp hpred)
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
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

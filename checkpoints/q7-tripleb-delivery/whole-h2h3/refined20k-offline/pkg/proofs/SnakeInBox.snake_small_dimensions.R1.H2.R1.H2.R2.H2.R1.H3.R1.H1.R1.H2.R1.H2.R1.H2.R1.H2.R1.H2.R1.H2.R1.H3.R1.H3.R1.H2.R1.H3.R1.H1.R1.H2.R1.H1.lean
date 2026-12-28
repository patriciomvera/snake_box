import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e23a473869)) (.fork (leaf 0x16228448889) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c436831) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x5602c)) (.fork (leaf 0x15229c52889) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1e638c69873)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x20238440861)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ca1d432845) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1422644a889) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be3746d89b)) (.fork (leaf 0xf21d439865) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x13a2540e815)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1e234466851)) (.fork (leaf 0xe21b43582d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1c22844e891) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x19a2744688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1141bf)) (.fork (leaf 0xe61ac31843) (leaf 0xc658523e))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16a2744a815) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c23646b8d5)) (.fork (leaf 0xf61cc31833) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1da3746688d)) (.fork (leaf 0x1d21a432849) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e6394718a3)) (.fork (leaf 0x18628c41803) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x1be35c4f897)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1a232463889)) (.fork (leaf 0x1ce1dc37867) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b627c4d893) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c457831) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc35867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba14426845) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e27c4788b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xb5d64234)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5789f)) (.fork (leaf 0xe619431843) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d03e0780e91c832054068)) (.fork (leaf 0x1aa2644a893) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be35c69897)) (.fork (leaf 0xea1cc29833) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x73066)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x19a32c4684d)) (.fork (leaf 0x1d21a433849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021fc3b86f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x10e1ed)) (.fork (leaf 0x17627c4e89b) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ea1d432855) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1422741081d)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1b43282d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2b44680d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb1d5c2b6)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 116 [114, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c631461883)) (.fork (leaf 0xda1a432845) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61cc29833) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2c45782f) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1d61bc3584b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x10e1f5)) (.fork (leaf 0x1c22844f89d) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e63ac718a3)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1de39c578a7)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d236464889)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023c4778ed)) (.fork (leaf 0x11419b) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xde19c27847)) (.fork (leaf 0x1e22c456831) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ba3646a855)) (.fork (leaf 0xde19c2782f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023e470881)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x11518f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xb9d6c236)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(bitC h 12 1 3 (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822fc5789f)) (.fork (leaf 0xce19431823) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1d239c64869)) (.fork (leaf 0x13625449883) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1be3646b897)) (.fork (leaf 0xee1d439853) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x5d03a)) (.fork (leaf 0x1622a452889) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10f1cb)) (.fork (leaf 0x1d21c434867) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x116a2b)) (.fork (leaf 0x1021f43d86d) (leaf 0x10e615266))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca334648c5)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x122814))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1b22e44c889) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be36c6589b)) (.fork (leaf 0xea1cc32855) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14e29451883) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da394628a5)) (.fork (leaf 0x19a2b44888d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1de3ac738e3)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 31] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(bitC h 36 1 1 (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2023045e8b9)) (.fork (leaf 0x1ca1b432863) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec39833) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1d61b43584b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d639c71863)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b232462889)) (.fork (leaf 0x1ce1dc33827) (leaf 0x124818))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1101ef)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c23746689d)) (.fork (leaf 0x1021e43b839) (leaf 0x10960b414))) (.fork (.fork (leaf 0xea15429815) (leaf 0x20230440841)) (.fork (leaf 0x1822c456891) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1e636c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x16e2a4538a3) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xb7d68236)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x17e2dc5789f)) (.fork (leaf 0xd619c31823) (leaf 0xc4581300))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1da3ac6586b)) (.fork (leaf 0x16a2744c895) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf61dc39833) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2b45288d) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1da3446688d)) (.fork (leaf 0x1d21c434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13e26c4b81f) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1e63ac728e3)) (.fork (leaf 0x14622c41803) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2e45b837) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ce35c638c3)) (.fork (leaf 0xee1a433847) (leaf 0x123816))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1762744d88b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfe1dc39867) (leaf 0x106605262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3584f) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3a4738a7)) (.fork (leaf 0x10f18d) (leaf 0x138840))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11a804)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1c632c61883)) (.fork (leaf 0xd219422825) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728ad)) (.fork (leaf 0x110197) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c4c859)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1a233464851)) (.fork (leaf 0x1d61ec3582b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1822844e899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ea39471865)) (.fork (leaf 0x19626c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xde1ac2784b)) (.fork (leaf 0x1722d452895) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1de1bc2782f) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x85)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1d239c728c9)) (.fork (leaf 0x1a224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xbcd722e2)) (leaf 0x1fa2f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1822fc5d8af)) (.fork (leaf 0xe619c32863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1a22c448889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x5a034)) (.fork (leaf 0x1722a453889) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10d1df)) (.fork (leaf 0x10317b) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d452895) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ca19422825) (leaf 0xced96242))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1b22644a889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1d439865) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x107151) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3a03c0700d119c32048050)) (.fork (leaf 0xda1ac3282d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822844e821) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1d239462865)) (.fork (leaf 0x15a2744888d) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 46 1 0 (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 104 [103, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431845) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b893) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61cc29833) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3344684d)) (.fork (leaf 0x1d61bc3686b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4781f) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1d639c718c3)) (.fork (leaf 0x15224444809) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d232463889)) (.fork (leaf 0xee19c23827) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ee1dc33837) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e22c4568a9) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1e635c69893)) (.fork (leaf 0xde1ac3382f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16a2b452825) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ee39c53867)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xb6d66234)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 1 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xe61ac33863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1de3b47586b)) (.fork (leaf 0x1aa2744a893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1e61d439833) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2c45682d) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1be2844f88f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x2022043c841) (leaf 0x110619430))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10f1c5)) (.fork (leaf 0xde1a433827) (leaf 0xd259d338))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d893) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21dc39837) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xda19416825)) (.fork (leaf 0x1822c4578a9) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43284d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1c631c61883)) (.fork (leaf 0xea1a432825) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1f23646b899)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13a2340e80d)) (.fork (leaf 0x17e2bc5382f) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c2344668c9)) (.fork (leaf 0x1d61ec35863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1822844f899) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d239471865)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x1ba354668c5)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b6334658c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744d88d) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746689d)) (.fork (leaf 0xfa1ec3985b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xba16c2684b)) (.fork (leaf 0x17a2e45a895) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235462895)) (.fork (leaf 0x1de1bc3382f) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023c460881)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14224447889) (leaf 0x13a844))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xbbd702de)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xd619431843) (leaf 0x11e80c))) (.fork (.fork (leaf 0x720dc19817) (leaf 0x1d239464869)) (.fork (leaf 0x1a626c49883) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61d439833) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x6704e)) (.fork (leaf 0x1d22a452889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21a433829) (leaf 0x12681c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8a1)) (.fork (leaf 0x1021fc3d877) (leaf 0x134838))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e440879)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ca354668c5)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2744d893) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xf21d432855) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xe21b43282d) (leaf 0x129822))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1ea39462865)) (.fork (leaf 0x15a2744680d) (leaf 0x1378be))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xb0d5a2b2)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x2023045c8b1)) (.fork (leaf 0x1ca19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16e27c4b893) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1c23646b899)) (.fork (leaf 0x1e61cc31853) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x15222414809)) (.fork (leaf 0x1de2c4578a7) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1d61bc35863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4e891) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e639c718a3)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b234464889)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x114a27)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021e43a859) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xb215422815) (leaf 0xda19426845)) (.fork (leaf 0x1e22c456891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc70881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x11018f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb8d6a236)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 2 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe2fc5789f)) (.fork (leaf 0xe619c31823) (leaf 0x11f80e))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xee1cc29833) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2b44682d) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1da3346284d)) (.fork (leaf 0xf21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13e26c4781f) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1d6394718a3)) (.fork (leaf 0x14624c41803) (leaf 0x11161b434))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1ba3544e895)) (.fork (leaf 0x17e2dc53837) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ce35c63847)) (.fork (leaf 0x1ce1a433827) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1762744d81b) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xee1cc33837) (leaf 0x107607262))) (.fork (.fork (leaf 0x101153) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b635c698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x110a1f)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c63867)) (.fork (leaf 0x15e2444788b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb4d62234)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 1 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1ca1d436865) (leaf 0x121892))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1722644b889) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1f23646a899)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xde13c1780f)) (.fork (leaf 0x1de2fc5782f) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234466851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1422744c821) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ca38c52865)) (.fork (leaf 0x19a2444688b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d63346588b)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023c4748b1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1021c43786d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x87)) (.fork (leaf 0x1ce2bc53827) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c72869)) (.fork (leaf 0x16224446889) (leaf 0x125643484))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xbdd742e6)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xd619c32863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1a228448889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c434851) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xde14427847) (leaf 0x5702e)) (.fork (leaf 0x1622a453889) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13a2544681d) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3bc3f8700df1b43384f05e)) (.fork (leaf 0x102a03) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2f45a895) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ca1d432825) (leaf 0xce595242))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1722644a889) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba36c6589b)) (.fork (leaf 0xf21d439855) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x102151) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac3284d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x14227448821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d2394628a5)) (.fork (leaf 0x19a2b44688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1161bf)) (.fork (leaf 0xe61ac31823) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61ec39863) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12620c09803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1da3746684d)) (.fork (leaf 0x1d21a432829) (leaf 0x12789e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1e63ac738e3)) (.fork (leaf 0x13224444809) (leaf 0x13583a))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b232463889)) (.fork (leaf 0x1ce1bc33847) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1de39c5786f)) (.fork (leaf 0x17627c4d88b) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1dc33837) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x1622bc1882f)) (.fork (leaf 0x1822c4568a9) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac3384f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xda14426845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11f637270))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb6565234)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 1 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0xe619431823) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10e1e9)) (.fork (leaf 0x16a2744a893) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae34c63897)) (.fork (leaf 0x1e61d439853) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x79072)) (.fork (leaf 0x1d22e454889) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da344668c5)) (.fork (leaf 0x1d21a433829) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x14227c4d81f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e639c728e3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x10e1c5)) (.fork (leaf 0xee1bc34867) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf21dc39867) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615429813) (leaf 0x14227c1081f)) (.fork (leaf 0x1622bc56831) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1942682d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb255d2b8)) (leaf 0x1f22e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 79 [80, 77, 15] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x19631c61883)) (.fork (leaf 0xea1a432845) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1b235c64859)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe214427849) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc578a7) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1d61bc3582b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1e63ac71863)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x1ee39c5b8a7)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023c4778d1)) (.fork (leaf 0x1422744d895) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xa213c2684b)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1de1bc3384f) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c470881)) (.fork (leaf 0x16e2bc538a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x12223c46889) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xba56d236)) (leaf 0x1fa2f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xe61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d239c54869)) (.fork (leaf 0x13625c49883) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1e61dc3a873) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x6604c)) (.fork (leaf 0x1722a452889) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a2334658c5)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xca13424845) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023c440871)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca354648c5)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x122894))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1da394668ad)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ea1d439865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc568a9) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21b43284d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1c629451883) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da39462865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x13783e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1ee3cc738e3)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x2023045e8a1)) (.fork (leaf 0xca18c22825) (leaf 0xc8589310))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1c23646b8c9)) (.fork (leaf 0xe618c29833) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1322240c809)) (.fork (leaf 0x17e2c4578a7) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1d61b43582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x14227c4e899) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e639c718c3)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x1da394568a5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232462889)) (.fork (leaf 0x1ce19c23827) (leaf 0x124898))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1131ef)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021e43a869) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xba15426845)) (.fork (leaf 0x1822c456831) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1e636c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0x12b826))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x10d18f) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xb8569236)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xe619c31843) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1aa2744c895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1e61ec3b873) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2944682d) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3346288d)) (.fork (leaf 0xf21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1d6394718c3)) (.fork (leaf 0x18622c41803) (leaf 0x11161b268))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2d44e895)) (.fork (leaf 0x1ee2e45b837) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ce1a433847) (leaf 0x123896))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1de3ac738af)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1dc39837) (leaf 0x106e06262))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457831) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635469893)) (.fork (leaf 0xe21bc3384f) (leaf 0x12a824))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10ea1b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x13e2444788b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb4561234)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 1 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1c634c61883)) (.fork (leaf 0x1ca1a432845) (leaf 0x121812))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1422644b889) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235464859)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x130830))) (.fork (.fork (leaf 0xe214427811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2bc4782f) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c234466891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1c22844e899) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ca38c62865)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x1da3ac668cb)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1b63346588b)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x2023c4768b1)) (.fork (leaf 0x13a26c4681d) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x7)) (.fork (leaf 0x16e2bc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1d239c728a9)) (.fork (leaf 0x14224446889) (leaf 0x125643274))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xbd5732e4)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822fc5d89f)) (.fork (leaf 0xce19431843) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x340580a012223846010) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1be3646b8c7)) (.fork (leaf 0xf61dc3a873) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x5b036)) (.fork (leaf 0x1d22a453889) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x10d1cb)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x18a19422843) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1141df)) (.fork (leaf 0x1021f43d875) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1aa334648c5)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722844c889) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1d439855) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x10c151) (leaf 0x4207c0e81b)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x10e1d1)) (.fork (leaf 0xfa1b43582d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1c22844e821) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x19a2744888d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x1ea3cc728e3)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 50, 98] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023045f8b1)) (.fork (leaf 0xda19431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x16e27c4c897) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1b235c6a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x12f82e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x18620c21803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1d61ec3686b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1be27c4781f) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1d639c718a3)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a232462889)) (.fork (leaf 0x1ce1dc33847) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x10d1ef)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021e43b869) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622b454831) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1e635c69853)) (.fork (leaf 0xfe1bc3584f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x2023fc778bf)) (.fork (leaf 0x15e2a4538a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b806)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xd619c31843) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf61dc39863) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x610a212422843084)) (.fork (leaf 0x1da2f4568a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3446688d)) (.fork (leaf 0xe21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x102145) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ce394718a3)) (.fork (leaf 0x12622c41803) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b897) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ce1bc34867) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d893) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21dc33837) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1b635469893)) (.fork (leaf 0xe21bc35867) (leaf 0xeadce252))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1d239c71867)) (.fork (leaf 0x10e18d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb355f2bc)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 0 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1a632c61883)) (.fork (leaf 0x1ca1d434865) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1da3ac728cd)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b859)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xc214427811) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1d61ec3584b) (leaf 0x128820))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da39471865)) (.fork (leaf 0x19623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d6334658c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023c4768e9)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1ec3585b) (leaf 0x133836))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1bc2782f) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xbc5712e0)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xd619431823) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1d239454869)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1be35c698c7)) (.fork (leaf 0x1e61ec3a873) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x6a054)) (.fork (leaf 0x1722c454889) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ba3346588d)) (.fork (leaf 0x1d21e434867) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1f23d4798b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1348b8))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1aa33462845)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd159b244))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x13e2744d88b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1d432855) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43284d) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2744680d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xb155b2b4)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x19631461883)) (.fork (leaf 0xea1b434865) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61cc31833) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc588af) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d61ec3786b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1822844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1e63ac718c3)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d234464889)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1161ef)) (.fork (leaf 0x10f19b) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021e434859) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xea1942a845)) (.fork (leaf 0x1622b448831) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0xfe1bc3382f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x11318f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xb956b236)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(bitC h 12 1 1 (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 2 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1c61cc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d638c6586b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61dc39853) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x19a3144684d)) (.fork (leaf 0x1d21e434865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1e6394718c3)) (.fork (leaf 0x18624c41803) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19231c62889)) (.fork (leaf 0x1ce19c31827) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x17627c4d893) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1ee1dc39867) (leaf 0x10760740c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xe21bc2782f) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ce38c53867)) (.fork (leaf 0x15e27c4888f) (leaf 0x11e635270))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb5563234)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1aa324628c3)) (.fork (leaf 0xda19422825) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b23544c859)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234466891)) (.fork (leaf 0xe21b435865) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822844e891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3a472865)) (.fork (leaf 0x15a2744688b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1d63346584b)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1422744a88d) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1be36c6b89f)) (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x17a2d452895) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1021c437869) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11d80a)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x76458142eb935626b40f842e98aba14ca173c97912fa2c7a172c56115a22c1a167c923059d0b8e1aa835703d10b8616088fd059f249c0fe42cd960e157404c823085971bd44d686ce85932c0c3a38bb10e810b1e08c811b03f10b165568a990a750b0e46588cf03e10b0658788f9035a23f215fc35306a207a215ecf9f1f5d09b61368df2857709b46f842b984da37ba15bc26d1bd90ad61368dea844b089468242b3844a340a158c2251a010abe1128cfe855b089467e417582ea33da155c17519e90aa60ba8cf2854b05d4678429b82ea33ba0bbc17719b10a5e0bb8cd6852b05dc66a429182ee334a147c17719a10a2e0058cc88513093c6394287849e31c2141c24f18dd0a061278c6c84fb08d4628423f847e310213dc23f187d09061208c3284a30904618422b984609441158c1484ef0944608427595fa1792139cafb0549027657d809c84e31d2c36e872484df381c42e8e0884db379c0008de884d7336c3728cdc84d31eb43d787b10f6607f4133c8bb117e2c7a132c1d51605098e085802f0221091652d8b0300c22c3211ec08d010d08ee4d789b103e108be6248c4b045318845824177999a0824667417599d633b40b9c1730df61bf45838177162105ce581817302ea2c1c37f8b10844f336c5ab8cdc844b33e41078cfa8443197458440fd997232dc6468b5081e703f4651400b801632cc6518105001609241278cb301e6318c6398c850016093c11a8cb301e632d464d8c9d191a3204638826318c1041663b8b4f18f103ce6518c59168a316a005c26501e6093c63a824918ce091462b823f188e04141128227045208bc110800b1f5a3eac5eb400b80162f92110c22117e508be11d8bfc845308bc60542278452306a112c2251855041611e8c3881e7093c1248235047e09046448c8b18ee31e46398c6318ca31646298c41186604141158227182630546078c0301e63002082cc23020a3072132c24f049208d464f8ca1191a09646428c7318ca098e6288c491682312a12ccc8d18ee2d2c63c425184a22ffc0ff8c0084a3089c601424f98d2082c6354249846a091462a42358492093c11a822b044e30946138c1f182630546078c0301e23002127c2411869092611f8c42848b0914120823d186d091611f8c44848330b40018c2e847f30ec1018c3c847b089411a8c28844b08a41128c18845308bc1148c08845f08ec1178bfa847708ec11e8fab1f522f5211ec00b17c508ee1108bf0846b08941158c16844b08a41128c06845308bc1148bf8845f08bc11a8fa91f4e2f4a11ac00b17c108be1108bee845708941138c04844b08a41128bf6845308a41158fa71f4a2f42115c00b17bd08a61108bec844f08945fa822704523e8c7d08bcc8453002c5ed422784422fa2112c225044e3e947d18bce844f002c5ee422597d6088657d8be680172bdc5ec400980122e44005421980122e3c005421580122e34005421380122e2c005421180122e04005400780122da40054005800a2cbc003420f800a2cb4003420b800a2cac0034003800a2ca4003400180022c9c001420980022c94001420380022c8c00141ff80022c8400141fd95fa2be458d41f995f62bdc58c41f195f22bf458b41e995ee2bec58a41d395ce002a0e8cae50015073e56b800a839b2b5400541c794ea002a0e1ca71001507064c5800a837f21c400341b990de001a0d9c86d000d06c64358006835b21a400341ab90ce001a0d3c865000d06964308006834320ec001419f9072000a0cec837000506264188002830f20a40054185904e002a0c1c713000d0606386800682ff1c2c003417d8e12001a0bdc707000d05e6382800682c71c04003415f8d96000a0aac6c9000505463248006829f191c003414d8c8a001a0a5c643000d05263208006828f18fc00341458c7a001a0a1c63b000d05063068002827f1824001413d8c0a001a09bc603000d04262ff8006820f17f400341038bf6001a080c5f9000d03fe2fb800681f317cc00340f78b72000a07ac5b5000503ce2d8800281e316bc00140ef800e16b400240ed800e16ac00240e9800e16a400240e7800e169c00240e1800e169400240d9800e168c00240d78006168400040d58006167c00040d38006167400040d18006166c00040cf8006166400040cd8006165c00040c78ace002205cc503001102de1ff8008816b0fec00440b385760012058c2b9000902be15b8004815b0ad400240ab85660012054c2b10009029e1578004814b0aac002409f8552001204ac2770001024613780008113061c002408583060012041c17f000902060bd800480ff05e4002407d82a2000203dc14d000101de0a5800080eb051c0004073828a0002038c143000101be05a800480db02cc002406b81620012034c0ad0009019e055800480cb02a4002404f814e0012026c0850001012e041800080930204000404780f60002022c0770009010603a8004807f01cc002403b80e2001201bc06d000900ce0358004806301a4002402f80ce0012016c065000900ae0178000805300b4000402780520002012c0270001008e0028025000d00860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x3062a58283194604142a580c10482325463d8281093608bc13d825109aa09dc6068b35181d04166468c93020a0902060cc77018231e22c2cead07aa3aba2c0c7d7161115ce582861f15321b943c441b7836e2c022b8c2d305b607a22b7c0cb019207a22b6c7eb0c3e1a2a1edc3db12b60ef22b5cb03032e05ac13245699a761d4c69e440f881e07a22b3c04103f1158652d855f94522eec51044d589aa3082141c28319550d8e1b18f728a9f0d8c7b8454b850632b2117c22f1899126e24d8c5c8a8f2c3c426896f11f1150e4558b0a8a732c143d8878c8a2f3d347a7851709e62c42296cb0f07b62c2c42689008a2f3d3452e8f4e8a1736343da8d8e8a132c143d786dd0f21058e5828b070f5e1e440b187a68a073ab44948eae8a031d7c10081fd09ff00140fc44fd9b9a097c6e544f79b3636746c68d8f1b022d9c6bc44ef8f422c1a276c3b916920f0a275c8110fa9137e2758b0c89bb05c423a44db80e601c413241dd83ba2c0a26bc25f10162c0c278806104c911c60b7816d160e202c581439195262a3c58f431f924a248458f42fb919a2344174c2e916250a2e583863305f50a1e27481910979097e584825f102a2c0a13ecb030df20f8212ccb0b020604dc453424f872224a45874249863e2c3211ac4711621089e0ff85ba844b2c143c88bad0f1905de36d878882eb2c1c37887af0f4503ee46b88d303e103ce72d833f1cb9002e11384d7044a05d411f8ce902ee0a1c13e800b046a09241278cc9196e332c63b825901e631e465c8c4b0ce503ce6288c6501e631dc65b80fb18b103ce6398c6118e2321c64d80f3195d09f613e8c81051603f464b4287851603f41438c9b1962002c66544d79a0e3442113cd251a46135c68982271a29135e11f8ce505560acc14bcd071a1d08fe14b84d7050632c411f82871939135e66382831956328c6628cb916a632da141c23f1932325c12c8241845631f211fc22b04fa320a115c28309ae136c11f824109aa08aa26dc22f189d135e24d8c5e89ab30740318c1e89a737640038dda899f38540028e1689972c3471182d91c490fd677083f51dc513267a183e71e890d8e1b18f6f0a963db21b1c3631625131e7c782191f210a267cb80091f310a1e13e8c870512126c1248c6284fb0a1c263822f04f9131e24d8c6084df2c347048e0704de0a8c588423184622c1a261cb05152e12ee3718788896f059c0f181dc893b2c0c0f3805505d9126e62c809b18b5126665b8cb9092b1b0c35e81fc83b32c1c37c880b064d075658181d501020762244cb13152e2a2a22dc5c50e4d1166377874288af211c458445592d6259458f44538a9629fc29e44419e4e1264794443f9e4e1224794443d91ee2c3a21bc787160910d629c8b12885f015c192442d96262b044d18a828857266c4ce81f088531c84580442780ba0c62212c6ad03f9108e262840d0891108623f848103f11066586831f16760c8a200c8b9118607f21ffc8f9161d051e48f814712290ff635d8b1e87f73c9c4fe8f2887df2c3c0fe8611059e23fa1f6ca3710ee288a1f3ca4116150f8e0ad832c87c31cfc58143df8902056c227406380c62c321eec6c50d8e2c7a1b6c6150d0d00e65818b0d06fa13a41b4831903aa0294014c08103f1009e5608ac516220bfc5834025807200945808b090fe219443eb4025807200a40128b0116121fc440a87dc804b00dc012802706da043a1b1cf6d1ede0d8c54d8b0e87af1fc43eb43d5927224cc0fe43d390ee26bc51143cd93fe280c58f43c986ba2a0a1dbc9a7134a07c21dac87711510c7618e8b0c876735046aa43b19582238c42c891f174224621d7c7df16110dd64808b0e829f10141ba414b829e052c34241df9606077c5ad82ec875b1b6436743ab8dea279a1d4cb1115820bac4f541bf9eae084c7ac4147828e06fa1d3cf271e52282450581fc8747095c08a439f8fe22c221cec1fd108e24021cdcb43021d0e661de8b7d07710e4e73f8e9486f33bb41088eee80773de41bc402986da00e401d8029004a07fc1c98b0916022c2c51f8b030fe20c0c586831d09f22894514887702be07c432a87d687270094014803b06da0df4581438b8f522c1a1c1c40b0a690df658684e906390dee46f88e70771085610a8f8286f308547c0436b86d62c3a1bbc6f505f10dd62a4853c86e327b4588433183420cc21b7cb010fe205f6580872102fa1c7a1b6c3f116190d7e566835e86d70e0c5b7838486d32c0c27482ec86cf1d343a88b1e86cb3c9c2418f2886c73db42a88f6e86c324d458f42159efa08547bf435f8df21e821aec8e506b905460a881fc828305040f8435d91c607c20efc1df16050d6e0a7817f03f909ce139833b90ba2c4219bc97712c60ef2199c71f16010cc60af81f0865f2ad455f8b1e865b11345b7844e865724745e18916837f06fc0fe43298fba2c22170c2e1161d0c9e5838ac30f410c96586832116e20c72190c32116190c5610a8570861b0fc4586409b813618d4583430396021fc4181430b8a6e2c4a184c84111510c1e4b1865b0d0d0276583863501390c0e58085cb147e1c7a180c44908a2021423f81f885ff2c0c0b884e504c90bf658085c90e9e1c9a17dcb07158a1e8217cc2090dae1b3a17bc17108d90bd65898a9915090bce10486d70d9d0bc642c891485df24745dc891a85db)) (q (ReplayFast.packedGroup 6 0x1fa43f046c987162ecc2ed46c58aa215242c346b793f227ec0fe440f83220f5c580440d881a103a35ac03d018a063c01a414f829e2c4a356c207040a07a2354c28504f11a9e12f82828d4305ac2d241b7883a106c0f441b5836a2d7c0db469d83c6079c0fc469b8a9214fa34bc65f09150f961f2896f161d0b7616e82df03d11a564cf89a103e11a0e4278b0a8d032c243f4858c8cff22e458546799e0e3c72338cf071e310ade77e8ed9056d19be7598ec48cdb3a2475146119d123a72303ce611ced181671b8e4a89a738dc72844cb89a6132a301cd931b5117c62fd8d7c89fb359c6be44cf9ace360a15ac5f11aa90a9668c8d32851f0a3c696427b9a3234b2137c26f09fa398a137c26f099e3932137c26f04f60a9415a8dfc84df09bc71c427b8c0209ec3038dc08c0317fc3028daa8bff17f43018d948bfb17ec3008d7e8bf717ec2ff8d688bf717c42fe8d568be30ab42fd8d42855b0a3c1568d2e847b080c00982bf04790a3e14d828f1a3517be1fc89828a031d640fd85008b07265c10486f50db61b3a10cc7f9043225ac5268aa915c113ee4c485f0899329b42f744c795b62ac21b1cadb1425098656d88c681470984051434589f60d121a1c583068508ae115861084a308ac6538251099232fa14dc22b0536131c65441bf837e0d8a306c1bf0c191826304860c8cd73c9479a46619e463cd2329cf251e65193e7918f328c9b3c0c789464b9e063c42324ced10575191e7558ec08c8b3aa476046439d563afa320cea91d7d18fe73f8e968c7b395c736463b9cb239ba31cc2b11c8509b66da826c8c6f36dc13646359b16367a316cd891b3d18966c58da08c4735746b9400b8016353a310c00b1a991846653829a845718441158c7e8c2331ec64a42899f0e0a22159cf8505110aae7c38f8a852f3e147c540c1818234da13bc0c11a69002e060800b1a7108fe13b8d1c8183184414b82b30556030411f8ce68c2309dc690460f84ee347a144cf89051108567bd821486c73dac1b1460d9ed20d8a2a7cf670a9d182e7b2854e837f3d040df46099e7e06fa26acf3d09a9126e79d84d487eb3ce424d42bb9dbe0aea15ccedd05710de676d837907ea3b9a1bcc3791de513f672484cf84de38d2158ce0505610abe70182ae855337fc15444cb9bf60a92137c2b50996133c6fc826f1c15133e2678e188997132c713426d9b9209b2148cdc705210a066e1828089a736fc13d42b58c0e0ad42698dbd09fa373a269c4d31bb9181e6d386059b22180e6bd86019aca17fe6a985fd9a7e17ee69582ad851e345a14dccbd04a10a3e26485fb055a0a6c66f8cbb051d17ee6838d0889933294263cc7b192108be607822e857b30341174289857a0a242638f9485130a247ce42bd857a13242638f9289930a247cd41bf837e3d542648f4a837f06fc7af44d589aa3d4c2648f4889ab06fc7ae449b89363d442648f46893706fc7ad42bb85760fd477542bb86f23bda15cc2b907ea3ba215cc3791de90ade15b83f51dc90ade1bc8ef085630ac415b826f1c250ade2678e208563132c71742af855e0ac41378e108563133c70f42af899638b2154c2a9055e09bc70742af899e3872154c4cb1c550a9615282a904de3832154c4cf1c350a962658e2884db09b415284fd1bad0a962698de485230aec14884fd1ba90a462698de285030ae414084fd1ba50a062698de084f70adc13d84fd1ba109ee2698dde84ef09dc15880c119c60aa213bcd071a19094612882af054a0a4467042519a0e342a117c281093608bc13d825104ee13521fcc3f91619115e3d68b0b0f621ecc3d781fd08aa115a186c87910fe0c341dc41538412065c0b581528a5b0f44296445996061d2c22c45f9841210240ac815288b72c043a7845a810f080c05d8099010d0eb610483ac87c712041f1436d8caa0db22fbcac116222b1456382f7160d09c61388b008beb097c40f42cb84120b2a29dcb050f222e7c3c7418b841e12040b381e302b6062a29bcb130a762dfc29b439b8736044a1bbc9ad06ed17ce3a08b028bdb1d1c58145e98a762c4a299c533162514f629e8b1288db11b458845e78f4e2c1a2f2c7a3160d17763c68b048bb71e9458345d98e862c0a2ebc745160517563938b0086ff0dfc58745d3800220f22e8c9e9162116fe4f88b108b7b27ac58845bb800a21ca2dcc9e7162116de4f78b108b1708642c545b58fb62c222d9c7d7161116c647f8b0e8b5f23ec5874279800209e22d6c8fd161d16ae0018606842308444c745a991622c2a2d3c8af16151696104815287030e045874387870e2c3a1c2c385161d168e1018086806b07fc01a41db83b62c0a237c46f162111de23b8b1088eb11d4588447388e62c42282c2130a09075e0eb8b0280f3000c03c41b5836a2c020ddc1bb160106f60de8b008b4308243674237846e2c1a119c233160d08e611c8b0686370c6c586459f8e462c022cec7251601166e4538b0a8b331c7c580459791522c2a2cac21915c1164e4568b0a86470c8c586431986322c322c8ca8b162500260048aea8b1f2a0c589458d8fba2c222c4c7891609161e5448b128a972a1458945358a6a2c4a245c2030c1d12163ef8b08852b1f6458442838faa2c22120c0090b250416242848b1639030614a80c1198203f465b8cb919861acc6518ca71926090463b822118f1) (q (ReplayFast.packedGroup 6 0x6ac3a481fc891f123c58e433b9b1a1f346c742a385460cea0a8c1790bb6054448c46e585d6206a0aec15d0dca2c0205dc0bb017a07a2416c48309422c440fc8a091059217e4038f0c90bb13a4132485b82de08d242acb1109ca11d2248c49113fa2c42429c6690cce07c2428c10b168e0432427cac51519212e5878387167e0e02422c3d7161120ce4198b08907f2034277483d80c20df241dcb110b7e2ec42de4825960620941b4cb0d16060164274831d008a0da241cc057073520de3f5861f0d0d1eee3dd800303f120d6588831d0642137c42e85b890671fa42d9483195322a32417cac3151920b600181fc905721642e94829952e2a32413c99f0d99076e58181db16720772412c06100711b3643a86cc9047296c43c87a8833b0674584481f84ae099240ec99310372b04546419d90161a020a0c10f009e042a07bc0f7033a050225fc1110736025c02b842083670f441a78720821316a408481b303f9080625f84d883f734ec69e81fb040207e2212c6ab0849206608e811f1639205658086e3147216621c1cb130a920e0a151c2a316191c9e581816703c6076a040cb1108da11dc04087268f8f0884242465d890a19723b5c96912ea2c7a394cb090cb61602135c651090908fe1358d2916062c0468a81eb047e34c46a242bd857a1daa324c2bd0e51145e3e38648856f145c3e382b687eb0af41fa43798f8e0de2307c26b0c1d132e39284ca85531c9415442af8e4a0aba31cc7250c7109de13582768be309ac11f40c184d60302117c26b045e17c22fec26b045e17f2137c22f04d61c941378e76851f08bc135828e8c0309ac11786008bff08bc13585ff1b510ad6135822f05690ab6135822f05590a6e135822f053503f6135822f01f917ee135822f0bf6360a311c00b0c45182615e8608837f0af40df460d857a183226ac2bd09a9126e15e849a8c9b145c326464b8a2e192a15cc7c705710aee3e38ed30575202628b8efe900f145c78046838caa19640f8456392ea1652149c68305262c3a270c56309c20fcc12d857d0481200632a865904751fbe3f587ee89d713ac58447fb89ee35846b547cd8fa21f340fe47f9960a1ec411247ef90221f822d7c5af176a16b23f3c8d911b607c23efcb010baa2eac21447dd94b62c423edcb13158a163a3eccb0f07a20daa359ccb90d6632da3ebc7f70b311f56117826b055a0ecc15a85691a511f4e72787cf9c6238ea3e5c5170f8e3c147238e3d1c9e39ac73e8e911d4a3aec76682b91e023c343e28f091dfe0de47648eb71d423a3473d87c99cce38c430247c5857a3c843c8866b0c1a126c3e1c2150c1600ec3e2449393fa124c58846218fd22c12005c26b0c421f2469387690f86002a3e4c27700151da60f58d128a2f3be420f8efa84d7336c66e851704d62c1228bc15d16010af628b8b0c845f2c2c11785cf05791c963928769161d1f1e76b8ed50f3d1f167c682888f8708fc06047098e122c3a3dfc4e309791ef62b48d148f77283c50681fc89eb13d42728a24834f069c2db47418e822c0a3dcc1f1076e1bdc17947118e222c1a3dbc05d007b00f401a471596262b142c346b197361a22313cb070c4e1c52357c6af0d622c7a3d6cb0f0d06187c1ff47ab8452187c1b54053804a014c01a47a9947e28b2199cb0114961b8c19947a7961629042a1475b850a1e8a0d5c5430356165a373c1f10dce1d6a3d2c58902fe17723d1c29f04f11e860d981a512311e7e4bb8b0a8f3b02cc1cb81f8834f069c2dc479b866a07e229fc55d0a7d1e5e580874b0dba09c45cb85d48f271d2c0fe47919e5e3cc41b28f151e351e3e41f85d28f1b3c6c795454d9a7607d469e43158ad234a413d42518a9a0c52115c3e303f103f611580fd04a11e2e71d8e4e8ecf34ec3b38d3c83d734ec0f58d3c8eb708ec3ad4235962208d45b884748f132c0436e87670b391e1e7848f1a8ec71d8c58147838e86167a3b0cb0304fa1be43b047819a761d7c69e477f9ac635aa3bac9af0ee905e62ed817909dd1df651f8a228eeb21042e9477185ae0b440f4476f9d0a3a323b6cd3b0eb234f23b5cb111e2e0d943278f1f1e5e1ca23b4cdf5052637da3b2cac10aca2c42392cdf50d0637da23ec47d0e491b4636885a085172b14319828b02f2176a3b1c6f914b609f43b0c0ff0bad1d5e3d687568de32c1c3d786f08ebb16840f8475b83e21b4c2d047578f662c7a3aacea51d751d2609e81010bd91d1e75d8ecc8e8b017c35a42a1854209e21ddc3d107751d0e5d484288e83296c13e473f9e1a1cde78f8f2e8e5b0fc4276424f849e07e2394c60909360854305829700760aca393c10503f11c9623d8b1c8e471ec40fe4721877e2ddc1dd471f9ad6360238ecb0b0b921c6e51f87198a862ed42c947178c2e122a38ac7b10bb51c4e2e181f08e231ec431585da8e1f184c245470d8b92150c09e84288e172c1c37687af0bcd05ee0c1817b0bcd04262cb81090b510e7658782e1059e18741ce4709859e07f442385b08e0f13141434705961e213455583fe89b3136425e470392da172c30f87f70d0d15465568551161d1c065878aab0a8d03163f483ae8187030c06281e8844f089c0f846f18de2179a37fca3114551bf62e082268df7064c0f444098812101c0f4441f93662c4c20f89a916211b3e4ca899703e11b3642185d28d97) (ReplayFast.packedGroup 6 0x391c13747c392ce18343e149759b32358c27e497396262a5c2a54971946e266451140af80de0104057496792ce2c447ba8acf1eed259e7ba85651eed234673889671ce223447394967961e0d3c73944f79b0e13da4aec61912ba1a3a41ec83d1619258658989a30b211a3e3458b950d1d257e11083f1073115b63da8247160d04de5858259026e2eec2d3435b8ef215b4343810306b525762c4835b0bb91a860ac86a092b32c3c423843c8ff72c1c6bc8d850ff5255e5898549069614d21c1cb130afe0d2c1c1467f9cb619fc72e4953807e07e239fcebb0e7d254642f8f1e929b28fc51346fb832a1bea4a5c603099525164968569160207ec437887e928736341218d8e927b091c6b08d8f1ad621a249dc3c116f60efa49ac3f1017e0ef2499c3f1017e0f02498c35907710f0e4b1879f07850a6e14d892d98ee088463c49299ada3604249492389f2394a21ecb0f12da187c21e491d88aa16a248dc54908160e0c5b2853c8e7f0ae439f48f587a202fc1df46b390ee21f40f8429b853603f43598ca291df0dc45dc85b6915f065c0cc82e287d30fa41e583bc832706540c982e2860307e414683008f1f2c243f585808e4b0a046cb8dac89b31e3c0fe43878a721362148c159089101ae1bf806b070d05be0b785f885031c94140426d8e4a18946c3826d1b3618e46d8863d05220e4c27c86411ca6145c734864f1cfa22bc32444cb8e4a132a46bc725052118de392863691631c94136426f8e4a09ba3e6cb050c3e22c202dc0cb00b600d223cc17108f11dfe32887eb0fc119c64ce86da829b366c27b850b0efd04260a688f511de04222f6c7cd1609124e6cc8d6109f91246249849087f73cac79683fb1e0a19c22ebcf271e52282c46b40f39cb63974079879a89bf17b42eb806309be0c6248bc5d512272e5c2ce4911889205760ae8b04921b039c07687088f771f943f98b1e892312443dd490b89c611e2042c08508a108de03682369203005c00882e291ff025c43d48fd961a0c8c59d824891f71f8c402858c91f328c452a8a2c91ef396c2008e5c91e32c342788061063123b637b85a085ef2c4427882f691d72c4c473858e91c315442a4859091bb1b042e386848d731ae435f83a691b72c1c55c87ff8f661792392cdbb0ffe36e2060c7250182236469840c18182352246ccd3b1a7a34a45b18d2691af3c9c4168f2889e713cc58646fd8cb21bf246ac6950eb9234e5828a990c3e05743f5858887770d2c1dd481596021fa440a42f79622157417b48c7832a1eda05dc0bb0479230e581819104c922e632f866303e11856586806107e20c62245c615091522ce48a8bbd122d22c65828a990fee228a017c02f007e075a457ce911e5e3a9478f8ebb0572217a456cd15054a2c046a28d4703d6349c13d474b87e21dc41cc44d98f4a07f207dc84101f6174a260c4c109b10bc647182f086c324b41b046df96021d2c36f859c91372c4437c8a5b0b711a2612282648c6b0b3c0fe8857123d05260a4889a8c4b18d43128d8d1b1e36146bc8b671aed052634481490d0d201e32f86630475193611085b28c97396c72e88c116150aee15d864c85530aec325428185020aa213bc2771a911c960608d4a8c9b201c32642b1900e3c3a157c2af0e4a0ac47224835855e390227cc2af1c7d13ce2798b1114b613e4581456595a2159458344f389e62c323ffcb050ffd0da6192883480730da401c489f8856227a16cc0d305b11fbe52d89a30f511d6e32887ee86930b441a4875a914b25b4452484f919a213a135cb09102209aa3dbc0bd0f6d0a2e1458b06910f101c3ad477590ee1dd2062c0c516111a5e30b869689bb2c442ae84dc847b003411e48838aa22aba20bc2d3082d209e06b8886807b016c01e448f91d2209a21fcf271e5210fc247482d894620b22d7c5af161d1c6638c8b0a854b183c1524111812e0442440c883110207c20d5ca3f035522ae4268a370b2d22a654c8586914f2b142c348a58c3e2134555890291471b5c2c44417882e1e8a15ccecd05710bd658989b105e9228602f8034913f07c437986da88f7133423d84508e2b1c54589489d961628fc2e585968e2b233454c8714911f2334447489b835607f2448c8cd16251b6e36d85a08b2b2aa42ca476390ae1d8c0fe488f8476213e54c884e911b221c0f848898822104c0f443c587e20f12443c0d3019e1ee2442c1111672044a28bc5170c9500f605e818f00790cf61fd8b1086730ce419e8b1c90ff0ab415a83b303d6349a438c8710a062c3a43dc11116760452404ceb706f32024764837883ef34ec0fb8d3c8f271d3c3c94873901a1f82438cead072e3aba437ccb9024e32da3a3cea50e8e0ae2337c365074e2c4219ece5b067a397219cce5d1cb60ce4586433d867a2c3215bc66f056d21b6584880b0b19206e5848283174a163238bc5db175e17922a8c551160905a6588848102d208d232bc6310e1d184e32b861310350b66161871682770b64586413588fa04d409d8420815f02bc0fc486b960e35dc28588699b02365a3ebcb010b961f5a39fc49b100e1cfa433cf2f093512de25b8b0290cb050434e4863847622042e940a788da029c23a4509960a1fdc284486194aa297c18f435f86be2c1a40dc8e10c62122a26bc47109ad041608e811f020a0b1a27bcd9d09ee35dc6c047498a86)))) (q (q (ReplayFast.packedGroup 6 0x27666a2831693af28945e28a2093ab10ac51449cb991a345458083b30e221db424c49c98a0234f24e3ce650981271613d83b2937f3a3475049bd946e264451349bb92363ca24dbc3b31ad926d61d984fc8c97396c72e864b117a2c7a4d9c54f007526ae75089a99cca130474647c98f9213023afca950ebd268669d8d3d03f6082c3ac49679ada259a4c6cb09130f202c40d4975800a12624a2c85f1ec625124b3cd7710d636044ba42819b5a0a024a2cf1f1e5e126c3e145ff8bfe132a39bc64f10be1cdc311491b8942128c0fc47e78b8e150a3e6c6f70db512c64268a3709611b4e36986eb0b411a8610286a08f7318a417746e18fd22c1234bc95b10f22552317c2e3077110de21b82e2821328dc55587010a5a185c35981088b9b07c42e2c62f0d2d15ce1378e3089b31c245cf839c8977268c56088308967056c16344b18dc2274a256c6050c0d1296420882a88b7249c2d7443780ba0e6c06e8034873f2c4c54c854a83070b1c1cd40eb8d6628b2063c0c709c62c32063c4af128a15cc5898b090caa1964582861f018e2c041cf84ad162203ac1ac88cb05861ee436b8b0703061622075c945018e2c045828b090caa196407585c5160613a458640eb8ae62c4c21b8b07040a03ac58641838aa226b20b1cb130696246a075c0c71602251411084af096615cc589839f160a187c21b84bb094a12b40b18b090caa196458883b70962196c27984e912221f341f88b030a220b8c1de81830892017401a815d0b9a03ac22d85991356052c50c885909b112ee5828aab097510de21b8b0309d22c322b6cd8d0ada363a21bc9451612195432c8b11076e2c140638b01086e0b0c3dbc6f505e5171658883b7159a1eda21bc0c716022c2425784ad094a15cc1cf87e712ae2c1430f84370f9a259c2e28a3f1615259e30f82e10f8a05741818b0a8f6f1edc3dc47e796022c1430f89668f9b25b45854573928a08840638b01095a129425884af160a1f3430f87f71612200432c84c30fce15cc4888b0c8ae72c1454c87f70a9615cc2898448850f2c4456182868ddf05742ce46dd9602172c51f817c84a71144226855104a510de58284ad094a13cc1388437142e15443778450886f2c0458282710dba285c0c184368ddf2c443778a0b11dd259e5828aab0dc616224a2c94516111716580874f0b8a10a24a2c0c716021fc42c047d59a4e1f54581468b82061a2a0bbc61f155605da496c6f30ce1122e318848a8fab0a3c3ea49118cb62682468c4d50f850b0630f82c0913725b4426859690ff15b40fc47d587661ef438847c99c8e38f472787c880132604004475f909a0ffa3acc7590ebe07f23bacd8d1b2d014646688590ee900960128050850f2c4414381f08c17244458840c7818e2c221fdcb111e2a3c6c1fd45e98c1600ea2aacb130a8215542f447cb8a82151458e47c58aa22aac22447b790b2226a063c4a5095a031c46987c50f6e233432a86590dca2c442718b0c8f8b154454a84488f6f2c143f585b28ec735444a247119aa224b443f426d91a2259c136470592ce1f12324c96711a21f2a31fcd51125a1f5215ec9670579188e4b386488c0f2344303460191a218fa1c9c8d1072508be4968d51045d17f64968d510bf90a3e496828e8bff24b46a886008bf724b46a885fe856b24b46a882b4855b24b415640fd925a03f21d9cd51076514f66a8892d0bf514ee6a88622801735440058d5d1ae908564b382148077259c01d44c191a239ea1adcd511ab50c5e6a88d5883ff234473e40c783fe031a183c96d0b9e1a1a160c96d0e0907fe25684b1096612bc2608b0c818f031c46581ff0e222c32143c3b70dee16e20ffcb0d162612bc25680c706b226b4582861f0fd6154448d88c9177a129425881630b122c2c4b6895903fe0d6c11083f1126107fe1f884ec82c7089429d40c7930e058c5868b0b130e2c4c25884b3160a1fac06381ff0f6e0b8c10486830b6507fe25284ad160a187c3f5896d06961c1429d8355096212bc1438b0309661efc588875b058215443bd844902b20b8c2b781ff00ba00d42e789aa85830d2c582861f0fd625b43d2858905820d6c32c8655076e2632063cb0b12da12c425684a5095e0a1c5818b050c3e139c58984b312361c140638307160a1fac5898b65040a081c29e826b0aa215144cf83f10b8e26a43db80bf103207a41cd831704f10c1e2578b1312362c1430f87eb095a12c44b685350aa2267c2e3830707e213b432d8580860f187c3f5896d0d0e0c1c11089a082c72c1430f816316191c46582861f02c72c1c58287eb095a129425884b3095e0a1c3df8b031622202c56681630e221d8c44d89a70d061f82028c051006926b6589853d16ca14d24d5c68706da1a0c1db86f50b4126a6343830704420ee2212c651084a1a424d0c3f10771048609083f1017e0e6a4cfc7a505c1264e2f083e0931f0b041ad418396221bbc0c188ee931b0fc41a587eb04421a0c10486f505c616843db805d0ef600d41cd839d0b9e1b0c3424987894a12b425984af09622c343df8b11130e2694415884116151c8e3d787229317025c086498982b216924c3c0d501ae1acc5854911959a226a29dc5dd0a761544488425382ba1622091c253024604420b0c1610b49260e2b783b892ef196c3f040c79626150429e80c708a109be6a888d1125a) (q (ReplayFast.packedGroup 6 0x21604284488b4b2adc41e427185d623b206ec2710f120bb205ec40b0afe1c1c5858aa109d2102c2bf8ab3097a0f9c3838abd00c21cb449a83f1017e0d5c1aa8b050fd227d408c80dd017a07a42c685a50b1a21b412f80388b4b2c1c2ad816b040a1cc437785a495431fc42e5896d0dba2a843f886510b652a861f88aa106b20d2c58287030c3e088424a89f580c227d40874abd960a1fa453b4ab9863a2ade0528318956715fc5594a8984be2a22236c51d08d902f605e8034956722bc488840e956320343f0425d87261902120c25d04812abe0c88aad8d3a0782386c8c703d1106615184188ad71c34585455b84ae15aa1fbc55b07ee09022cfc74f0b3d29e654c839c8bab1eec2ea4a6d85461852526cb13153229e235cc6b914d905f6585817d14992a9e3f88a9a954324442d94a9d8ade0502013cac5004e095c58348a7914e2c4a54dc6830b652a560f781f8915322a458949ab86f226ac75b4a9193ea042a545c3651e5529fe3e184d50f1b2c4478b83650f19153e1ce82cf0a9d10ce21984768b9b0b0c2e64199833229fa544c1730e6a0992543c7e90b190c5618a876913b12a16401858c9183230458f46cd8cd2199c366472d85aa1cb2458c8b10c0d2a0e6b5886905010c5615289d9062a0c5a540c2eb1055281e0ea8a0691ff046447f44819622059c24082348da31bac368498387e2260a53fc19703d129f658585cb147e1acc2cb4a7b8fd229da159cd611ad60acc5824a798b0e2f2c2a54a778b662e9c2c64a758fd6196c2d94a739b2e235a538c18b03f116fe07e8ca30b690dc62df8bb306e120fe5838acd107d20de32c883694db04b40fc4a6b8ca22432364c6c9160d29a65898ac312c110f65de843c94c739a40ff47619296142c582422f960a08bc285894a82f72c0c5838b110df21d840a2c4ef0bce05140bd438792b20e1a530c683121929761e583eb077d26a6079820b11ed21ae6b5886a8ee70b443b941a78d061e3a0bdc5b7034e05ec0fe42899c9e26a210ac2150511295e43c8a24862719941894a4194822c223d2c7a5160929462a88a9913591bb6583880b0dd91876555845b8c3a116a1e2c0bf0789291e41a8e5293cf279c47b4087840e021a3d2c61f0fd61e92376cb070dda1ebc523438b97460e2a366c6cf0d9a07c2527ccb907ba32da526c4010b350ace267887e852f0a5c1594a4996121fac39447759612202c242449389261dd2523c38b17461c2a521c86b050120de4b685c1106d14d65c3853482ef2c143f58176948303f4651826b8fd609aa51ec0fd04f5280e734835a93e33a6430846e985c60ba236ac99d0daa1ba42d049eb9c62263a4f0c09b047127267538eba931f134c26088b19c8e181201dcf2b007521d6400878e859b081c1664863824611f22a7cb9f0b610b3658382570599124e6bc8b0713c2153c249448b8caa122a3d1c9c91a75124679384911e511dce1aa87a28da72c3c3b9898e8177004c00a80ba81f721d406b80fa8c73034406a88628c6f269c36942af91620aba300c6370c710aae4588638842b08541554297842a0a5a0ffc1ff0c01265e0ff8e9286b707fc748427784ee0d6a060c0c106b5235e6d988d6862f351c18b4911844224424afc9f116111d7e3af8b0e921b27ac58448ef8cb6257a3e6c0ef12190b6606682d88b6b16d458446a188261a82126c5750499101e4cb87cc85830b04587413791de2c42081c103026d0d2620383488bc7265c37b83ac84eb018c57e85e280f3018c13a40438086046c0f3805500f1132e50184ca8e7f3a9439f470187a21c02507c3b7141d28e6405874092ff22244bf48f5869623d251ac6b314490d7e583863110160d7a41cc11b107128ce04c81e8907f1bdc41f4a2f80ba0b8a515c34b07a21c8224ac685121a125250cc057025a043a41fcb070c6620fa14cc29904f1281e163810e9403262c79749fd831e06340f445fb8bf6132a4ddcb7f1269262e4dd8f268d73049c4c543fd9b460a0211ccb07159a202c4fe423186ae0ff2032c23100ca08e21fec2e311121a821d3cf271e52281c79483a70d7228041fe487f90fe24a2509ce991d4125fe2a482bf135920862d38bbb0b351a5e58386f70bc913262648820862725fc34b431186220c4c0854a0f8d6612940f847fd92da28ec3fe4a0d911226b2452c2cf114928161d984ce940735842fd47fd8ffa16524ffc49b007527f637c84ee93f306f459881ba847f08fc18b48ad915a0c5a4fbc58d174e16ca260ce67098116d6328880d0b6927d612f858c93e3194427549ef9016206a15ec85f0579162e23e858a927b199c440487f90fe365a3e5cb031a5207ac137456394761ff42b1458b8f9611422a7c3b3000a24f40fd44d1997204b465b403b837e0fd410a854f055600ec144445188a22d54225424d89a215141ec824d0b151ad620988890ee21ad24f6c7eb0d0616ca4f5c7eb090927a61db855e93cf083c07946af8d5e1a3a43fc50b1af1090e6c68d8f048621fa350c18d0d41279612b810a93c335e46cb849313c20cea4f1c4a108a1180e2658603048f36346c7833b048e090c27f49cb85623c7a226c44d170a111a3b1cc8d1a2a272c1d980050ec527863c083b28d171a2c34349df941620b24e2cd1516022c0c69481eb138904e609c813493bb08ec2af49db9b62235a2dac7eb0b69) (ReplayFast.packedGroup 6 0x1fec4ed84f9001618943008e471ca618ec1c98d79160e04345824287825207e2114cb110dea25bc4e085b683bb048c58e410d9612206c4088ca31026201412f8f61191a0a6c3078d31149a368c47188e51c622c2c46f8ec3119a3a145878bc311ce21d40d3878f145a1ea447c8591019e28dc51d8d15151e0e443738f0504f6192c3b18e6912520d6c1408e3b1c9e271c7468ea70c8e145c086890f120a0eac74c8eaf06ca3a8475d8eb705720de442f8f090ca63c843c888d10f1a1bd44f9828712dd04362a88b0b147628dc06787eb03ba18641b086bb021a1a120eec36916162c3c1f18229161622d449582110cea1b1c2d384bf03b908a60fe80030b8e237436088bb0602169c114821105260e5c1c0436996220eac4b788570f0a23740fe428789060a1a0eec29308a1043644c8210809b0fc40264095962211dc5ae847281230244110878f16090246584881b00722c2c0d28b071786097c408873b04160d7479b8b0d0dfa0b5427483f100c2182c15185a5155e05c41d5406985aa2a7201ccb0b034a2c1c4728f3716062c242fa81910d4e3cdc58185f503222c3427482d5034a2c1c4668bc311ce00e45828ad28073095c030855b07e20774461817306d21bf401c860b012e15bc0868091012a01a40578385074a1c1a353c9a3162208ec79b880104161a9c50a4ad98afe2b56205870686df2c0451f85cb06dd17d65808b090fe206945838b0304ae3cdc58682d50bea12e453b864d0c1601841f880388beb2c0458487f11e6e2c3416a88e7122216ca264c5f5099201e2244cb01147e122250ac06305fd28261e783c708f91f5e1468450849f3abc438824e87570eac58847658c9e3a843038eb70c220de415b876487870f0c58241a59e6e06941518b0913de2c0c37ecb0d05aa1bf209cc05905d904d658489871036097c24e4133826a04e409984208dfb13a430a453d9602122636b87d6834b238c58481a516022a9c58583030dae2c120d2cb091036122458181a51e6e064429e460b87e201840a0453d961a0b5429e8b0c8a73100c23e832c89132c244f7408d961e0f44046837e881f2e542c943c38c3214e2143c15d065907d60f381f4841721f437e41cd8b2212242a88300834b2c2c0d28b090cb216cc3f58b04834b2c444d18bc306ba1bdc2de8f3711c6239414385a10302057452c8a53142a2b5430588cd161e239c0d2857f096a129c25c89610aa227040e6844f14122c2458682d51606206c12f880300c20fc43b5820a834b2c2458682d51606206c3ef825f081e01841f883c3034a082a56bc285089506960d281b10b51082e581837d0072082c3f3c1fd08021f9a56acf3710fa2874143431391920c4a535ca6b16112b4e58487eb14ed2ace5598b10837306e45124a8995122b465af81d69597088432d83c0953b0f44499453d9606097c40684d707e2018401c853d15392b1e0b98264862b0c544564ac39626237c4538bc70fb5021e0468086898708a42614abd85460c6255bcb11036e2ace14e82f68d932c1c3ab86c895433a9c32385170c9e182410a85e909362a567978f1f10be0ae45098ebc9517097c40d4a7f961219443c74a4d93b215a445643ab934e296c1d5441988322462507c92f126e2c7a42dcb110aba216a3b2cf1705623c7c3b24679908620aa06ec2c7020a037229ecb0d09c60a7c18c43a396220e8c0fc43fb8a7a0a021a1c9b307f619e454583f4854f0d041a182a68e1b095c47f4045850a1122014c0450051078e2b8870c83bb078c0b281dc93f31314148481d952e237c40e49e589e6138c27485b90dea2c0a4b7c6f50eb90fee78a8f0b1e360fec79889fe817b02f458946b9960613a4030855a83732f2451141a5834a06e42de42698d7222d413443158c1e2c0c6948d310629244e6b587fb1b0e05323a9c75303de2c0a460c13b10f20e621dcc221077122f64b78b0a809b07a42b7805d02810126024804d077121fe09d8971161514f614d860f1a6227646b6853d10fe2c1245bcf2f0f87126c3e143c587a20f12145cb07101a0a2a212c0e70b8e10922fdcd790bf521b604c89e48bab27e4580454d851a1a72190cb0d06362de4190436796020d9c2a687bb1225153658083670ba907ee69d8d3d03f62c042b48b030a9a2a52351c09b0d46042a42acb1311be10b20fac1f5085120f61a588ea80ab108423e805504aa04a408747df85aa23ba3b2cf171e163c6c7988a7e8e6317243ef40a785aa029a35cc757116e09a22fbc33f053a0c6a05ec55d0615029e05e8b13160a029c20f88cd073d029e05e8b13160a029c4668a4c814f2c143f480a70b650e8e21080dd853a11da053cb050fd2037430f83a30ca20fc411080bd160a13a405343a396160cae4b685cb0d09029e0308b1116262a6446688a711522c1c2b2817104ae0e6c24080a70d710376585822116222c143f480bd162613a43988b0702e2233445487650bee1204053885505460a7c06e80bd16262c144668807073d03760308257058e23fc1cd83a308422abc1fc809b0132000c1958199059e28fc06e4731817a2c4c5828a990e62229a3cdc8bd11811e262e58428833f2c2c4b685cb0f1221040cf47898fe21a0c0af8598833f067c2cb4731817a233458946ef8afe1cb219fc33f0f3511361618a0e817b02f43f8865b0b6501fe041807f0899))) (q (ReplayFast.packedGroup 6 0x1841f88850886310c421c85d4920b290445648958696053a03ec905001a01f45808895160608fc15989c50536323401e87711619207e5818171103d225644a840516212256482852b0a4201f4205841f123e2252494cd791ac2368c541449389260a0248fc0110ade0c34585490588220ff458288ad148208fa432c78f16090ff648283fc8393072443249058d5a1c8a47ecd3113b121a66d189da841b088c1068d791b1a21a2159c2b31b460a023abc80f0ead23ee3b88a9c91d30084011801d0a921d1246ac2d5161623464d1856091972b044668a8c8f73152458989a30fa1174658885bd179217420d5cb0b0b9606aa3c4cb09101a12120a4cb0b10f22c045858a3f029115ae6c28d9a890f28fc3c441499616258c2e586dd0ad605220f3c2d5090d078616787b903f9016602c81e703c11ea63d48b128d1f1fac34748c7961a0a7c478489b91362c0a424c849081d1f5e3f587d691572c0c03088a3960605b444dc4f104c91ba63748b128b83170444d8b0a902f1acc51144878276121a004cac9102e296400445838db6160c563409381262c4a344c4f30d11225e5078eae8677250c27f833a8b0f2a3c55a8586912b296c510430992da0c22347c6190d1d21d651f88748b33225c44a85988ecf21bc3b3897503f51f462a885490ab504e658181e702710a6617587a884ff09fc14c47b7934e1eda246c8a3160905862e088aa82af055c0b04487937a2c2a199cb010fd20cca082c105090e123440c45019a7a34ec6c68d8f0ada1f44280415b8a92246c463832d02b607e2463c28d13c5230e16a857f07e2239c1dc878f16090f5e1eb8b088337075c0cd8264916f1b8c2cc43479e3e194c45b40a381460d1a45ac80b0505229678a846b1e2d2266202847d089d177e58185df0e9e0b220d9c8cd03662c3a412c825161921fe4d284a490eb21e40dc40898112254a370cb090dc2120a027c04f046701b4119486b9346296c514437186e22c42391cb051ac221aa379cb070de6202c391838a81272664049478396021e4c3c145858b0a000c12747f995362c223f3c16703f11f7614881e88b470b0c45242df85be0092049ca970ab5022e04580930b450f8e1f1872a8d8b159436246958cb2195434a43eb87d60f1c49d47d7960a18643fc440d83d210344c445e7960e1bdc476877b0bcd108e14284228b23154428785908fab2c4c2a484050179191e588855d080a05a2311cea70c8e145c3278a950c451ea6560858e8eff12bc2f2477386f227c475c47658afe14d616a80b2886b2c4c29a84348e8b1014395c1f908421f5a223c23b0ef90f160538b0081670d2c1e240ab815602cc223471784ae01840f046ff898a0f8a207cb0b081e16a2373c05303d11aae589835d085918fe31f8711160115962b28acf1621186e328861b12da1aac348c5cb0fe21a42113c1f10bc2089a114c0cf045109de13b8d3b018217c468a8d1316c234f2084c109161d1b4e3bd86d28d8f1f9c585454f819e25ba1fdc54f161d09c60678270856b0ad41fd46c193de2c22212c0e1084915ae2b58b00833f067c58046bb954e2c22013c02716051a9e5308b088d47035454041a7834e2c22258caab09611886205841f080a1f744a644c38c42130a33cc2d510fd18e64ca86788c3b29ec58445f594ea2c22135c26b1611116e22d8b0e8b8b187458745b790ea2c222d3c80d0efd16764c38b08894b232c25244bb919a12ea2b1c4f314c9156e58985911786152a1a9c717160d021e1a98086896b04ec55e438b960e0e2c2f344af84be1a8a245c2d70e89120e53b8b0885b70b6c46344539526158a1e4c41b0ee50e96467848a81f7233c2e240d181a203ea1cbc8e90c71093e1278eac870b034406b8b1315820f221b4c01d003207ea00fc023003e07ea1b0cb090fd629da172ca530dfd0af678282bc850f0e442c3422b91f62c22107c561162107764cc8972836b06d458041a585ca114a086c20f0b0902e654f8aa5163d0246560891e80732c140488b010d02024401c8b0b11c602e45808a3f13621b5c17c872b0b3a1fa45844091812208843c78b048173069c58440919e6e239c46f8b0d1612233458782d507e200e458581a5160e23945e188e312760dec1e783c70afa15fc25a84a70122286c52d8b111036164412f873310221ce405c8b0b1612238c472881b0e661ce410589cf11a902e610583e30eba0574196853908fe12fc091828681233cdc46f8b0d07e20b541bd857f1ec212bc25384b50afa233458788e712760f1c1e78e851c62368c0d28a9d191a0a6c30780c1007202446938d31149a35c43fd89db09f2002c31286011c8e394c31d83931612238c4728b0b1af22c1c7618bc3021a287c2c8881b04be2044402881301722a5c58240b98aa21acc43e8f37143e2c341f882d51c8e2c146b08a93151e192c734835b0456015c05c8f0519460a6c693860f1a6229341f18365060221c443781230222190c3ea8e990a7201b428b892909fa3a940ae8d8d0502252c75d82cb1c76263c30282b91e2e3a343b240b996220eac37a896f054616dc0ae88fd065a02e448d849f03b908ae55e831d06320e6c0a083ab014a0104115410d9e6e237c58683f105aa0dec25384b50afe239c49d879f119a3a147188da3034a2c3c54e8c8d0536183c06080390122349c6988a4d1ae2) (q (ReplayFast.packedGroup 6 0xf4458784bb1609001e511823d000e214c0008859072e018458083e7047a0a4c24586b50fb9001e003806b040600341f38221038a2c3c25d8b04847b268c04441c580c22c0435a8789145606340ac82910a5226242ea81c50c15080e4d1820302761df458542038442080c43a8b0a84070fc400483d1161e12ec58240bb8d661df2044c55111c2232c58740458efa2c2a01ec06b00c2268c00680cf01a6082404484f314b602ec51183e7007a12ec582403d961e1e242a48b05103a00f41048770807b080c104803d0089080e5808447161501160f48889008a066e0ae88ed0b422c1c0b98257033507663b085fa817708240068b0b10f21e2458784bb1609022606980cf13d22c2a035c9a3160615845854007800e2c2a004c3c10a4e0ef2003c6630cbe02240f883b100020d743328009134600345608221089a1acc2b085b1161e111c17286a316060d2c1e88b0105261524425806b071a24bc1ca8b05151a0e440038b0d1456122c291892b03d2133414840898cca268c0068ac104122c2c2af856109e62c0c586869f0d321e243b88b0f14da22ca006c00d161e12ec582401380c221b2006cb05001a08f41dd83f911ea021c5838b0b1346237c4178a93151e210c17387e310061632006c087160e0034009823d0c220eec27f89a3057e080c560822103b2026c05d852f0a2a2c1425d84310cd2237c4178897161a022442986a305260232218c23d044228ac58641d9847a0884218808703b22c0c56083bb09fe237c48a82a30df910c65158b0c81132c1c4d18271104e179c0ae8b0104be202c262887b16061124227811903220a340448430877708f4110813b077621e458544ff89fe12ec58244ff810e2c1c4d182031582088427f866911be20bc335800d00260afc2a48293011919ae35181f1144209c45868245160a0fc43034611844219945158b0c8c0f2c1c37b85e70ef61dfa27fc23d044228ac586423d84062b04110857f0a52149c287865b0cb219ec33e84ff161e023411e80870526026c5838b051616114c2a686050d4607c44f4869714b209a2302c13b153a2c322a6c821161513fe25d8b04879f200c3644291960205640c682910a9a17521dfc575079e0efa1fac86f09a213fc24c434385ae1dc44448290856f3c147848f210f2219ac24d81bf042a26cc1fa8343056e18443038605045e13444c581f91e5622a478d43439e0a3c243c8849b037e0d0c10a48a99e2a10141ef489b8f3e251c1df4897903a2c12206c6fb081908a606b82291519129609d85711616082425281f0903f2c0c2788171103e095c0308ad08d47035c1ae86a288672c043c987e90f2e07f42e482fd085205741f3844884f310cc13c41039616171c0818684806700cc020839a90bb239c58944c18982391c302481f96060184278881e8f832c1c47b864b0c561f042f2479d961223bc3f585b28d632c242948531027624442d987eb16090bde588829f05ed1aa625d86a9161d000e1ea80030f391a36358868c9087294c5188a2c8f8b04ec4a783c08bdb03bc2f642338222025c119478196262334454476395a209923a0c27b1c6213e21a3c85f068d1c8e58780c705260ffa052c615014a0c72388cb0d07e2231a32ecb031a4e15a447e463b9226276a1daca3710860ed231cc5650a36163a2d8c8770c7112a63cf872088f3064442e42e98d5a0ba2238c13b07ce12a451143c382e611c41f0410d821a093a1d9c8971d590ace588829d08fe025213dc63b1c8e394a111c771016501f6584807d0cb61e3c58241459ac2244a03ec3c3194603f445682b3138a01f468a814504462c320a2cd2708f209ec1d987630f022c1405f8b0910162c443a08063161a0fc410e814486770e942264223960a0f0c65180fd115a2c2415989c500c20fc468a8b0100fa1fac11183f1123e02fc24583fd05c60b441e080e513e9088e6468711197232dc43784d10d860cec40587c7043a05165848b110df2202c3f58a5b0eea196432a83b7159a051210ec21d0446042a19dcb07067624a218cc06109d20c621e1c3c3160911e65828d15160222b413d89290a020eca1e1cb090fd6120a03ec07d1619083614d827a822f1f142d8407d960a01f44568a41047d01f66d1828107862c04391889b0cba2c142fa80bf160a0f0c5208da305021c8c6b08d6b041a0acc32e807d1a2a2c0449d83f1040e157403d818f00c213c412b862f0d5a045c2ba857b053e041423c493b9a4e09ec1d985011252263244dcb0300c213c40b8825715a11e261a588fa8cbb35845828da305022c2468a8b01191a1fac14d88ad05661c8c6b589c5041a09ac65187110ec632e465b886f09a209ec361833b1a4e24a40308257101619741f8810a87872c141e180fd19461e245838b090ca21fac586848504be2044581806102e2226a3c4c3c301fa328c49d8b090ca21e2249dc7eb16110f0e45682b3138a34541e18d2704f60ecc5828b010a021b0449447c585261f12495c5750af62c7248fc00f002e0ff21e1c8ad123e368c3918280834b06941e1462f8ee2122c317491f915a0acc4e28b091a2a2c146b08da31ad60a0410687eb04d6328c48f88ad0566271412b8da3050235846b5820d160a09ac21c8b0c923f323431f8cb9196e21bc26886c3067624a440587c7123e0fc4586491f84ae042c0308b0c8873) (ReplayFast.packedGroup 6 0x2e945608221007a055401e857f0cb615d42bd850f0a46149c32883f10caa19641758ba51582088402881f10b1a097c58284bb161e2c2c2b0855f08a62c0c2798a59048a27d4548860b033612bc0238b030db6160c0b98ad0808f03440a8815b05d616842af83f1048a12bc12f85611606182c5298a5908a612ec587820902760e843b88a230026011c1f38b0711b61a5c303836b065a200c1ee876b163e1ec413486e5016e283c02a89df0422243c2e8415b801229b40528615063a02d423580410b7a07e4251815b02ca2b5c2668b0711b609cc401879b054d0556585857f1602143c29183f105d60c0c2b0855f0b9628fc223815d160613cc122842902761acc4fa8a8b0c16042c00480a5063a055436c809b0f3e01040fc81ef03ae059404185e50896052c149817c82a309142798b0303ae2d7c34440d19606097c0b98a8880a3196c01e857f04422b043288655174a196417585230a1e01445818561161502ae405881a80a30fc44fa805111c620a4582405180c20fc454581410216014447180d7052620ac3598b0a80a32c2c1e9855f07ce28ec2798a59010a01440528567063902263508770807b00f44778b0f09762c1201ec03d0006196c32883f1191a0a6c30780c10016195432c82eb19463b0c74c8ac1044204ec16a88d505ae0b4479b8b031a520c545858e31047a01845458d710efa157c4b882e51446042c0a08625160234544e284f314b23c141f38a3b1c8e026c0f58d6d09ee180402881f10412066c17181e90132011c5838d7712ce1bdc46b832709f21d044018e531b460ecc3e08e69050207fc71d86411c9e145c4e389971d4a3aec15c885f011212ec5824089961e3a147468ea11d6e0de415b828d01560e02028c09b02760b54585877d16020b9442c88e300a20bc44158919161e07042f78293069626141a184c70132011c5838381105e24dc50783cf110500f632d865107e2195432c82eb174a2b04110803d047a034409d867905ae0b445108a231616296412283e715161b7451d810b0136022442c88e300a20bc44158919161e07042f78293069626141a184c70132011c5838381105e24dc0ba888281a323bc58784bb1609022604d82eb03e2082437585a103d205fc04c85e4807b196c32a86591582230c3ef8b0f05d620c4582400380062e9c40d4007898a1bec25e4003800e15fc58682d50816000c581806b01662c3a001c007161a0b544d18ac1000e000c586857f044228ac58788c310622c12006c0ad089d000e0068b010cd2199c17588df0006022406b803c811307c41bb8b04807b199c01e400d8cd2199c17588df0006001c586800d1582296c068808903c6082401e408985d600040f8854f04521b94044815d08462c3c54c8b0481a31314205857f0f7e1bec480829f0d522c12048c05d073500f642988811055000e003840b161a15fc00682210526000c51586ef11860b54587851312022c2c426884700d6080c5818b05161e2a6422d843280070a4c003840b161a003456082210cce19a41758b0b0006024401e800110b20bc424780d1161e15241018b0507e22c043f48b0300c212bc194403d961a001c0488b030afe003442982090079024656088df00062c2c333866905d60a4c003840b012205443338669000e00342bf8b0d11be06041118b0e8123024442c88530a9e02240ae89d1089213144118b00830323cc37241518cce19a41758007161a15fc104885310b2034429a8b0e80072c2c333866905d6237c149800708162c3400681c5120e06b400184a50ae22de41698b0f04121524366820302a2208c58041519602237c48382090d9a24244a4894107f2199c33482eb000e102c5868ac104422c0c35c8197160e20bc0e7818112f225f412f858d02a21eec2e48a45117e150a0c0cb0300c2099450388a309b605cc22584a10751000e0e28949128225e44be83f91616199c33482eb11be0a4c003840b161a15fc0068221030207144838003161a2c2c333866905d6237c1498007081600340cc820910a61b340688b0f0a92080c4118b008333199c33482eb000e2c3400681e310462c020c0cb0315b20184274806b06fa16945808b0f147e15240cc80011202214c42586d10301066658184e900c206644218a0704be095c583882f0652073c3dd418192720f5420085c90a85000e333866905d6237c149800708162c3456080011202105c429883b0a9e1b9404489c303020574479844b161e212c2518002838b25241fc8b0b0cce19a417588df0526001c2058b0d001a2b0411081c512920fe458586670cd20bac149800110b2123c0688b0f000e0034586840b0a92080c58088df1582246404d82210fde2c1458187e900c22a420e2c85304121b940448571139a071415182bf1606153c0ae8449098a2c041bb8b04838b2c34104857107f2237c205857f1232279404d82dd01362c34104857107f20a4c0e28901082e0eac5818ad900c22c041488a90838b06640e28b0285bb12f426283e7160228b4122829115210afe18c8b0c85231fa4582420393f2078a0e2c6fb10462c02035c707078900f616e840b04461c1c1e28b0e800f2c3401e89a30442001c0358007146e2c2a035ca23027603dc49e83f116160024359879f07a204fc3af4007934600f4101806b001a2b04003803d044204ec49e83f10012))))) (q (q (q (ReplayFast.packedGroup 6 0x2a44305810f095e06140cb8ac5161a1fac4d18611070a25843fc8047045a0c9c0a8855e832f2c442788607099e03442f281670b66196432a8801111e09d42c88b0f09f629bc0cb8b110afe157c2b18a3107a6288c4f6813b0ce20c940208744832f088c2ad877b0b4106163f58b010912172c51f82f909b603fc21483d300f21a0c27d82a714de199451a4115822a077a0b2c7eb090600f43f5864d160e2c2c586873b04be018c0b280510c160fc43038b1113461844216838511ca16cc3fc865904121dc402789e9097220920b2c7eb160212242e58a3f01fe10a40c284c903a616cc32a880101d5013e279815115720c740b28196807b013c583880d158a203c5868b0b0e76018c0e882210cb219544008275111e0fc427d8b0f095e29bc46087df0abe288c0e18563007a088c023855a83a31fac2d9404f8fd6120c031825f0e76013c5868607162212ec58789a30fd60744031825f0e76013c586860716221fac00185b283a321541c283f10b660884341801304121d2a027cb0d16162c04244804f147e1fac2d987f90cbe0f4c3ef8b0e809f1fac5858b010b9628fc2148b0d0e76097c0318b070bde2c44278817103ae07d40f781d1160e2c440b884f1080a15741d186e10b66088402741d18c3a1fac58085cb147e10a40c280ff09122c3426481d10f022c3c2d987f90fbe0f4a2f7c7eb160212244d185ef00060f5a2f7c3850ff115663ca85a085ff12e417f41a389020e8a08ac69d0ade182a04bc1af0346077a027cb07012e013c08a43f39af236042f783b0848315641f982408ba317440b981508ccb071c2b14663895e1c3a1adca4706b5197e1d282af111d195e71d85f88c7f26dc3b382a481ff03fc07c84288bdb26dc2f6463b8d4a328a308c0030b650d1e50183468c1f0f4c35d42538f56094a303c17109e2133a302cb010dc60c0a2fec499045d17ee16a8044874f19bc1d3868e87730ee42d945f98786149a2f7cd61136914be71d82b9078614ba235c6bd0d1d118e407826881af118c23584ce807f134412340378dae035a018c031007e0e6a016c02d006e0e6a06acd271606105c14780d4832f05040cb41638afe058a225c0a908950d6e3e9835a8bdb360426343479d4a190c75d851705720d1a11bcb07012e08da2f3c5590aa62c722eacb0114961b7c3c9873103f9173e58884e30331170e53c8b0e8b7f09946b189128b63213c56281b3161e23d42c745a58a9226b22c9c7d716090ebe11083ae8b0723b40f84237846e21ea0a1c68502860d4a2b8cb010fd21e5a0a9c79f0779003e00786ad02a515ae71e84d288e703e42c9446f962211bc5c384728acf0e344da886f0f45153e2ed835301a217922a1cf630a3e3d8229ec8f7161503ce0798b0c8a2713fc0ff450f8a1e144c276453b8536197468a453589a6263c1ad8e8d0a69105e69384168a6b3c5c550452f9d763a94293c35b09ff391c727424984922ddc18d44fd87e220e227cce8f154103564db87bd0549005e06980d50d7500565868017002a1dc438840458276011218bc5cf16150a6e14d89d9062e236410644cf8ec62c0a263cd61160a1c94140850b1af226d217cc2f9098e133c12f8b0509b72c3458484b916f618743f4864d094b0fc425244cf96120ca43f48b04898f0be42bf87ef10fa1aac1bb8b04894b2c34581860b104912864ec876901f9123e1ae87a885f32c1451f89a307a621ac5818a29161a10cc51f89a310361aec17c853d048a034223cc6550d0d10ce27984e9145107165808a4b038910c64ed8740884f2c342b8842703d1007e00f89a8838b170c0e244239b0229ca07ec0fd13b20c5c46c8a3c882f09c469883170cba345451e42c1961e2134555843d05810f5613881d999460762139c53b04e50a461cb83a90c4a099414843cf872e0ea431287fb0521066e0cd8b0281bb0374588435b9cd60d6a1e2ce6b132d07fe73581fe84f720d413d43c3906a39521ddc4f904f50ed627c8e548763366446b42819b320a0213bc2771add0eae13b8d70801709dc00540c1818235ba1d4c0c11ae10e5e060800a872b18fc267438d8c7e13f2152c63f1ad90a6e14d82a487030a6c30740fd81fa0a92084c3d102110b4e52582d285d31de4369429985d22c4a0e5c299162507260e581c886fb2a1c584436b916a2c22113c8b9044d035e06b854e855f0abc584415194b605421a1c8790c090c9e23c8b02863305b41e1430986122c2a18aca5b0d1106ce46f81b283bb07745894181831a06020adc15b16110bc61da8b0a85bf241411f40cb81960b7a173c87710fd0b7607085ec85a71b8c35b884d1556274a15fca3f03710af6162839c855f196441941c596021fa445b414d9b4634a413b8b071aee07142df82af062a053215bc80710e50a9e472865684e71894139429193b60aba139c63b055d05360a689da84e303f430742298452366a132cb071aee142c2b5423d81a61b5c13842299af23612111c35d0fb505366b88d850299080e58481d9901a29aa0e2cd77160e002c31686250a16358c6b741ad8042008c00e8565159a0e8a0cccb1108060aca0cbc03303f106060b685f882ff17f40ec417d9e0a190c28b87470579056e3f485b282ab245c58040b785aa24d2028c3f10025000e0018b0c808f2c1c34b877b11d900f658680038006195432c86510cb6) (q (ReplayFast.packedGroup 6 0x2c0430385a5098610ec40e83d1069615241bf8285088a003c0c28b0c88772c043038b1109ca024c58785a516220f441a5855d09ba1a6c21d84648c0f181c2bf80928c0f181c58680a7026a2c02303cb07161e2c3416a83d1016e02cc56143ad875a03442c645919b46290a166cb0715761ffa032c061160e095c5888065160e05c41664065956e2c1c58881b702e21574278818d040a01920dbcb11036e0bdc0f4413584da024a023cb070e2a2c3c56284c503221fac274806107e20b5409a8b07158a1fac4d18a69070a206c0e880470ff104d658884030f7e17f42c881351516074430583e28bfb20042d9423b90020a9c11d4423960e35dc285842281eb1fac105803d01e90b6632a82d8808f12bc02345ef85a20b5c11e405f80be181a2f6c7eb0b6517ae588827504160eda0e4cb1109e20fc455982f702e2014440f81c913fa1c5a236cf051ec63a3c7538ebb0572217c3828f0906f211b475b45a596260d2c2d245c390de13443a244c98b8e13222decb1106021b141d141498cb605222d1c7eb0b4516c634186908b47187c4b684248ac7002c3128d6104ed1456117898e89ff1c94147824789a2051412344fb862e228227cc99b07d90f1627f83c4828b32e43618cb681d335dc58387c9138e020c11780e90289062e3da818a89b7082c22344c98d861a32263c7710dcd13063f18a8485bb363c16e8d8c81df008c01080f281c30364070853c803703b4077853c8033006400d80f28953097c19444a5961e0b3c21a4473936e368c521446d9d323a82234ce3113d6134c1e244658a2a130c1bf4175864e12bc0ba414590de279a080c3a9028a21a207cc10101f2166a230c2b91ec61cda22fc19d1a510f6e09d83da81eb03d43f0443d820211ca21ac617119e16ba032c065155910a654c88cd12050f7650284c6877b258c2544363961a0fc412b8089009d0d1e2608e8c866f021c47d432d9a621282193cb07159a1bc2172cd790bd908c6245823084eb00f440d4229848e08a20a3cac9028d09b616a857f15a908f62b7805103d107d658982eb047a123a0bbc1770f4a168a0e9cb0f12da0a4c21e87ac836311a423084ce8337260c064c3f10ee20324025810a832f2c3c46685c2830b030c51540ff9c62248a044c0510111020e4e387c90cfe17f2024cb130a92283201ecb0b007a3d8c5898e47161a3a6439d8d290c7609c469884a10756097c3f5806303a201242d9857f13ee196c32c86551e6e368c3058ec304ea0fc42f584fb1522043c1b18a6f030a07ac041813b01fe070c7188265029a3c144ed87411246065c7188d29075609944ed8923160e203c401813b03863c143f581d107e212bc79b825f076e06e456680450abe0b941f38a3b02ea34542798151076628f4068854f136e1f043d88a4314c6175c71d86411c9e145c4e383c51d4a3aec15c885f0e0a194c78487c306f23cbc75b8f1f1d423c54746845f08ba3a0c742832d03360cea0cbcb111e2e13c41b284cf02ce05b4079877114c6012c0f78b0f1d06140c1a3408384be1fac4fb81d1161a0fc4087860b03a6097c3f589f703a22c341f8810f0b66196c5bf83c101ca32343cf81eb095e3b0c3058da30afe3cdc32a86591c8e34a41388d3109420eac1db855f09e60544529804f0c2a029418e80d114da2c1c6bb8265029a236c45280d700822b344ed81f91c6205d42a785bd0e82020c49187b113ce100453181b1032d074e58884f1064a02940e984ce80931fac0e8803d16262c3439d825f00920b540fa8651122222bc03c41f58fd616ca0f7cb13080a23a42a481f90a6e0104232831a83a701043f341b18fd616cc32a8659076e15fc20383ed13d9065e7938e311c8e3c1450881b10a9a172c33a8d1519720ad41178e3b0f92134c25683c509f1061658084890b9628fc3598165085101e658682d5094901263f5848300f207ac5868b0b07e200f47b18b131c8e3a6439d8d290c7609c469884a10756002c12f87eb00c63cdc0e982210cb6196432a860b1522043c7618da3009204ec16b80ff1c622c1c28581851c8e2c347188da31a520eac13289db124605343a08b07101e200c6bb813b0cb63b0c1f88221095e195432c8f371ec62c4c12f83b703722b34022819716161fac05f83f10b622c4c5158b0f0caa263458181ef0ca207d407289f483eb122c0308a2b161e2c2c32c8655126a1c8409d835706b20b8c35a82090d06113442085d316220a8c278818102da11b20f7cb01091228fc0538816832f157c1728a37147605d468a8c8d09e605441d98f05147a03442a789b711b61f043d88a4307ba298c2eb8e3b19721904727822f0a2e271c2568649078a3a3c741862306963c54234814e830b2c4478b84f1099e059c0b680f30ee20b8c025843503863c141b285491ac22c3c7418d6b0a0609b2024c6550cb2196c1108b0d07e20cdc48888ef077a24c4024835501ca27f40c2819683a71fac2d941d1844216ca0e1ca370856288a0cbcb1109e2077c052869c830b2c3c30f87eb089a082431b82e3092a0c5c02d40ff80a21a843b84079961a2c2c1f8803d16261cec3f58b010b9628fc07f842900f213ec537818509122c0443b86ba830b059416a80a7161e1f7c1a580b302920ee20b2c1b9144a074c332403d961a2c2c0b2880d07e22b14407803d0e76097c3f580630c9a) (ReplayFast.packedGroup 6 0x38c4148827b072638ec1e183650a1635dc7b08f370a6a252c6b08174814b2c3403083f1162213c400780bf00862c1c38a8b0f07a22c4c58087e9065206742548a9113ea130440784af0c16046c08f80a1014a100c03480b70972129c1a781d50b7902965838184814301841f884f1160e1c545878b13158a04ec1a184b5064a02941a7834d12322454453809d039e070454980a10f360e441a282130681023e4ec823f08be34c2046c4c503221c5458784030dfe13945898ac50fd20674254849d039a17f2032c7ed14761652021ca7f161602fc021806504ae02341738b0d07e2018408781210c3e25b4072808f011208c4499408f960212242d8408d80ca095c05f8b11080a157458684fd11fe068a032c0bf00862c1c0328acd05ce023c58683f100c204145bf808d0fd61ff407a896d074a17ac06e85830b1a16cc4fa815d095e19ec07280e301be1a5c49981b508c604ec3d3408d811a2c34007826d07e2010c03284bb160e02fc20287eb0b3a03d41d283b70b1a27d412f811900c213c4267816702da0fc458980d70362117430a831b02760b5c06480af14460b8c299830b03de0f9c1d0855103a6094a082c00f1e0a3b0c05f8b0d14563a0c6bb8ca304e20e5c583850b0c5a38c40478d1501fa0ea41328601011a368c4ed83bb0726010c28181eb012e290c32b86430a2e38ec03284bb020a02fc5158e8304da3cdc7b18ec31e0a27ac7468ea71d760ae442f87051e120de475b8e991d4104166d18b070a1635dc4a58d6102e9037607a833a811f010c0328b07104e2c3405382bf10fa0cea046c04300ca2c1c5808827161a029c15f887d067501967188d77194609c41cb8b070a1618b402185031d86003c7828b111e2e0d94046857f1e6e368c155808f1602345411f81eb075209944ed83bb012e290c71d83c30a260374427806481bb3d8c06e86430a2e193c3e18f2f1e3e217c15c8ebb1d323a9206ece311c760f0c0f58da3160e142c6bb8ca308d2252c6b08174812f04144db408f811a15ec2ba800f1622101458380bf0fd20df40ce825f011e2c341f8806113ea025c08e811f01ba04cc28385e7099a113a047ce311aee328c1388397160e142c316808d1b460aac0ce8d291a6212841d4826513b60eec02187e90afe3cdc2bd8575001e2c441b284051e2e02fc2818ec31e0a344c51e8b0d07e227d408e811f01ba3a6428d85e71ec607dc4db8a431c760f0c28986410a2e193c3e18f2f1e3e217c15c8ebb1d4a11a44a58d6102e902360468b01011e09b4586408f9e6e003c04680bf0086140c7618f05161a28ac7418d611d323c5c58883651aee328c1388397160e142c3168e311a2a03f41d482650c02368c4ed83bb0726190428b864f160207ac6b581750b22252c71d865713d63a947468ebb1d420ae40c6408d811e1fa45888b07017e02341ab835513fa2c341f8862f09ae1632046cb0d162228fc05f830d09ea090452e808f049a010c10c87e9080a2c1c1f8806113ea2a4408e80dd013615942f3854f04261634231880f0119023e0be8e990696010c3f4800f1622101471880bf19463b0c58683f113ea046408d81a30a86368c04741a3962213c40d1417d961a1fa405f83f10e4227d40724175936a041651e859d1a51036e5838acd02e9023e6bb8271072e2c1c285862d05563a0c2818b011a26029c07e8f37075209944ed83bb072605f432b8a431ac235aa046c71d08ad010e58580430fd6120a021cb0d161e0d2c05f834307e2018454e86ef14560efc2bd804301120cdc1cd8b0108260afc42d81051621010e587834b161a0fc405f86ef068615241e88043057e1fac033cb01161e06e44fa83e701b6037c071837f036a0a342594043960e003c587834b161a0fc403380bf145615ec71883bf0dde0d0c2a48ec316221014278823b11d2167434e81db0f1202342f682930cf619f42a6859707ce0f7c1f1833f0085019e05f8b0f0232023c44280670fb108ee0078b1106ca101478b8da3160e142c6518271072e35dc31682ab1e6e3a147828b011a261fa40ce80fd13ea34a41d480dd023a047c51e82650a36154c2f3833913b63d8c1dd839303ee26dc52186571c762a8474689c71c8e393a0c6ceb710be0de478f8f091e5e1e344ff41858efa019607a823a801f17d45858093030a003c03282c1031a2c32007c00f00ca2c1c20383a5161628dc35985c10675003e2fa8b0d01262c3c1a5800f02762a72007c00f00ca26445858a371445079e3f48482809f095c1f88061009d063612b834b066e2a740c6816b062a079a0e4c9bb126501960c28b1100ca07244af881f161907260498065030a0724586406580ca003c0498b07074a08f45bf8b0b146e0b0407a83430856288a11ecb07161602fc04982c1161a107451541c985ee122c58881c904790376588810509e203740b38234839302fc0e4441b8726190a0c7c18f00b50196049818508362c3420e848b00c910760078613161603d42158b0b10f228dc51141c9883a072220dc43b133a266c4f642f79622106c17b443b961a003c0498b0f06962a7409d8b0b146e288a11fcd15047e03f44058a6b1945076651e81d883b706340b681da830b2c0440a87e90b6619ea09ac8b91561003e007857f0125003e007840b0125003e00781351619003e580800f014e2c32007c093161e))) (q (ReplayFast.packedGroup 6 0x66658681410331075e395869d02ce2a2c0eb41998bee07e20a4cb010fe205220b6cf05023e145c78a81991d1a1d54750816c82d73a64782824f03b50436782811f0a2e3c540b540e19c76393c78a8f0506fe271c28b801901c204341bc416b9d1a05aa0d4cb0b10ee0c220a5c7f10b6501fe7938f290882262c24f8129063500a62bf8b0b162228fc0dc887710fa04ec2e587f116fe2c341f88061160e2b341c785b30caa088456586830b1a08cc4fa89e9076e182c3cf86f70da212bc27981510bca0c7455c8029029601040fc82ed080206a42a6829300fd0ac63a981d683b3393c78a8b111c8e2c3478281d503b23c9c79489c709460d12140c86f028a13440edc7551316076a07ec0fd1ad632346c0872505020b74158439182762ae21c7cb091016206a1c4c0c102310e1620f8b89041f101410741e79c7a3c1474285f913d6079a1bfcf1516223c141ad81e6806700cc217431596120c54580437d9016206a0b6c2b91012254478486610f2205b21bccf0506b638ec3aa8e4f057204cc4a88f090cc220240728ea1042a3a3406f89c709360064500434f876e15821a2ca0b1351073e02b80330639066678a8b111e0a3ab475788710a0624e42eb8e85039d05ae7508199139205aa093c127143207e219ecf151e0a0f1408f81d50a2e066219cc3f10ade0e62126ce3d13d6195c1264127824e0442194ca3304c5066678a8b111d5a21c4281876f03310c963fa874d00cd0c6e0958b1c856f349c5818c8d1602345410682b6862b005c3f8806707ae206c32c872f13b90a5e65c8cb710de1af44f341ef9462295452b41d99e0a2c3c741835b1d1a047c750851702420ae40ec8951101219847568eaf10e2039449f81ef052d0c2e28987ce856f26d43de82b6803703bc00d89a0860b26fc01d42bf89a205fa15bcc8d056e26d2097ccb9196e051409781310eaa0ae40be42b78eda0e342b380ed09310516268814502190ac624c838c854b0d9419e4291870214ea0becb111e2e10fc0be425387561fea120c48906b907de58087f700cd05d632189c70a2e193c7468105139205d20d9c5171d1a193c4e381050032038410a810d036505d610a82b902e905b6082816c83e703d410a41bf9a7634f40fb81fb03e609020dac253057105ae15c89510c86202428b8f090cc23c6c79881b482c704d478480e502c606fa01dc9511e5e126c32188090a2e3c240b58f1b00750a260fd80f307ba280c71d828904750a36746823b9e0a140c32189c90475084e109829a85173cdc24d4287801e2c2211fc0e5047d094e2c28754839b3c5c3308b1101ca073414b424d8eaa3a3415c8ea1101207620e6c365039909061c4838f163908fe10a89cb039908f651f878283b33c140ec41339e0a04ca11dc517057207067828b111e2e0d940e0423384be1632118c0bf09f9079e746818583ce3c9c79484a3023e145c75081210572254433081e701ca3ca410a8a0b01be16140c2421989e21c9a007c00f0fd61ca210bc32f050d063620f84050fb5047674c811c82fb193c0be416d82da0852099c1330f22126c06f818d0429084e3b488fc83333c147508121057206644a88f090cc220240728eaf052e24e40f7c0df0bae219a0dac0e5036907b674c81e7823e3a8428b812103b7193c15c894483b33c240cc41d58c821d5428b8460836b06d414b417592a205d20e7ce8d0239073643380de838304d44a241bf9e5e08540dac49b01bd06ce39f80f483333c1409987910936037c14b818d837e198409a83651e290616404849b1e121e4208ec11f1d42145c08e864f057205f60828951042a05d6797816d893603d20b5c2b10ca5058e1588f20826b217c329413390be3c82090cea71d79047e7528644823b3a9475e411b872e18b208cc3970c49002e0058624820b3d8430440f59ec217a2072cf630c11038e7b1860c81bf3d8c2f440dd876e160a05bc233160d02be2478b128157076458440a783ce2c22052c8951625028607e863e812f10d4587408f82c62c4a046c0ab1611011e1ca804585360a92007c00f06c1010e1828504801f003c0218b13017e095c02384bb1582268c2168b0f11d60f44586805107e201a449988fb0f8a01140b58a2102a22c02023c00f04ae02fc5888171008e2c3427e80510e1a13c421c848b0842102423a82b3042e29c2023c00f162205c405f8b010fd2011c270840309ca2c3427e870d07e2029c0cc82d5034607e44fa8b0f0732155c2bb84b9103207b438b4067890e2c02023c04316262c040ad8b0b160228fc1e984890d05003e0218b13160e2b14023880d0c66176c007896113460e1441f87770269003e0218b07008e2c4c5628633101a176c0078b1300721f6c4538777056d003e0218b070e2a3a146d183d5008e2c4c30e823f075209944ed8291158a20346b08d6b148609ec1c9828b001e2c441b28f170c4e14f47b08ec31e0a391c1ad8aa11d1a271c7278e3b1c61011e0218b070e2a2c3c1e88b13158a02fc02389a3085a1ee44758b0d07e206cc03487c516160be43f58066808f2c2c58680431626003c0528047161a02940218b071622003c03083f1017e2c4c3f4832909522a444fa84c1101e12bc305811b023e02340508184808f3454023800f1e0a3b0c6d18ca304e2010c58381eb011e0ea413289db012e290c38a8e851622) (q (ReplayFast.packedGroup 6 0x20c205857f05aa2c243f5806b1606202c2c64083960a2c243f585b300762c1c58483a5160a2c2c1108163160a2c1c041859d029a38c46d18c8d07022c0c6948213075216fc4ed83bb0b6a01841f88ca300762c241d28b0b106e1fac2ba857b0ffa3cdc761816b1e0a142c6bb81eb03322c14583859d029a38c46d18c8d07022c0c6948213075216fc4ed83bb0b6a01841f8803b16120e9458588370fd61ff479b816b12da187c20284f1025a34540b38acd05ce27a406e858d046613045298a59095e06c418f854f0a6e1d5c3bd87b911ba0e1a0b3cb0309e207ac1c08d2904260ea42df89db00c2328c58385031d863c146bb8e31041a26dc5218e3b0786144c11984cf02ce3a64320851703820ae43aa865708d23a0c11785490b8506665888f1505ce0cec44689e90dee163468a8233098227d45298a591c8e12bc106860b00fe248c16689b70c96293c5218d6114c615cc1178e3b13d611a474781ec825b2c1c2ce8b0309e216d40308b090fd62c2c30f832b046627d409684cf02ce0662041cb0501062c243f585b281072c1c2ce8082830b323414880d5136e32e465b886f0d7a1e8a041cb0700762c145858b09074a058c5818b090ca201841f88ca300762c1c1d28b05161620dc3f58e311aee32341c0850b023634a410983a90b7e180411087fd1e6e3b0c0b581eb1b46276c1dd808316222b34173844d13d2223437b881b098208cc5298a591a2a391c257860b041a248c2f282cd136e1ec43258a4f1486175c6b08a630bfe38ec4f58e990679058e5808a3f033e015a041ce311aee32341c08b05160e142c08d8213075216fc3008da313b60eec0f5806107e200ec1d28b0b106e140c79b8ec302d63c14202836512ae3a64741839301060e041098d611ad5020e5218e3b0cae07543aa8f1705720b9c06d8163111a3a8468a8e8d1c8e393c041416b960a2c2c0b58383058106064fd84b082d72c14583816596162c242ce8605160601840e1414396162c042e581ab047900ee01d82d5161e15fc582879c82572c1c30c87b1028503462c289a90eaa0bb201dc03b161102ee0d5849880af2c042448a3f102d01463aa8ea105720aec152403b960a1fac5878b0b069602ec0288b0311a21d6c0e88b1107e205142a4840500760594323855d0a7e163404685b70af615d412f855f046e13cc395805704c6073c1cd809908e204ac09480d10ee105960288b030b3a2c1a068c1591131014658280bb16161fac58781d100a2181403081c280a30d841f880610466050401d801900a2022435085490fd616cc3ce80030a462c4417b864703b61caa01dcb0b1602122451f860e803307ac5838ac50fd60744587836107e20184548809b0466050465185491e0a3cdc7428e31191a0e046d185b30b3a17d40a680031a523b0c5888f17042613c4474840506ca0ea42df854f099e075c4ed87af02ce00642688e99077616141478393136e290c71d86570eaa0ae401d8ea11d1a271c7238e4e81772c3c585834b160a05ac5878b0b06962c143f5816516162c143f581810176034403081d106c6157c4d389a513d905965808489147e019c0c285490fd607442d383f100c22a44119814102c9061658387d5162206e443b89ec82d72c0c2ce8b070faa2c442b089a7134a27b20a2c4f9146e1fac0a28659041621f44eb8739052905163f5878f0b1a069c32a899d0db61ccc4ea41339d323c14718851702d606142688e8d02fe263a068cb050fd6120a05dc181038e07ac6b08b050fd632341c081b519460fc403081d11522036c04d82391a52084c6b58e851c6232341c0838901820994300842307760e4c11c8d29160e2b342858d770fd63cdc5858da30b6616342fa8a430cb219547618e3b0cae0edc723855f1c9e13cc068854f0f6214f44e38e8d0266345417980ba82670d14782812105523a1464682b902663c241c7826f10de0514268898b02c63a6475041b5960a2c1c2da4181961e071c2a48f05191a0e046b0838901820d2c58287eb1e6e3a147188b1109e21f54202818106922c1c13285371d3218042b28da30b3a276c69483bb07e201842b78213072635ac5218657068a16342fa823301a212bc76184cf0bca145c0b387af036a07020e3cb0b160a01840e140e19e6e38c458588791d86391c07041c3946e1fac2d9858d0cb219540e1842b0d66157c21986db0e7a03420d0cc8d138e27ac14b84ca82cb026c3f5823300c22c2c51f859d0b1a1aec43b877d037228940b2841f0312068458884f3038e299c29b889d081e0ac4130856512d21e8419f813d11890a067188c8d030a3a344c78281045d0de623584c903f9052e2ce8a370c0a052c1578655085610cc1bc423f9d423a14583850b191a0e046bb811b1c620aac1d485bf13b60eec1c9859d1a523cdc58580ab136e290c32b811f02420ae415d82a51d5a3abc43881451272279c1178491095a193c1c7823e86f30fb41bc42a59012272c33080e5042a037c24d82a51e5d0e3e336877286ff100442486c686f32c243f883ad0d7504865098120868b3a6408f41638c86202428b81628637064c3df405b93fa016a0b0c6b302c10c2616a87be860b0ed429342ed8572271c18240ad899a112422780ad092e07e216ecb09029620043ed42b182ce0ac20ccc141033207e41c88b0b0b961c6a0edc9fd098d) (ReplayFast.packedGroup 6 0x145c746898f1516022a0c2cb09160a1fac58787df0b6505be58285f482c7024c582415186fe2c2a01dc5e3007500ce0198b1080a3195c1a28e8d00a1039e090834505720aec78b838f1396073201dc4f90d7500ce2e88370803f2c2c0198b09003e2c1401d814901ab21e432d89631626114c3f588df10aa25545868b1112fa25e404d81ef12ee201410b409b807a207c583403b961a00ec0468b0500662c4c2db8d79160a00cc00f8b0901262c2c589803b11a22c441b2875b19463c5c7828ec308a63cdc7188c8d0ab6157c54c8a8f1c8e295452f8e85149e026c0978d27052203541298563051e039c6c0860107760e4c0a88b1308a6157c52f855b151e29545278c8d19460a3c6d1849282a33a640d0412f8e7a206a04dc55f14be29543f58b01064a0c0c02b85cb0ed61e1423c403b961600cc584801f160a00f458180331626007c5858b0508a62c243f58b0707e2018412b812f103e2c4413a8ac11346082c4b0855f015e0744547815114a6296410481730b421e1401d8162807b2c0c58987eb07e201840b78b131606169c0978ac50fd6156c11981d11522157c04d84f3099e05cc11685e509de1dec01e820b0ab2088a0b7c801136226bc15381f1041600f43f0412f8fd62c042448a3f07a60744341812f0d962394331412f9602122436586b3007a136a00fcb09003e196c3c78b0481fb35e40e38d810e4a14046bc81c71b02349c6b081b2803f007c5864067962620040eb401f9612007c033880b1035019e00f8b09160a019c03c80ea80cf2c2c0198b05003e2c04157806680f3088458181910b4e2a2c03c40eb8fd616ca045cf1716220d943278105042a03d424d8f2f12a20ae4651860b191a3a640978755045e06fc756406796022c4c12082dc803f2c14019801f16262a642db855a803f00cc5898b09030a2c145838b0f01fa019c0458b110f1e196432a8a7f1946368c7618b0b1036007c68a8b1116260bac5828ac1039605b401c8e471d32006a045c2d50fd609ac0e8881b0f3a097c20186ff06920fc42db84b90fa205bc065872b009a0d3404540cb81960ca2033c0fd00662c245828b0b1626005e58087eb0b6e206c2448a3f00ce005c39780ea81fb2c3c583803316262c245828b0b004f2c0c030825709d20b543f580fd1602207c0c884cf1622009c0b989a314da16e41b081d1009d03f61eb801f0fbe0bfc58840e79af23604539850107e500fe6bc8c8d1a2a0a6c6b58d81160e2c04392849301fa0ab4073803e83b7323414d8d6b1b0229cc1d88247071907665898a970ab61a543c7412f9d3204ba0ebcb13158a00e42c741858066024c582416d85aa1cf4274873514da16e200fc2f90fbe0f5a00dce85191a0e0414883cf1c62349c12989db07760e4c4918f051af23c54585820d003606140b68d81092638ec0d08e4f1e4e3ca4505801e838f323414881c6808b328c1b482be803738c45858c8d14060a5c1c0829b0752011427b89db0cae280c00d82b4838f35846b541b3991a13fc1ee41a19d0a38ec32b8e4f068a06cc08e418f9c9e05d200fc9c7003e06820baca0302e90366183818e81130364076895c802719441f88221161e25b4009808904ae01844888931021e0d54171849513fa13ea0d4cb0b1602172c3f5896d106e0db40d4417b96222c0c52d817a836b38c45858b0f1d060b0428186571e0a07520d8c94b0a02132a0d5cb0f080a157417d82bc832f3a0c7238e31161638ec32b81d882d720dc1d2888e82bf2c1c31587b106a504de587896d032d00ce0198b0c81231fac32c820b007a0a52041cb0f059e25b430f870903fa0d645288958808f18dc19d403b8ca21aba019cb05161600ec4b68b090fd620dc09b8b09160a011c01d80831616234c3f584bb16221574202815f0eb602342c0881b03a2097c11b80330afe131416a84e3012212f2019c96d119a1d6c1f8822b0fd607442db84bb162210142ae86470ffa2a6430f81450abe13cc43083a3085216b401982930a9211c4224415f8976207c58841379602172c1b681a88123064c4884047961600ec5828b09106e1fac4b681b116162c140418b09007620dc3f5804705ce120c048857f0332034c4f640918fd60b9c24183f112da187c0b5819f098a102c13682d507062c0c52d82c1034e1bd40e8858d0bea0ee410489a70b4224c412f835706aa0b8c0c9813702ba013400380cb123606ac3914047960a2c2c01d87fd01062c243f5896d0c3e2c442ae84050a6e15442a480910afe057c79b8da31c6232341c08d6107120aac5858b0505823a0c0608b11080a020c2ae864700762c2441b87eb0c3e233c4648bbd05863b0c4ac858d091a074456985dd0f4a162412f87991a2a328c4d48499066208dc6bc829b008a0ab407e838d008e157c4898e3b076213cc1e183bb0566391c531828882bf0ffc2d788410bba16244cf82e90b8e1a0c342815f0d7e207c430855e83632c042e5836d03532c2c58085cb091228fc0d481f083571544227419f8fd620dc24181990caa16ca0ccc1d102cd05ae2ae8405014a0b14048c7eb12da187c17d83ff108217743d28589133e0ba42e3842504421a0c24a820907e202443744167869e27a4581824506c5058e2f7804e81072c2c01d8b0501062c2441b8b07074a223a041c083160a2c243f5865b0b65020e583803b160a)))) (q (q (ReplayFast.packedGroup 6 0xf42868521161e0d2c04887eb002a01ec2c6864d0b6608cc54881c3095e182c32a80c9009627f40008349050a07c458884510542269c37b8637159a00cc2f287b11059005658181eb1d0a32341c08d2904260ea408c8e310022007c5848da3055616fc4ed83bb07262c2c00d8b05160e00f42948203194601147618d771e6e006401880391e2a3a6400a8b03160a004400f8b0900362c1c1018061161600f42948ca3008a3b0c6d18c8d070234a41098e851c62052c68a807d1c8e38ec727823f01d23a3200acf050052345403e8e3b0cae0d1400a403b9602344c244860506de28fc10680a113da3c1432689f50466290c43b860b1c76195c0dc807f1e2e068c2408e9906d21344068822f09a500a65828b07040600a201cc3f11606018445580d7019223c2018c019160607ac7428c8d070234a410983a9023238c4008801f1612368c15585bf13b60eec1c98b0b00362c14583820300c200f42ba857b0a3214842948ca3008a3b0c6bb8f3716223c5c27884b703be04e41278e990c8200c414784731c76195c3aa82b9057607040a580511a2a1452018c1e5162213c465c8cb710de04c434e829d010100665848b050fd608ca00ac5170501004600d8b0f003e2c2c584801500320524018834b062a00e4103820500921dc4008833880732c3c5848019006200541a58b0516162c042e587eb160e202c1d783bd061a050c31081a5025500c65848019002a2c145858017162500665828b0f003e00640188207040a17d43a582210f1d00c600a859d160d0066584801b002a2c143f58f371d0a2c3c7188b0b191a0e0458984530eb623446518b111e2e006404980d503a20fc47828ec3073223041b28da30b3a206c2db822b1ac235e440985fb0ab623e41d980c10712391c68a803f05be2a3c1558e3b1226192c72781db0c7a248c1c98174803300544c68b06802b006c00a8b0b160a2c245808489161e019c1a583f10032088432a889b0d0629f40c48056803300541eb8b00802b019c5848b050fd62c3c00f8015040e08143b888ef0b6500565858b0900362c1458183f100c232341c08d2904260ea408c8e311b460aac0f58b0f00ce0d2c02c8ec31e6e3a1400f8b071aee16fc285820310d2328c1dd8393002a2c440188019044223bc44d8003061a036c16b82d100720ff46b08e3b0cae26d44a589eb1d32043200ccb0900ce0054588801b160a2c0c0188019003e3c1478a8e85191a0e046948213075204647188da3055616fc43483bb07262c1c1018ca31aee07ac02c8ec31e6e0f5c68a807d1c76195c1a285171d320a0200cc01b160a00645814031802a2c4400d8b0b1c8e007c5828b0300ce2c1c0368f150406328c6d181eb00b23b0c64683811a52084c7428e310076345403e8e3b1c9e03a474c8e8d047d005600a8059003e019c5878b09160a2c1c101881b06922c0c030834b04be010c03d819a802b2c0c2788b0500362c1c1018b0b16120fc40308b0f00ce0d2c02c801f146e01b400a825f121a23bc2c980310442226c09d832702a20924233814e80632c0c64683811a52084c00f8067075216fc4348e311d0a2c2c584801b160a2c3c58380590406005412f890d11de0b4416b83fd0cae38ec2c98d6100da04646d182ab07760e4c2858d7707e207ac1a58ec30fd63cdc3e3889b061a01bc4da894b13d63a3407380310daa1ebc35382250cee0bc2037cb050406328c64680ab051e00e468a8cb90ce6142200acb0309e2018426780770192005419c406d8d6225c2033cb0900362c145858b1300ce2c2c5828b0f00362c24581803d160e026c5898b1104ea10b4105835d0f3a0d8410485ee80cf2c04244815b147e0f4c34140598bea2c12022c5f51609010e581806104be135c474811480733234106828f01763452018ce310a7a22c2016cd151946323469382b7008a180a00dcb0900362c3c2bf87df0f1e2c12013c351110d006e5898b0502c605bc7618b091b461fac013858114fe195432c8ca30036009c5828b1316122c2c016801680372c4456081cb05d602bc01c86c106ee206c7238b011a2a05b474c801a805b2c3c0b184030dfe1314584802700ce007c40d881304be2c4c1be8b07160a08ac1a484e314fe0fc465187eb0b02196432a82210aee15f46d1816f1d8638c45858c8d070216dc22984b90ab61f44547802d02e2182c02c8300805b192c693829101fa094c1e78e3b13b60f0c1dd8a6300862b0417c86ab107a00b416583eb0061010e7828b0f1d0a38ec18283450a2e2c4c3e884b908061bfc2628b070692138c1f885770afa0b542e78e9900ea3a642e78f17161e100c37f84c506ca138c5898f051c8e073c0d081f90072044409181410c7201b4092806f08fa14e41288095035e010c58e4075805a07e4127811102461d5409282b902fa00e431c84c5160e100c0888123016e049423e853902e6114404a815d05260a8c3ae88770ba500c61f1815d024614e2016c031019600b403a81ba80cf2c145848b0f0fbe1e3a013c067161e2c245898b051616009a033cda31c6232341c08b031a52084c1d4811905562c14584816f1d86058c7828e85161e2c1c6bb85bf0b4e276c65183bb072606142be857700ce2c245828b0700f203aa033cb011a262114157820d0442195403380a103ea290c5888f171c76195c1b28345023a) (q (ReplayFast.packedGroup 6 0x2c1c4c685b50afe05942d9865b1d8608847828f3707e215d42bd814d1c6232341c08b031a52084c08083bb0a1a14842948503162204b403e8e3b0786144c00c83f1078e0dcc228847b0b16015412a860a80333a0c32b86430a2e070415c8e990ea9004e0088b0b00022c1458488370fd6187c4b6801f1c6232341c08da30036081c1028d61002a1dc406083890556006458884bb05ce00a42fa826b005e3b0c6518d7907e200c4741802504421954488868312620edc17180370c6e1f3474c805d1a2a01f4009849907360a6c71d8d27056e1254489886907860c140d8831707760c2c4f58035021a065479b402580222c2c584801b003e0814103877100022c1400c8b11097600a42fa826b00620fc43f5861f12da1214012825f0d5a260c2b7805d06b2043c3e6803880631694208833880532c2c000801916220b9c5848b050976004400f801b040e08143b887eb0c3e2c0c014877111de03644bf40298052196c3418637002500a600f8207160a1fac30f8b0b060e009402d86ac804b2c1430f8b0b12da1fac345841106aa29443d2808901050066008801f0036081c5858b09040a1dc40008b05080a17d400c8031004a067c008801f003608141038b0b16121dc4582802904d617d40008405003200c474c80251e6e260c298856f0d5a00bc6bc8e8319463b0c1b28da31c6232341c08d6107120aac5b28f170066349c148825310d235ac1dd8d81072606d44948501036500e65858b05106e1fac4b6848506f212bc31b82d9089900ce12b860b13fa014c0d1403186aa0f2452881d2805f09ac1f88207040a1dc43f5880b0eea1f1c4888a2f043900a640f801b960e167400d402589c6001a00dcb0b16122c145838203000220dc3f5801f16060184012802f1612006c32d8ec30002004400f8b0b004a0b4416b80151e0a140c6468381160a2c1c2858b031a52084c08083fd1c6238ec1e18da31aee046c15583bb0a2604ec4b6806f03d635844da894b08d2190c28b89eb04da3cdc101806119460e940b5883708da00a417380470676223410486f71a2a03243e5825f07ea062c1c5402f96220cec1048233019100a61b28ec31e2e3a640ea40259612006c32d8ec31b4638c46bb8c8d07022c14583850b02360aac00f8011160634a4109810107762c2c1368f3700020e940b58503106e23bc74182c11d320e4c0148b090036196c7618b0b160a23bc1608f050002140c6d18e311aee32341c08b070a16046c155801f00222c0c694821302020eec741839304423a64320851712220d541ab89fd0a3a14ac1368f37040601840f58ca3074a05ac41b836509e2086401282e7008e22341fa8d1500fa08bc1264025803e32341c08b050022040478b81b507fa11cc012828f10de0e8a014cb1105ce223403e819680372c145838203160601845848001074a2c2c41b87eb003e121412f801b0192082403d844d09ae2c4200dcb0b003e2c140008b09106e004458387eb090a17d47618c8d0702142c5818d2904260404381807d1c6238ec1e18da31aee046c15583bb0a26203c12f8d150c3e25b4345826d1e6e07ac1018ca302d61ff4014807d160609b479b806107e213c426780770036035c478402996220cec1d384071c8e393c0748e990679006e00c83651d863c5c74c81b48033009c19c401596162c1441b87eb0c3e25b44268103155605da008c001162623345828b090fd60e7c400858080032c14585801b00022c243c7881b0caa0064585801b160a004400f8b090002051458785f50f1e196432a834f16220d2453f83f11036097c4c68b070fd6193400a834b0a42143428c857b040e081435686470ee2013402e87450782043c0858129043e282411a401596122c140008a7f00362634585878f0cb219541a78b11028a0d9478b881b102617d47618f05194608ac6d18f371d0a38c464683811626114c2db855b0abe391c5478a55025e1cbc32583b3149e349c1488d3d051e094c1e782e513b6005200ccb01091207dc51f86b30e5e289200ac63d1c76248c1c9818e8003004400d8b05003e2c2c5818b090fd6000412b802f003e2c0c5848b050fd600440008257191a0e046948213075204647188da305562c2c00d8f371d0a07ac030881f16223c5400a85291ac2244c6b589db07760e4c00c8ca3005235e46c081b30cae0d140188e990066345410689b50072250c2fa894b1d86079a01cc01f1d0a006c0088b0316122c143f58b0b0002095c40f8061162200542948da3191a0e0469482130752358448989db023238c415583bb072600646b58ca303d600a46bc8d810366195c1a280311d3200cc68a8e3b1e2a3cdc01c8b09160a1fac32d85b280733b0c0f3813310de05fa017cb01091228fc05383d70d06193432a887707a6182c03083f100ae06e45128b131522043c20f84f30a32087c01781a280672c445858a3f0372193430580e080632c0c5848b0b160a006c03081c280532c0c584801f160a0004030801907e21fac326821c80332c143f58482802b1fac12b809116261aac4d182090c9a0d842af80c9009d00066468381160634a410983a9023238c4008801f1612368c1558b0b00362c143f58f371d0a2c1c6bb85bf008a080c01e89db1d86328c29085190af615d41dd83f1072600ec5858b0900362c145818011003e2c1c10183f100c2) (ReplayFast.packedGroup 6 0x1b401e808b1a4e3a1438f872504f6292440d86590caa3b0c12f807b161a391c47f8d1506b6291c0fd8a3d1c6226d43c5894b1e0a3a1400d4033960a1e3a00dc033003500f605f80008027004c42e81dd1609004e58780011b463c14064885d16163a141a68e99085a2c445828d61011e003c0098b030456032c53f8ca3007a105c20f8409031a244c2a588eb0abe35e44ed804b008e13cc52a8b0d1c8e025438f83b30c960fc402e82d700c2250c3928a47003e3b0c524403d90ba2c140658001085a0324585881b04be0284475855f161a1594279823111fe00f2065c00f16062c1c04640c9817e0002057ca391605010623f844a8037006c090804081072c2c04180ae80bf000402f8b0a81832c2c084800080cb25ac032401796162c4c00b8b08817b2c2c3808000809b003c02640bb92b6054a05bc2d3161502d61fd8b0a81670e745854015802a0dec589401180222c2a057cb0b026e2c4a056c4a51615014e0298b0a805b096c01640ab8eca000201cc039161500ee01d8b0a812f025c58540a784d22c2a052c45b1615028e2e28b0a814316dc589409d85822c2a04dc571161502660e28b0a812b244c1398430804f02fc000402592a2000e3278025004e000c10a409186b22172005cd61160a003c693800a811f3584582800f1a4e09da001c0f50006037a014c003005100960018024811723445894089919a2c4a040c003014901fe001808e80fb000c14c407b888e2c4a03cc0030fa901de00180bc80df000c2aa406d92e22c4a02cc003135901560018536809f26bc589404b95262c4a023cabf16250026314805880072c1400780471612000400483d1161e2a6458184eb100e08ac58583e500ca2334418800316162c24403855f14aa2c3c46686930d3e218419783750422222c4498a22808f000c585804b1612003c58188d1162201bc2ae800100120f941e88b0f00ca2a6446683cb07b201541158b0d04620fc42db855f09e6218429683750526013c0b482b3007a0b1c02388ff02460e6c580825b0b1601b423d8477061e143a037c00f16062c1c04640098012003c5818b0701190026001804b1612003c5818b0b161a015403b83f10012013c16b82d100de2344588800104621ab403c8b090fd501e62c6825f101608dc01e84210622216c04c877080ef003c581826a80df012c28d851f0e41015605f80008097292458240038006003c58240039612000c5888b0d009601bc580404b8002012c58380551609000e581804b160e202c0018282809700040258b110afe2c1458682d5016612ec587407585b60b8a025c04b14922c12030c0610735012e0008b0d05aa15fc0598b0f161201bc5858415126a1e7c396853100d62c0c5828b0116121fa43cb804a80df000416a84150afe019c262831b0e5901b6431842080cf2924582406195720b1a02fc71907b6166a02dc6b30e26089a02cc92112f60bba02bcb030e9e03e4164400f801e000202ac287033a2c0a007c00f161100a64a8802880a72c042e4833280a3285c3a4404396162c240078042809f107c107404d882e29fc651404b960215fc0d58049947e00e2016c57909ce0fda014c0290f0e00b402440478d021874023404981be0852023c25f11fd01164c98b02806700cc718401f84ba280c00f4043960624b4084401f8a2e1d5400f40418a2e007e15c8b111e2e0d9400f4039960217243a78743007100fe27c889e807b05a41d1403980722c0201dc991030100e62e4859e801709dc00540378756002a01ac7250a5d00ce2b58346803f254409a801e80632c3c17082cf022d007e00f802703e500b6795802c80373a6400d401180222c22017c41704e20cb2016cf3109a900a679780e2804f3cbc14540259e6e039200fcf370209006e0ff811e803315fc0ec4015919224c2009c587162500060008b0c802315fc0a2400180022c1400881a916110046008801f0026368c7188c8d070200646b083890556081410385190a1a14842928529161600045828b09106e1fac30f896d002a15ec2ba857f0ee23cdc00d898d10ca29fc2fa864d0b1a35e432a8ec304be059c1f88b110c8e2b2c012877105ee00cc0db40259a4e0a4412989db077600941f88771004e23a41e38373009a07e4228847b0b1604a425f40259d060e4c01283c904fe0a4c0938103065600b403e8e3b0cae27ac146401b80022c2400f80110032081c1028b0b002615fc58288370fd62c0c12b801b05ce120c0cc80d313d9009658883f1040a081c356804d00ba043c08580b5043e08d423e81290841006e5818b1100be06da00cc01f160a2c1c2da8b09131a2c0c0308001161620dc3f5801900360cec10482330191006e7188011003e004c5848b05160e26345818c8d070234a41098b0b00320b5c16883fd1c76142c08083c31b4604ec00087eb0b6a15fc0b285b312da01bc6bb81eb1ac226d44a5846913d605341dd85130cb63b0c1108f3707e2328c28c850d0a4214a45888481047604b47468e8f1a2a3a0c2e187ca80332c2c00f800116122c143f588370022004c583898d074a16d42bf81650b6608841f887fd1606018428685210a4a2b2c00c82e7067603744f486f70b1a130411989f5152205742798a59095e182c05a804b063a2ae446d80410f36027405680a306810066584801f00022c143f580110026))) (q (ReplayFast.packedGroup 6 0xa4c01b80ed00122c0a01bc01d09560212016cb0f059e07f43848857108e02ec2cc84550b760fe40a34029802a1bbc0004027961e0b3c58580a5016607f45da896b12ca02ec2cc885707f216ec31a8ac90799008e003807f161e102c006857f1612110c55580590122064c0518b010136014c04c80b7015a1b3a00ec3f10305002640880088037003c582401594922c12006c00d001e2c12006c57f002a2c4420a8b05161a0c241f38b0916060b54585800d161e001c00084c50072026c00d8b0516062c242bf8015162210545868309098a026c1f3803916022c2c0068b0f000e186c041401b803602fc1f880bb03550056205801480132c04036800913020d9a00acb0d002a0b540068b0f0afe2c240358b0516162c241898b0300021bbc00e82090f6e0084580401d961203ec1738b031022001c2e6805b0bc22c04581840b14b6064c1aa835700020f840b9801d03c5005616a800d161e001c002857f16120004118801b017e0fc4016806707d21bbc0e483d900d608040378b03163a206400a401b87e2000405f82d5000e08145828a490dde10dc0e440158246008c0fc805d02ae0b8a006c07f000f001c581800f1609001e5828b07002a0004524857f161a0b54276802700362c2c05d800d159a2c4401b835506ae024458486ed082a138c014880b000e00e405a884710821bcc353401587e22c32006cb0d07e22c340068b090afe006c0148b05082a138c00a8a4905aa0004276835706aa001a00ac2d516162c0451f83f1160e202c58080c504421bb45858015017600f2006cb0514922c243768b0b0052006c58682d50afe00041f884ed017e024405d8041161215fc58682d500362c14524800116222c1c0068b0b07e202fc05d835f0df2057c376880b00420824057817b089a1acc078805080832c0451f803d8072057c26c403b960e1bb40214037882a15fc1f38a3f0612064c580402981562c3200dcb0d01562c3a006c00f16090016586800d0a922c3c0308b0900020b545858005160a2c0c04d8b010aa2013c2bf80bf0dde0fc404880bb016628fc01c4005801a15245878b050a8a15042a8840b00c22c0c2bf8b0900020b54585804f000a131405f86ef07e20b6c01083e901220d5c1aa81930a2208240ac80a5000e0804184840d09e6139c40c8b1d162205cc12582e70036008c03185d90eb21e4c0de402387362784089401b9606204402285cc801b00ec205804f00360034010c00100ea1bba006c4c513f20564006401d840a262200dc03b081601845818b09009e000416a8005160201dc02b86ef07e202441ab8355008201dc02b806116062c242e7801b1016296c13e401b8b9e0184580807700ae2c0c00d8a5b08b1006e01d8f05009e3b0c74c801d0046093c0558e831b4601846938b011a2617c432e80371c620aac12989db0776097428b807700ae03bc01085cf01563a0c0278e31160201dc58580611a2617c432e8b030ad23a646938ec3000a008c6d1801b00522c0c584881105921e4c30d4029994628f41728e470f15008601082b90eaa280c7238922804300ec782801d0042262c09a85cf0002013c377835507e201dc02b840b00c22c0c584802914b63c5414e855d08fe242c02a81730436087c35683e1102200f2020cb07101601045848b03160e202c52d827c80832c44271829d08fe06b4237817309be1e4c493862b0832109c038804080ef02ac587405780c60b541f88ab900f2031a01dc07701220d2c01d80a3160900ee000857f161a0b54585807706ae0d54030834b161e21341f880bf017601ec02781c90122001401d805680bf04f402f405783fa00042bf8b0b07e20b5405f80bb109a2c2451b80f900ae078c10480c11609015e585884d04b22c0c58085d50f26172402b87f30fca16ac40988bb04ce22fc05c89250a5901ee58683f116160b545848b1109c60a7451b8ab90646109c0318335016216a42378a1d063100ee03b834b00762c3a03cc09f01520c8201dc03b1609017e083805e80ef2c34000804f0ddd01b62ef81e080c3003c582404f94922c1201ec05d10a100d6281841a8007000c58240259e0a0092001c00f1606000c40587eb0b19000e0278001009a2c4458380351d06000c782809c800701840278a49001e38c46d1803d0556349c651841704a6276c1dd8d79009a3c5c5888ec30ada3a64438825d0a2e000a01aca4900962c32001c365000635844a8871f0069013e0098891160a0e7c17a804f034d00fe007803f16050186582800f1606257a026c04d1606003c582404d961615844d389a5160a069a025c34b066e081403c4047801e2c1201ec00f1a4e158a012c365004900ce58485a31615007e18f8096803726a42c289aa80272c140078b0300262c1c2ce401380262c3c1a58b0b00362c140078b03070a2c3452485490002021c3c48209040a01dc5888561134a069a00dcb05161a004c587834b00020f4452480bf0e41004e582804d1b46023c6b0891313b6391c04a801b1d86004c58280931e0a008c00e824f01de2c2c0078b0301163a1474c801f01fd006e5828a488027004c5828a7e80272c14000800f16062c2400987eb0b1a202c58382311619004e0098b05001e2c0c2ce4013960e35e458282430066368c0478d61001e328c20b891313b609cc5858b091606000458780130686) (q (ReplayFast.packedGroup 5 0x3600180168017000c04440098006072a003c003073d001642e800380062c1c0238b030b39000e72380051612013458880071e0a3c5c7188b0d00ce3b0c00180131b46191c5828d61011e002c07982ab0c7a0024281800d13b6248c0088005009a2c34588806700960002008ce83140600d428b802505723a643aa400d801e349c0098913005e328c1018033045100260008b0d04622c140078b0312bd001e0038b03001e2c12003c005000e03340044007800e00140088a5514be2c24585804d162200342ae8b07161a019c00080bf14562c140098065155608ac00f803e800f00140088a5514be2c24585804d162200342ae8b0710161594009884d146e2c340338b7f06d608842c6801501a618c409f85db030e0fc45828065000e1ecc053891c802b2c2c002804d162200342ae8b07007e2c12008cb09000a2c2c0268b11001a1574583880b0aca004c4268a37161a019c000801500362dfc5128011027618c4467836b02f204fc1a181c90f3e1f3407c83ee80370054584800516160134588800d0aba2c1c40585650026213451b8b0d00ce000405f83f111ea006c5828aab0e1624b405686b313ad006e585843d01f204ec05d4015800a2c2c0088005003600545848b0b009a2c44006855d160e202c51b8b0d00ce000400e8b7f0506289409f813b153a07244dc8546803b00140098b0916160134588800d0aba2c1c2b2880b0c6205e44268a37161a019c00080bf07e223d4582800f155617cc02f80ac803700540028b0b146e289c586800116120014033804d162200342ae813b039200ec5824015800a2c2c00988cf002328dc2af899d14690036002804d16222c14006808100210036582809c8013004c585896d019e0582003c13b01ee02f41e04005961a00040028091160a29243774005960a001c0048b110aba105400680050afe000400a805900aa0d5c1aa8193040a07a40618b010056191c370801c802b001c03f801b0aa2003c5818b0b002a02cc0108a49001a00040c986ee80430124580401b801e2c0c0048b1109c6001c2ae841505aa00342bf8b090136064c0ca807d053e09e200acb0f05aa000452488bd03910026004802306962c3c00a82d5000222f40e44009804e008400d8b0316122c1404d840b00460d2c5878091001200340598b9f095600c2013c02116022c14585801b160628fc01c4023800200543774021802a000400681930ddd002600a800d00e60084014801b16062c04006815d160a2c2c58487e902aa1d343a882fd0136008c003807f161e102c03982d5000a15fc000809106aa0b8c061802b004e15445cf8aa9154600b41f880bb016a) (ReplayFast.packedGroup 2 0x2c345848001160a29fa000c00104be206a000c00100222c1405f88ff000a002c001400580ce0004008800f16061fac1188b0f00260f4403482d5126a160400280190caa19640048b110b9e100c0fc86ff0019000e0038003014100460088b03001e2c12008c08d160d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000804000000404002000000000000020084010000410000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000804000000404002000000000000020084010000410000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000804000000404002000000000000020084010000410000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 58, 76, 86, 91, 101, 157, 170, 178, 206, 215, 235, 250] 0x400080000804000000404002000000000000020084010000410000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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

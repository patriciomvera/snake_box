import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1478de)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x640a813024043084))) (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x151872)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1a432825) (leaf 0x1b235c2c857))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1be33c4784f)) (.fork (leaf 0xea1942a835) (leaf 0x124898))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x15229c52889) (leaf 0x13a66d280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x161ebc576)) (leaf 0x1e62ec59893)) (.fork (leaf 0x1021842f851) (leaf 0xda19416825))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x1a224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c436851) (leaf 0x120890))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1422744c821) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x2b7)) (leaf 0x17e2bc4f83f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da39452865)) (.fork (leaf 0x1b62ec4d893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1b635c698c3)) (.fork (leaf 0x102a03) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x1da2c45688d) (leaf 0x145683286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 46 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 50 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(start h 3 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x15b6af292)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e27c4788b) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1b234464889)) (.fork (leaf 0xde1ac3382f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1e23a4728a9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x126645488))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1816fb2a8)) (leaf 0x1822f45a89d)) (.fork (leaf 0xde1a433827) (leaf 0x1de33c5788f))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1e639c728e3)) (.fork (leaf 0x1b627c4e89b) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762b45582b) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1696cb594)) (leaf 0x1ea2d452895)) (.fork (leaf 0xe619431823) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1a632c61883)) (.fork (leaf 0xf61bc3686b) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1b23544a855)) (.fork (leaf 0x18624c41803) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x87)) (.fork (leaf 0x17e2c45782f) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 48 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 59 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 52 7 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x156ea6290)) (leaf 0x1622bc56831)) (.fork (leaf 0x1b21642b855) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0xf25dd256)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ce33c63847)) (.fork (leaf 0x10316d) (leaf 0x11d80a))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1be27c4b81f) (leaf 0x12363f272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x17a6ed2a4)) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ca1b432825) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1722644a889) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1a233c668c9)) (.fork (leaf 0xf21dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1d22e454889) (leaf 0x141852)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1656c3584)) (leaf 0x17a2e45a8a5)) (.fork (leaf 0xe619c32863) (leaf 0xda1ac1682b))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1f637c6d89b)) (.fork (leaf 0x12e25449883) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3446688d)) (.fork (leaf 0x1e61cc31853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x104147) (leaf 0x114a27)) (.fork (leaf 0x16629451883) (leaf 0x13e84c))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x202304588a1)) (.fork (leaf 0x1d21a433829) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ba2844e895) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e636c69853)) (.fork (leaf 0x2022043f879) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x2023fc78881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148689288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 47 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 53 0 1 (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 57 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 51 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x15eeb6294)) (leaf 0x1e22c456831)) (.fork (leaf 0xfe17c2b84f) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1b235c4c859)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b63346588b)) (.fork (leaf 0xde19c2782f) (leaf 0x11f88e))) (.fork (.fork (leaf 0x102145) (leaf 0x1e23b4728ad)) (.fork (leaf 0x14227c4c821) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x188f0a2ac)) (leaf 0x1822fc5d89f)) (.fork (leaf 0x1ce1bc33827) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62744d81b) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748d9)) (.fork (leaf 0x1622b45582d) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x16f6d729e)) (leaf 0x1722d44c839)) (.fork (leaf 0xe61ac31823) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1be3446784f)) (.fork (leaf 0xea1cc32835) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc698b3)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3184b) (leaf 0xb5563234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x14227c4d897) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x6d05a)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 49 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 61 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(inc h 54 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1546a128e)) (leaf 0x1622bc568a9)) (.fork (leaf 0xc21642b855) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee35c69897)) (.fork (leaf 0x19a2b44888d) (leaf 0xf05d9256)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ce33c638c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1d239c728c9)) (.fork (leaf 0x1be27c4b88f) (leaf 0x12163b272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1776e72a2)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x1ca1a432845) (leaf 0xea1cc32863))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13225c4a889) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1722a452889) (leaf 0x13b66f280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x14c8e8)) (leaf 0x16a2cc52895)) (.fork (leaf 0x1021842e821) (leaf 0xde19c17827))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1f63746d89b)) (.fork (leaf 0x16228448889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844e821) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2bf)) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219c32829) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1ba2744d895) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021f43685d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x110a1f)) (.fork (leaf 0x15a2944682d) (leaf 0x146685286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 46 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 56 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(start h 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15deb4294)) (leaf 0x1822c456891)) (.fork (leaf 0xfa1742a81d) (leaf 0x7e0dc0f817))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e334658c3)) (.fork (leaf 0xde1ac2782f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1f23a472869)) (.fork (leaf 0x1c22844f89d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1857032aa)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ce19c31827) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1762744d88b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1e234466891)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x3543a85d0ac1562884502a) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x16c6d129c)) (leaf 0x1822e45a899)) (.fork (leaf 0x1c61ac33863) (leaf 0x1722d41c835))) (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa2744a893) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233c6388f)) (.fork (leaf 0xfa1d439865) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x15a2a452825) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ca324628c3)) (.fork (leaf 0xf61bc35863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1d239c53867)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19224444809) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x5702e)) (.fork (leaf 0x17e2bc558a7) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(inc h 49 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 60 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(low h 85 [86, 81, 93, 69, 117, 21] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(inc h 53 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [85, 83, 95] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1498e2)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4888f) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1d232463889)) (.fork (leaf 0xe21bc3582f) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23a473869)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x125643274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x17def42a6)) (leaf 0x17a2ec5689d)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22e44c889) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1dc39837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13de744e6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1686c929a)) (leaf 0x17a2d452835)) (.fork (leaf 0xd619431843) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1a631461883)) (.fork (leaf 0x1d21a432829) (leaf 0x1d239c728e3))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de3a4738c7)) (.fork (leaf 0x17a2744a88d) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3646a895)) (.fork (leaf 0x12622c41803) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x2023c460881)) (.fork (leaf 0x17e2c4578a7) (leaf 0x14968b288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(inc h 58 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 52 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 78 [74, 70, 94] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x160eba296)) (leaf 0x1762d459833)) (.fork (leaf 0x1be17c2b81f) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x11718f) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1a2334658c5)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844f821) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x18c7112ae)) (leaf 0x17e2ec5783f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ca38c62865)) (.fork (leaf 0x1b627c4d88b) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1b635469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x15a2ac4682d) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1508f0)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1ca1d432863) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x10e195) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21d432835) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ca354668c5)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1be2844f897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19623c45883) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x79072)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 50 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 62 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15369f28e)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4b857)) (.fork (leaf 0x15a2744888d) (leaf 0x12b826)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe21b43582d) (leaf 0xba56d236))) (.fork (.fork (leaf 0x17e0fc1b81f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1be27c4d81f) (leaf 0x139842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x176ee62a2)) (leaf 0x1762cc5583b)) (.fork (leaf 0xea1a432825) (leaf 0xd219c32863))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1ea1d432835) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a453889) (leaf 0x13ae6e280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1626bd578)) (leaf 0x1722d459895)) (.fork (leaf 0x1021842e859) (leaf 0xea1941a825))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1f63746d8d3)) (.fork (leaf 0x16224446889) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1da3346588d)) (.fork (leaf 0xee1d439863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844e891) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x2bb)) (leaf 0x1161bf)) (.fork (leaf 0xf21a433865) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ca31452865)) (.fork (leaf 0x1422744d895) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1b635c69893)) (.fork (leaf 0x1021f43a86d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1f636c5d87b)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84286)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 46 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 95] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 56 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 50 7 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(start h 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x14a8e4)) (leaf 0x1e22c4568a9)) (.fork (leaf 0x1b21642a849) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1c23646b899)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1d236464889)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14227c4e891) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x15587a)) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0x1ce394718a3)) (.fork (leaf 0x1762744d893) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762bc5588b) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x14e8ec)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd619c31843) (leaf 0xee1cc1b833))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1aa2644a893) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1be344678c7)) (.fork (leaf 0xf21d439855) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1f63d479873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x19a324628c3)) (.fork (leaf 0xda1ac3184b) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1d239c638a7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1aa3144a855)) (.fork (leaf 0x13224444809) (leaf 0x129822))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x4f01e)) (.fork (leaf 0x1622bc4782f) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(pinD h 60 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 53 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x157ea8290)) (leaf 0x1e22c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x19222424809))) (.fork (.fork (leaf 0x104131) (leaf 0x1ee35c4b857)) (.fork (leaf 0x15e2444788b) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1a232463889)) (.fork (leaf 0xe21bc35867) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13a8c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x153876)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1141df)) (.fork (leaf 0x1722844c889) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e2344678cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b4558a3) (leaf 0x13d673282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x165ec4586)) (leaf 0x1722d44a835)) (.fork (leaf 0xce19431823) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f636c6989b)) (.fork (leaf 0x16625449883) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1da3746688d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xce595242))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023c4778ed)) (.fork (leaf 0x1c62ac51883) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x18e31461883)) (.fork (leaf 0x1d21e434865) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1de3a4738e3)) (.fork (leaf 0x17a2844e81d) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f841) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x2023f478881)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x148e8a288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 47 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(bitC h 23 0 1 (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 51 7 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x14b866)) (leaf 0x1762d459893)) (.fork (leaf 0x1be17c2b84f) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1c23646a899)) (.fork (leaf 0x11318f) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1b633c6588b)) (.fork (leaf 0x1de1bc3382f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x105145) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1578fe)) (leaf 0x17e2ec5789f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1da39471865)) (.fork (leaf 0x1b627c4d893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1b6354698c3)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1fa3ec798db)) (.fork (leaf 0x15a2ac5282d) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1706d929e)) (leaf 0x17e2f45d83b)) (.fork (leaf 0xda1a432863) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1aa2744a815) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1de3446784f)) (.fork (leaf 0xea1cc2a835) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc59873)) (.fork (leaf 0x1161a5) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x19a32462845)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xb6565234))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ce31c53867)) (.fork (leaf 0x17e2844f89b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623445883) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x73066)) (.fork (leaf 0x15e29c4782f) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 54 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1488e0)) (leaf 0x1622bc56891)) (.fork (leaf 0xf21642b855) (leaf 0x18620c21803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ae34c4b857)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1b43582d) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1d239c72869)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12263d272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x152874)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1ca1d436865) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1be35c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf21dc39867) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1722c454889) (leaf 0x13be70280)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x164ec2582)) (leaf 0x16a2cc52835)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1da374688cd)) (.fork (leaf 0xee1cc31853) (leaf 0x121812))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de33c5786f)) (.fork (leaf 0x14e29451883) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023045f8a1)) (.fork (leaf 0x1d21c434867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1422744a88d) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e636c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x2023fc7d8df)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x144858)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 57 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 51 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x15e6b5294)) (leaf 0x1e22c456891)) (.fork (leaf 0xc217c2b84f) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23646b899)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x19e3346588b)) (.fork (leaf 0x1de1bc3582f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x1d239454869)) (.fork (leaf 0x1822844f899) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1568fc)) (leaf 0x17a2b44e83d)) (.fork (leaf 0xde19c23827) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1e639471863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1a233448851)) (.fork (leaf 0x1021e43a839) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x2023e47b8d9)) (.fork (leaf 0x10d1ab) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x14f86e)) (leaf 0x1722d454839)) (.fork (leaf 0xe619c31823) (leaf 0xea1942a845))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1de37c688cf)) (.fork (leaf 0xfa1d439835) (leaf 0x123896))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3182b) (leaf 0xb4561234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ce38c63867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x6704e)) (.fork (leaf 0x17e2bc5588f) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 49 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(bitC h 20 1 0 (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x15a6ad292)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e2bc4888f) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b232462889)) (.fork (leaf 0xfe1bc35867) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c54869)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x154878)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x202384688a1)) (.fork (leaf 0x13e2744d88b) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1a233c48851)) (.fork (leaf 0xee1cc33837) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b4558a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x168eca592)) (leaf 0x17a2d44a835)) (.fork (leaf 0x1c61ac32863) (leaf 0x720dc1a833))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a625c49883) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122894))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4748d1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x19631c61883)) (.fork (leaf 0x104169) (leaf 0x1ee3cc738e3))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3a473867)) (.fork (leaf 0x17a2744a81d) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3646a895)) (.fork (leaf 0x18622c41803) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x85)) (.fork (leaf 0x17e2c45788f) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 48 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 52 6 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1616bb574)) (leaf 0x1e62d459893)) (.fork (leaf 0x1be17c2781f) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1f23646a899)) (.fork (leaf 0x14224447889) (leaf 0xfc5f125c)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1a23346588d)) (.fork (leaf 0x1021c437831) (leaf 0xc8589310))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2b3)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1da3a4728c5)) (.fork (leaf 0x17627c4d81b) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1e6354698c3)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x109153) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1622b45282d) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1736df2a0)) (leaf 0x1f62fc5d8b3)) (.fork (leaf 0xea1b434865) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1de33c6588f)) (.fork (leaf 0xfa1d432835) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ca33462845)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xb8569236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1be2844f88f) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b235c63897)) (.fork (leaf 0x19a2444688b) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x610a212422843084)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(prev h 50 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(start h 1 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 55 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x152e9e28e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0x3f07c0f01c030040))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3646b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21b435865) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x17e27c4d81f) (leaf 0x11fe38270))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1518f2)) (leaf 0x1f62ec598ab)) (.fork (leaf 0x1ca1b434865) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ea1d432855) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1622a453889) (leaf 0x13a66d4d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1626bd296)) (leaf 0x17a2e45a8b3)) (.fork (leaf 0x1021842f821) (leaf 0x15a29416825))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1f637c6e8db)) (.fork (leaf 0x14224446889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1da374668cb)) (.fork (leaf 0x1021c436831) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e891) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x2b9)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xe21a433865) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea39462865)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x104a07) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1da2c45682d) (leaf 0x145683504)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 46 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 56 1 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 50 7 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(start h 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14a864)) (leaf 0x1822c4568a9)) (.fork (leaf 0xc21642a819) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d234464889)) (.fork (leaf 0x1de1bc35867) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1e23a472869)) (.fork (leaf 0x14227c4e899) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x181efc2a8)) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1a433827) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e2744d81b) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1a233464851)) (.fork (leaf 0xfe1dc33837) (leaf 0x12681c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x14e86c)) (leaf 0x16a2944a835)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1b833))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16a2644a893) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21d439865) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xde1b43582b) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee3a473867)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1ba3544a855)) (.fork (leaf 0x18628c41803) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x1de2c45788f) (leaf 0x1458da)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(inc h 59 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1576a7290)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b849) (leaf 0x15222414809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1be35c4b857)) (.fork (leaf 0x11518d) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x19231c62889)) (.fork (leaf 0x10616d) (leaf 0x11d88a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1e23a473869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13a844))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x17aeee2a4)) (leaf 0x1822f45d89d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0x1b22644a889) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c2344678cd)) (.fork (leaf 0xf21dc33857) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1418d2)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x165ec4298)) (leaf 0x1ea2e45a895)) (.fork (leaf 0xce19431843) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f636c698cb)) (.fork (leaf 0x13625449883) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3346288d)) (.fork (leaf 0x1e61cc31833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1181ef)) (.fork (leaf 0x1c629451883) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x1d21c434865) (leaf 0x1b235c6a8d3))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1422744681d) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f861) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148689510)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 47 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 57 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 51 7 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x15eeb656a)) (leaf 0x1762d4598a3)) (.fork (leaf 0xbe15c2781f) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x11018f) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc658523e))) (.fork (.fork (leaf 0x103145) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844f891) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15787e)) (leaf 0x1822fc5789f)) (.fork (leaf 0x1ce19c23827) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1d239471865)) (.fork (leaf 0x17627c4d893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x17a2b4558a5) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x16fed829e)) (leaf 0x1f62fc5e8bb)) (.fork (leaf 0x1c61cc35863) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ba3546685d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1de3446788f)) (.fork (leaf 0x1ea1d439865) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1f63cc69873)) (.fork (leaf 0x10e1a5) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee39c63867)) (.fork (leaf 0x14227c4d88f) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623445883) (leaf 0x12a824))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x72064)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 49 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 54 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(bitC h 17 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x148860)) (leaf 0x1822c4578ad)) (.fork (leaf 0xb215c2a849) (leaf 0x14620c11803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee35c69857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf0dda256)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1da1b435865) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x1d239c728a9)) (.fork (leaf 0x13e25c4781f) (leaf 0x121e3c272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1776e75cc)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0xea1b432845) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1422644b889) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x10a175) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22a452889) (leaf 0x13b66f4dc)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x164ec2298)) (leaf 0x1ea2d4598a5)) (.fork (leaf 0x1021842c821) (leaf 0xee19c1b827))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439853) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844e821) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x63e)) (leaf 0x2023045f8b1)) (.fork (leaf 0x1d21a433865) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744d81d) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e635c69893)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x146685508)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 47 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(prev h 56 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 51 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(finish h)⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x15deb4566)) (leaf 0x1822c456831)) (.fork (leaf 0x1ba1742a81d) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1b235c64859)) (.fork (leaf 0x19e2bc4780f) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b633c668cb)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x2883103205409812022804) (leaf 0x1d239464869)) (.fork (leaf 0x14227c4e821) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15687c)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1e6394718a3)) (.fork (leaf 0x1b62744d88b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1e234466851)) (.fork (leaf 0x106a0b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3543a8570ac1562884502a) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x16ced229c)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0xe619c31843) (leaf 0x20230440841))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1aa2d44a893) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233c6384f)) (.fork (leaf 0xfa1d439855) (leaf 0x123816))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1aa334628c3)) (.fork (leaf 0xde1ac3184b) (leaf 0x11a804))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1de39c71867)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15226444809) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x5d03a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(prev h 49 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(low h 34 [36, 38, 42, 50, 2, 98] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 85 [86, 87, 81, 69, 117, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 53 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x159eac292)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x7e0bc0f80f))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1a232462889)) (.fork (leaf 0xe21bc3384f) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c64869)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e6f52a6)) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1da3345688d))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13e2744d893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1a233c64851)) (.fork (leaf 0xee1cc33857) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3545a875)) (.fork (leaf 0x15e2b45582b) (leaf 0x13e675282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x168eca29a)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xd619431823) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1c23746d8d5)) (.fork (leaf 0x16625c49883) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x122814))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023c4768b1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1c631461883)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0x1ea3cc728e3))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2544681d) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1b235462895)) (.fork (leaf 0x14622c41803) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x5)) (.fork (leaf 0x1622bc5388f) (leaf 0x14968b514)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 48 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 58 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 52 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1616bb296)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xfe17c2781f) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1b235464859)) (.fork (leaf 0x12223c46889) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1da344668cb)) (.fork (leaf 0x1021c43786d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844f821) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x18ff1862e)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1b635469853)) (.fork (leaf 0x1f61ec3986b) (leaf 0x12789e))) (.fork (.fork (leaf 0x2a43483905a0a814c21012) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17a2c4568a5) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x172ede2a0)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1ca19431825) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1c237c6d89f)) (.fork (leaf 0x115195) (leaf 0x106605408)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa33462845)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x17e2844f88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1be3646b857)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2102202402803004)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 50 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 63 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 61 [57, 53, 125] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 45, 33, 57, 9, 105] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 55 5 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(prev h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x153ea028e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ae34c63897)) (.fork (leaf 0x19a2744888d) (leaf 0x12b8a6)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ae33c638c3)) (.fork (leaf 0xfa1b435865) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1f23a4738e5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1398c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x176ee65ca)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x1ca1d434865) (leaf 0xda1ac32863))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1be36c6789f)) (.fork (leaf 0x10d197) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ea1d42a835) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1622a452889) (leaf 0x13ae6e4da)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14c868)) (leaf 0x17a2d4598a5)) (.fork (leaf 0x1021842e851) (leaf 0x7e0dc17827))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1f63746d8cb)) (.fork (leaf 0x1a224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ba344668c5)) (.fork (leaf 0xea1cc31853) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227448821) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2bd)) (leaf 0x118a2f)) (.fork (leaf 0xd219c32849) (leaf 0x1be35c678c7))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17a2744d895) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1b635c69853)) (.fork (leaf 0x1021f43a83d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x10ea1b)) (.fork (leaf 0x17a2b45282d) (leaf 0x145e84506)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 46 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 56 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(start h 6 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x15d6b3294)) (leaf 0x1622b454831)) (.fork (leaf 0xc21742a81d) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1c23646b859)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1822844f89d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x184f022aa)) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ea3545a895))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1ce39471863)) (.fork (leaf 0x1b62744d893) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c234466851)) (.fork (leaf 0xee19c2b837) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1762bc5582b) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x16bed029c)) (leaf 0x1822e45a8a9)) (.fork (leaf 0xd619c31823) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16a2744a893) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de344678c7)) (.fork (leaf 0xf21d439835) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1aa324628c3)) (.fork (leaf 0xda1ac2582b) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1d239c63867)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ea3544a855)) (.fork (leaf 0x15224444809) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x5602c)) (.fork (leaf 0x1de2c45782f) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 49 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 60 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 53 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 53 [54, 37, 21] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x149862)) (leaf 0x1622bc54831)) (.fork (leaf 0x1b21842c857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b232463889)) (.fork (leaf 0xe21bc3584f) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x124e42274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1538f6)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x390360680ca18822024) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x116a2b)) (.fork (leaf 0x1b22844c889) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1dc39857) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762bc568ab) (leaf 0x13de74282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x14d8ea)) (leaf 0x17a2d452895)) (.fork (leaf 0xe61ac32863) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f636c6589b)) (.fork (leaf 0x1a625449883) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xced96242))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023c4778d1)) (.fork (leaf 0x1c62cc51883) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x19631461883)) (.fork (leaf 0x1d21a432849) (leaf 0x1f63cc6d8d3))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1ea35469895)) (.fork (leaf 0x2022043c871) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023e478881)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148e8a512)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 58 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x14b8e6)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xfe17c2b81f) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1c23646a859)) (.fork (leaf 0x11518f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1b633c6584b)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da394668ad)) (.fork (leaf 0x14227c48821) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x18bf102ae)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17627c4d88b) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x17a2b45582d) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x150870)) (leaf 0x1f62f45d8b3)) (.fork (leaf 0xd219431825) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ea1d439835) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e634c59873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14227c4b88f) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c69897)) (.fork (leaf 0x13623c45883) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x7506a)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 62 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1566a5290)) (leaf 0x1e22c4578ad)) (.fork (leaf 0xb215c2a819) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ce35c678c7)) (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17e27c4b81f) (leaf 0x122e3e272))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1528f4)) (leaf 0x1822f45d8b5)) (.fork (leaf 0xda19422825) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1422644a889) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf21dc39857) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1d22c454889) (leaf 0x13be704de)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1656c3298)) (leaf 0x16a2cc4a835)) (.fork (leaf 0xd619c32863) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba3446688d)) (.fork (leaf 0x1e61dc39863) (leaf 0x121892))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x15629451883) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d21a433849) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x17a2844e895) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e636c69893)) (.fork (leaf 0x2022043f87d) (leaf 0x128820))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1448d8)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 47 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 51 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x15e6b5568)) (leaf 0x1622b448831)) (.fork (leaf 0xc217c2b81f) (leaf 0xee15c1b817))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23646b859)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x12e82c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1b6334658c3)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c22844f899) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1887092ac)) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1ce1bc33847) (leaf 0x1f636c5d89b))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1762744d81b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8e9)) (.fork (leaf 0x10f1ab) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x14f8ee)) (leaf 0x1f22e45a899)) (.fork (leaf 0xe61ac31843) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1c23746689d)) (.fork (leaf 0x1aa2744c895) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1be3446788f)) (.fork (leaf 0xea1cc32855) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x10114b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ca2b452825) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac2582b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1ce38c53867)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1922a444809) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x6a054)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 49 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 61 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(bitC h 20 1 1 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x15aeae292)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b235c6a899)) (.fork (leaf 0x15e27c4788b) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1d232462889)) (.fork (leaf 0xde1ac3384f) (leaf 0x11e80c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1548f8)) (leaf 0x1822f45a8ad)) (.fork (leaf 0xde1a433847) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1c2344668c9)) (.fork (leaf 0xee1cc2b837) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1696cb29a)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xe619431843) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23746d89d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd212422809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1a631c61883)) (.fork (leaf 0xde1b435863) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x17a2744681d) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ea3646a855)) (.fork (leaf 0x14624c41803) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x7)) (.fork (leaf 0x1de2fc588af) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 48 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 52 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x161ebc296)) (leaf 0x1e62ec598a3)) (.fork (leaf 0x10aa13) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23646a859)) (.fork (leaf 0x16224447889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1da334658c5)) (.fork (leaf 0x1021c436869) (leaf 0x120810))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3345686d)) (.fork (leaf 0x1c22844e899) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2b5)) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1d239462865)) (.fork (leaf 0x1b627c4d81b) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1e635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x17a2c45682d) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x173ee02a0)) (leaf 0x1f62fc5d8ab)) (.fork (leaf 0xda1a432845) (leaf 0x1b23542c855))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de37c6784f)) (.fork (leaf 0xfa1d42a835) (leaf 0x124818))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ce324638c3)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1be2844f81f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2402803004003004)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(inc h 50 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(conC h 4 (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(start h 2 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 55 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x55e0ab876f17e50b161628bea861b2fc4185cbe314d21ab43724309889e13ea183cbe902d214840e3430582f620ec3af875886072fac168822505810bfe10b82c485fb103c205817285731e5415c41ef83de2fa217dc89f114e301217cccd716f10bce5578ab102e10bbe228856085db1ba45f142dd94360b72173c2a313de0b7650f817485af1bb45f142b98efa2ac43ac42b797d2201465a87fe856b118c5fa845708e62fcc5cc82b391ee0ac65848aca85570edc1da816e854b11745568bf285472fbc4f5813513dd0a461d883af02dd0a0e85d90ca83af075c788427b83ae3c3a13bc1d71e1909ce0eb8f0a84e3075c78441ad835a387a136c1ad1c3909ae0d68e1a84d306b470c4251835a385a0b6c16d1c21093e0b68e0e849b05b4706424982da382a122c16d1c1106e60dc8df0848706e46f74241837237b211fc1b91bd508f60dc8de88477002c6f0423783aa362211ac1d51b0d089e0ea8d84842b07546c14213837e35ea108c0e91ac908360748d628397072c6a9420b839635420e6c1cd1a8907660e68d42837734d40ec81bb1a4d08260ec8d2283ff2f743b841fb8ef6200a0f6cbed0a3e0d241c441eb90121d943e941e98e661cd460241e797e623cc5848acc83cb23cc584892680d301a40b741e382f219ac4dc865e83c33c9c79481df86962fb20ebcf0500023c1a0e9c9a5135230120e3c1eb17d107160bc89b713a22fbc0448080837b356c6ae80978cea025c5f741b99bca05ec6f3416d9c0a381c0b5c16b0efe05b45fa416b82d62fa20d8cdf3188637d20d7ce211c4606560ca81a317ce1e6c5f441ad9c2605fc70a40eb9ba2373c6d18c3b1b49002e0058dcb1b71002e0ef80eb03aa362c0df8d7d03a635a40e58d59036206bc0dc81bd038a06b400590c9218e33a2005c00b19ed06b60d68d04838b071468741bd837a34720dcc1b91a5906be0d78d3c8363071c6a540eb83aa06fc07481cb039a367c6d08d8f1b1235e46bd8d6d1aca354c6a281d7037606c46928d271a4234540758d1283af34d469881d683bf07540df80e91b6a36dc6d18da503b6366c6c48d7b1ac6356c6128d5c83b736946d18d8d186a363a0ecc1d91a2205dc68941d9836234520ebc70117c907566bf817d1b0106fe07481d31acd03a60ea81d7037e06ec0d88d371a7234c46928d271a4234540748d1283af07346a341d5839635520e9c1d3039a071c6a441d38396355a0e6cd3f000635020e5cd4d02f2353a0e3c1af037e34ea0d7c1b9035e34aa0dcc1bd0372346a0dec1c5037a34320e2c1c5038e431c8628ce6838f002c67a41c5835a340a0dfc1af037634a20d7c1b9035e34620dcc1bd0372342a0dec1bd037e43148618ce4837f002c67941bd835a34020ddc1af0362345a0d7c1b9035e34220dcc1b90376430c8608ce28377002c67841b9835a33fa0d8c1af1a0e06c40dc90bf217a337a0dcc00b19d906c60d68cfa835f06bc0d890c1217e33820d8c00b19dd06be67e81ad97be33e2005cbdb19d500260048c950015062e0048c930015061e0048c910015060e0048c8f001506060048c830015001e0048c6b001500160028c15000d05fe0028c13000d05f60028c11000d000e0028c0f000d00060008c0d000505ee0008c0b000505e60008c09000505de0008c07000505d65f08bdd180105ce5ef8bdb17fd05c65ee8be117f905be5ed8bdf17f505665e6800a829f2ec400541419536002a09ec925000d04ee4918006827324840034137923e001a09ac91d000d04ce48d8006825f24640034129922e001a091c915000d04864898006823f2374001411d91aa000a08dc791000d04663c78006822f1e2c00341158f0e001a089c783000d04463c08006821f1d5c001410d8ea2000a085c693000d04263478006820f1a3400341058d16001a081c689000d040632b800281ff195400140fd8ca2000a07dc64d000d03e6325800681ef192400340f58c8e001a079c643000d03c6320800681df18f400340ed8c76001a075c5f3000503a62f8800281cf001c2f7800481cb001c2f6800481c7001c2f5800481c3001c2f4800481bb001c2f3800481a3001c2f28004819f000c2f18000819b000c2f080008197000c2ee8000818b000c2ed80008187000c2ec8000818300242ea800a817f00242e9800a817700242e8800a817300242e7800a816f171400440b58b5a0022059c543001102c629f8008815f112c00440ad86c20012055c35f0009029e1ae800481470d4c00240a1863a000204ec31b0001026e18b800080ff0c54000407d8626000203dc311000101e6186800080ef0604002407582fa0012039c17b000901c60bc800480df05d4002406d82e60012035c16f000901a609e800080cf04d4000406581760012031c0b70009018605a800480bb02cc002405b8162001202cc0af0009015e056800480a702ac002405180fe0002026c07b0001012e03b8000808f01cc002403780da001201ac06b000900ce03480048063019c002402f80ca0012016c02d000100ae0158000805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1c9c39483c886f70094015803702222fa41bd8bf688230dec5fb43f983be0c3a1fbcbeb0f2e22321facbf708c60fc628f839487db27cc5f743eb96920f5a1f3c0ff021a05c21c2cbf10d4e273c52c437997ce20243ca875b0fa10d5e5df8bf0857b0af45f5411f89aa300a088c03d17ce00ec5f18037007e000c014802b004a009c0bb835705fe2fb41b28be506f231bc216843117e20e3c53486a10dce2fdc08487270e520e14295851702222ccc59e8bb9180a2fac0c382bf042e0ba41f382bc822329a404b8beb17ce0bfc18c811f057e085c0ab82e9057a0b4c601828d04ae04442bc83b306fa2fca1ebc3d717ed09be4cf826e87cf0b4c6014379804e2f94014803b17c600f45f382ff007e0de419143d789ea321c27c43af97ee147c1d7439589ea2fda0c1d077030641e217fc899115a0bfc5f5836398c60af21abc035005200945f68be906ae311c0f8852917ed0d5e1b18bf6865b3f342088fce8617411c8248b1b163a05d2137c729153d047601e8be700762f8c0148027023a2264456832d17d50476012811d17ca00ac014803d17ce09bc5fb8b3f09ee0a945f68037071a2cf4599830f06222fd40ef839516920c2c01d8be3063a00fc0018bf10d421b9c08487270e520f2457b8b010ef605d458a8bb9180909be015811d006e0094187831117ea077c1ca8bed071a2d24185802700762f8c18e8357007a2f9c01f8003005205dc5f283d717d60afc1378263057a22b45f88319061a1a84373815704ae0424088433791320cda088cbf517ce0f9c5f78669136e2e341798111026a0fa60ba88f113e50f9e2c0858717e62a843b38175078a0f764798ad087af2efc5f8432d85fe09bc15e430d863a19b408f8bf08617009c01d8be3063a00f45f3803f00520c34185832c86670ccc5fb43d59f3e3ed21e6d08d0b0a423a196cbeb17c609bc5f2832d05790f06805818120190efe84c834e861700ec01f803d17ce0c2c5f84111870204441c84395872a2fda1d8c10907a90e56012802b006e04745f4837b97da14a41c6435b93862fc21aac6c70d9e0e541d8435386b6428a1a7c35b21410d2e5838b0518090476184811d17ee16fc5e18bea861310d45f6411d86f62f940148027023a22d446082be823b00f45f3811d00562fdc0148b3f09f20dec1848bf516922cdc5f984f708ba2cf4599803b17c62f94054834b06aa00fc1d8834f0ef62fc435086e70e4e1ca41e48aff17720f321a7c03b17c62f94054837b06960ec41a7803d17ce04740158bf700522cfc27c830917ea2d2459b8bf309ee117459e8b3306aa0d4c01f8027000605dc1b28beb17e21a8437381090e4e1ca40ba83c91772301458a8b0115fe23fc3be83c102e2199c3348bef02ae0efc15f43d597e20f4635086e6879f1e543be8304879b2c5c60243c997462e7460243c197ce1f6c3f587d4823b2fdc1bd834b17ca0d4c01e803b006e00fc014802b004a009c001817702390e4657e8bf4823b2f8c08e8391116a0f221c8c0a906aa2f9c1d8831907221d6c3b287690ece1e5c5f98beb057e085c13182570b022fbc334817111d625644978bf0823b2f8c054835517da04741fb838f070a2fc429586a106ca0f041c383c502ea04241e343c991820afa1e3c3950e350f065f383c111821f643f482ff0f9d0f061a783b107810f1609b813b12ad0f065f387db0fd61f3a08fc667063504765f180a906aa2f9c1d98175021219b4337866117de0ee45f582bf11820ec418c83c102e2047408f89588783055c3b08bf3077f085c131858104ad0afe5f582bf18be0aea1dccbe311321a7c37343b38242048c4ab43558d921b441aa8395993a1c721bdc37b17ed0ca6194839486f70094015803707ee2fa41bd43b18d8e1b3c38d43af889e13d21cac8fd17e50e465f387cf022a1f321c0c38117cd0e1e5fa8af919ba2bf209ac10b02690d5636486d10e3504d609a8174822304445f3434b97ee0d545f2803d17ce00ec5f1803f0052009c1a5837917d60c8c45682bd04de0afa1c2cbed0a3e0e3a197c32f17c50e0e34d865e8703046408b87ca86fb1d9c0ba437b97da14a41c7437994d22fc21a5c30b17e10cbe197834b066e0c8a09ac1350272255a1b7c45717e50db6419875886cb2efc5f84135821604d21b1cbe90a5207ba1b0d047099641221afd08d0b06423a1aec21d0ac10d6e84e8187213d0d6649789cd11ca238a1abc03b17c6025c5f2803d17ce00fc0148027063a0d2c1918beb115a085c15e430d861a2f8a1a9c35306aa2fda1a7c34f17c90d565e185bf17d5044608881130f950d4e5f2803b17c6025c01e8be7007e00a40138bf114d20c2c1918beb115a085c15e4351997e22321a7c71519561c5a1a6d063167e4192191c32317c50d2e5f188990d3e1b9219cc6a70dc90cbe5348bf0861b0c741978899061907d60fa8be8866f2fac456822505790cce59b8b3f17e6115c27b43318ff632dc3fe432f97d62f8c15f8be5065b22b4191c6e519561b8a18eca6917e10bfe5f588ad05fd0c6e5f383190ebe1d940b88175125e23944ac431997ce1f3465b87ca86132cfc1848c8b09ed04d609a8174862f04f40ba42939d5a0a4c757430b97c622641854309966e2cfc1848bf2862b23e45c28ac886270afc5f542e785ce2fba15dc2bb17d50c465f6830f18e20e32187c39117d9) (ReplayFast.packedGroup 6 0xe947be400b836212bc0d6816d0396380c0dc820d037a002c07481bf03aa37846f181db0476363c6c68dd11b9e356c6ae80d30d8a2f8a11dcd631af608ec6c78dd11ada1bc45f2423b9b1235d46c38d9d1b6236e46e341bd837a365c11d80eb1b59083611d80eb041a36c46e4800b1bc512be0cc8e2c8363390c72084af1c5e06c471844af839637fc127826d0487066471541cb848612bc1138dc9039608346d944af9bbe089c6e18db8844f072c6d78dad03b607360dd8d92839706ec0de8d988377089c25784b10396073402f81ba896306bc6b044af893635c202fcbed00be2f9469886271a5d017e5f48d3100be34ba256cef7000e3be2255cf35000a3cda251cf4306a23d12250cfff0612400224fc49f17e6419459c9062893f418c14c9064807b00f48478b89211900f65f9803c846f42ac0c590ac846b42cc00490b4841b06f46ce8237093606fc6bc41bd846a06f40d7820c837b126c6ba41af9ab606f45f180951ab9066671081991c4206bc5f587a11c4506665f38e2303322fda24dcd6b015235b224bcdcf1ba21d1c3a08174891324c4534860112b1121e0be8172890b29a4305892f12b111ce1a08367063d11ae30287d488a71dec400444da08e134c824444b937e19a432f40fb81f605d2224cbf3159a3314567427f93d22fba089cbe90426044c3ff42798b4e09fc13c8447813e05ca13fc16104fd11167e68fcf065a28fc5f7444397122fca220c349096910f63e78be6832b06543d08bea887726ec5f8443997e62aac5bc810d159510de5f28719020a10be39281748827086410d816e88231bac5f143f9984e096a1fbc289029a09721e6c57b051a09621d8c21b0101050e1448219028609721c6cbf30a1211642494387898e13240b9437b818e03240b7436b88e211bc0b7435f8a0a1434601435d934626b40ba435b97de23e453089b7170a0d321a8cbf706d62fb21a7cbef13de33144f8410597ca1c640828714869b27ac5f743378ade115c2b0428195922fca13fc289050109e613c827f00da0cce1458172865f1d0c3a28c04863b2c2c5838b05161205d439e873f18090c468238b0d20910c3e51d8a4102e90c365f88caf14b10afe40c8c04854b095c610825a8533142c5fb42138ff62fa2108cbf709fa31d427b41f18b3e0d7208ecead05323aba088c92f02e100fe84a85a9212d00ce5f58899006500965fb80250b7e2f0c5f5403da11a423c1af8b8d17dd00ee5fa851f09f500de5188a2b02e900ce5f587970d3e22d41a8402b988e07c2014cb0f162a3012012c025022200dc0158311004e00940158029007600fc01b803d02222f9c019833317c60cdc08e8bf517da0c3c1c681df1692084c3bd821084272fd40138025005600a4001803b007e00dc01e811117ce00cc1998be3066e2f94197811d17da0e3418e83b102ea2fdc28b821d0b3e084c3348bef075215d42b082a5085d084e0148025022200cc0bb802b006e00f45f38333023a0bcc217421187020e1a08ec41117d104061c68bec80670dec013802502222f94015803b17c60c7401e8029007e2f9c01b82ff17da0c3c188838d17ea2d240ef80330ef60e1c1c08b11167a2cfc5fb84f7054a2bdc1e486e70d422fc2019c02b022200dc012837b061e0c445fa8bed071a2d2401d803f004e2f945f1831d005200f45f382ff000600cc5998b3d167e2fdc27b82a5076205d45fa81df17c60c740808be3063a0bfc1e486e70d422fc2080cb01162a04043938729180a2ee45f8410197c60bfc37386a117e100ce1bd802717ca00a45fb8033116a230415f4033806a396401e8e2f005238840198dcf004e36340128d2f037607340e58211042608dc6cd803b1b4636c45f181bd1ac235dc11a8d971b5a37246ee8243007e34841048d3303b2082c6af8d73044e364c6d48dc51bb20904700824f04da38ac71e811d1ad635bc10a8d911b4e37046ea823f1bfa09341358e291c723954733802b000604445f2837b17da00dc188838d082639147278e631cfe05dc5f382ff063a0c8c1868e851d220c640ab8df31bf209241348e271c6a392c72f8e7b1d1a3a9c5fa8b49076205d411d81b91c0605b40d68e2d1c82395c7358e831d2e3aac7608f672102007479a85170a4a10bc0c183c120ae42cc7758be3063a0bfc19181351f9e3a145fa906f03c240d404b8edb1fea3ffc852834d1ea23dec7a182f319ba2a84152869b0cc2040407e866901fe425c5f99025202e13dc373830b1f262fbc7d28e7107ee0f342c085070e4e2fc473a821704ae42ac77c8e89051e3a8c7578e991d7a3adc74e8ed71da63acc7738ee51fc23b3c77a8ef31dc63c0c7808ef103ae09ec77f8f2504ee3ccc7908f411e623d3c79f8f611e9a3ddc7ae8f8d1ee63e7c7c48fb51f3a3ec47e58fdd1fde3ff48049015204240c4821905320be41ac83a907f2112424c84d8353215242c485c8283216e42bc853834f21324244842907d20e641a482d904f207e40b480f9013200e3fec7f58fd91f8a3ee45418ba706b60fe450b44359cbe39d2219cead051e3aba217c03d17ce0094015803702220c445fa8bed071a2d2401f802700762f8c18e83c508660c3c0ef8b0100522f942178bb517e110be5f183c9085d10ce40789a116bd10be5f18be705fe0c7437386a117e10ec619183b117c5104e2948bf68793))) (q (ReplayFast.packedGroup 6 0xdb219ac9cb0cce05e441e868307050a0e5e38772849f10fc1de423d8b560cd20ddc1bb049d06be0dd8dbf035e126c6eb4183837608f41418dc0807b060c01e44a1894200f22f2c1830bc9188e25085e48c43411482a461da086415230dd04520a5185e82190528c2b40848194613a04240c2308cfef04ed183e7e58fde8bff3f247ef45fd9f963f722fdcfc91fb917e67cf8fb68bef3e847db45f59eee3e322f9cf791f1d17c61348f6083af3b540eb45ef9dae075a2f6cea91d7d17ae7558ec08bd33a0474a400b801639b2136c00b1cd5093e6df823c8377093c0dd8d94849f36446d54235a14a08d2121d0a52151072e0e58e5483b3072c729400b8396002c72b41cd83b238e20e5c5e9048609b412781cd039638022f4c1d91c7d179e0ec8e3a846b429c11a4353a1360d4a01ed08b00791796844803c89eb421c27a45e3a10a13d20c1d0610305128682f818288d3416c234427ba0b209ea13bcffd04ed09ce7fd827287833fe41e084a120090f061e090108bc33e542efcf7f09ab3da4255c1e11ea509a67918268849b3c7c12642499e3a0922251cf19047d078613884a309563c5c0f08f2a895712ac79c44a389463d1a0ebcee703ad0856772821484173b8c10544ad9dbe0822138c5dd04e212b476e84d51dd912b62568efa8bbb3b1c2edceb10bb33a6c2ebce870bab39cc24fce5d04a33924122c1991c6508f66ea81ae8333126c0cc8251048a37dc6e9823c83330664712449b9b7a0a0e6c88da680bf348402f42379a3e017a11ac283046a08dc8584235846a42e2141c283093608dc857449b846a42da0c1c18320ea127c8354183830641fa234c46920e6127c8344469830641f213dc27b20e2127c833427b830641ea13bc2770942402213bc3c1202909ce13984a1200d09ce1e0901284d709ac250900284d70f04807426984d209ac0f08f3284d712ac7a0426989463d3a126c24d04d20784798426989563cfa126c4a31e990926124824d03c23cba126c4ab1e7909262518f4a847f08fc12481e11e5909262558f3a847f128c7a441d783ae08fc26a8ef4847f12b4781421584f6085426a8ef2842b12b4780420b84ee082c26a8ef0841712b477f420984e6082426a8eee841312b477e41d983b209ac0e68dfb049907660cc8e28835f06bc1348249047e37e20d7c1991c4d017e10a849b035e082c0ec820900bd11762348bf508ba2a9c5f944ffa0da12cc83744f995561d8c41d8556857f287450c82bf05b901a65fb8bbf17822fac27c84ff035601a209fc17b033a058c09f45d3859e054c12d44cd9f9a3f3c22284cc8ba32fac0c9823a8b9f05e4332865e88a72fa440484528b9b2fd42cd84b088e70004239414982f611540a4813e88d72f9c406846a889705e434d844a87f30a240a683f907ed0ec60bc80a501010cbe0bc83b0863b2c14583832f0639172e0bc8089075602022e4c17b0336059409f435586aa2f921acc00106b107ae0f58be683cb00140f242b982f60ae2120c137027609041e245c7902e081c6e88dcf0e621cac26e812717c517165f186e7194a0b5a1e7cab1079d02f60be80bc8b871ffc5f444b5896a2fd22e0c00711a516ee4008be88b6b1f545f343d987b22fba2d8c00111c516be5658bf28b5b2c045fa45a395f62fd20c3c1871765168600289268b332bdc5fa459595fe2fd20c5c18b0b9516463728be28b1f1b8c5f145878dce2f8a2c1c9f117dd15de4f68bee863f000418f457393de2fba2b7c0030c9d159e0c08a9e8927124c5f9455f82f604fa1edc3db17dd0f861f08bee87bf0f7c5f7455d82fe1e4a0bbc1790101037e06f8be2807305dc01c455b94b22fc224ac49517e5126624c8bf2896f12dc5fa44bf897e2fd225ec4bd17e912ee25d8bf483a307445f341cf839e2f9a27ec4fd17ed13de27b8bf689f713ec5fb455989f22fda2abc17b0eb10e2e1c58bec8aab13fc5fb454d959a2fca2a3cacf17e515163e88be68a871f2c5f345418fa62f9a29fc7cd17cd14f65688bf287270e4c5f6438987122fb229dcac717e50b061608bea85870b0c5f545398e362f9229bc1790cbd14d638f8be48a671c545f2452f8e3a2f92296c71917c9002600485cc8483333c4ae422797e62cdc5c48280808b01143078be6839b09041138dd91bb603ac5f28db91b7e36a40e6852b9b1a363c35f8bf0844f089c6dc40379f9a00dc7e741c983922f9a291c36706d205ba1dccbe30c160ee228ece591022396a18ac31517e5146e22d816e8a3300242db85cc8a232fa440481fa82272fa415b8113101a05d2285ca35147a301202fc05f1a65089e1138dc2807b00f484944f5807a42420d7c1af1abd126e24d8d6e89e31ff45f444ef84b2311412e44eb8a5e146c60144e791f227ca03bc15100ee096a272cfcd14423f3a26ec81f041e05d426dc00502e5135677582f71dd1134e75e8e991d41133651b8c04897300041d38472896714ac5f644b1869212fa0f9c1f317d112be5c18b7f1809110650e8a19180910365f58193059e0b0a1c7c60312b10bde17b88bd17c90bde17b8bea84772fac16a82bc841b064c15e41db82aa0a920eacbe702aa0b7c0e441bf81e603e44ab41bd884a28845f741b9871e2fb20d8c4b917e906b6298844082af05dc2fd415582aa055c5f3416d937226d40b840e9881a102460140d39ef6) (q (ReplayFast.packedGroup 6 0x1140754251846e01141288ea28bd3002c2f4423f846e1acc022823e8c47017c311403d80be00f22f2c05f0bc911a602f84688c2b13fc30a461389fe184a139c42b04e509de2158ff104ed1e2627f901c8f0f13fc80f432991f60ca45f7478582ce157a01ac1c9006a073a0cfc19b033e05ba3c1c19517ce064c5fb476f97de05c43b788eb06991e060d481ab02dd13ee27d8c570aa91dfe2198eba8ef32f940708619086d1dd6438886d02e91dce1848a8317da0d241fd47718aee33042b9476f937a26fc0b846eb970a1baa21ecbe70b6a32c421e441b97ee14a40d28394882b105420d8c028ed337443958dce835f2fbc7d2832d035d1d6e0aa876d04b91d6655086370a8d1d5e316817111de2b4a136c62d04da05c23aacbeb03421d4e17882c28ea3413c8288311206e40ea3a7c8f702e914fe452853e8e9b411c38b90488e97011411b8199086a091428e8e468e9313dc64585588e8f0234145825c8e6b2fa4178872f82d207ca390cf671f161c7e7b7871d9ea23d6238dcf871ea2176235ccb0d09a22fd2136cbf3170a23bc140400b846e09b438d8e450d6e1ae4005471b83b2002a35bc6d51c5d13fe5fb901708ba406211bcdf302aa37d202fc4ff17ed011602f804517c6183411b46b38d661adc5f7442b9fea3fcc2158a7517c51ae60e681ca8c931ae430f86488e331474718404997ea0d24020c51f096900e65f380410a12054c0e440258092009401c41ad835a2fd238bcb2d165605d238ac4270852300a389c30915061012326c64d17e5055e35c861f02ad1c4647288ff0b6104be09785948e1f23b4140470b8d6a1ae40b845338a7203bc299470797c61c94303867b0e0b328c2c347038e4e1ca4602467b8cf62f8a380cbef11f619cc1a646ff994a0fb214ccb3905311bee5f38b370eda0c6214cc29917e504ce4ad813312b11bde5f4805517d214c40b4819f038d0c7e1a1831e86630cc45f446f597d220243bd84f081070264041412f825e1662378c72f0e5a3012376cbf70326142427b46959f363ecc7e286948dd72a845bc46a98d522582374c39b02e51b9e2ce856083d72f9c404876503d6326c2da46e58a06300a34dcbeb05e21a6a371c80902e91b8682086210d261b7e827905106c240d481d46dda076412a102ce59040a396a0ddc51d1c8e09c20d7cfad1f823f52075c1bb01d606ba022c237008a017a36dcf591edd1b6672c88271cb51b5e8238b2d20911b5672c82011cb51b4e7e6841f1f9d1b462d3834907f6320420344bd97ea06c463884bc8d9f40a481d46cd848608d2365ce59103e396a364c5710ac10c3e7e6830f1f9d042e1f6810b06991b1e1a384b4845f08b4117816e8d8b0884111816e8d873e947d646c19cb2205c72d46bd97ea40dc1b08617207e413c34946b79e260ca478a442b9fe610ac7fa46b39e2623ec78a46b191f22b4a357c76b06290b3616c82cd18051aae3ad85568d2b183c31586111fd6184c13986948d53326c4af412d8ed62c2c29d41279ba2373c093812d02e51a960ca8be68d3f3f147ec4083810605da34ecfd91fd51a6e0d082ba8d33147c2aa4345868a0c7a34bc76302e11a5630b901f0d2640b481f904e837b06f40b946938c4611a41a985e304860efc11a46918f2a1e640b8468f9d1a3a82346cbf70a42196a345c67113e919565f1860712b6195407c8ca308211a263338536822f0a0408b853c8d0f2fac15d8c4f05811a1629a8ca90a5919fe47c80f592b203d44b043e997de0b9c16e867107d119ee3038725082119e65fb81930cef2fdc28482108ceb2f9439186810a7119965f788f917320d3232cc65917ed19863058b3712b1197e34185368cbb2f8c538860b17c619cc45285908cb72fdc0d083948cb3068429483948b0b2fac16682e90581110e2c284428caf2fbc33886428cab03e407a85868ca72f8c391866d05d919465f986370c7d03ce5f985470c6e03cc327c0f70a8519363b58b2d0a75192e0c7816e8c93180c0ab416582ca157a13ec28b013e09f2323cbef0cd62e64321464597e62e6447c85ae8c872fbc47c85928c832f8c337872305d918fe5f9853d0a8e23cc3b581748c7b151c09b82808c772a8c55281708c7323b42d8463796122c2c0ba41ef8cfa173a04bc09717c500ae5f4802b03dd146e22c851a8c6b0d1c18f4633864a0c7a0b1c1630abd18c60fc81fd02e50cbe0528087065d18be5f382df028e0722215c42b14e62fba316caa9155605c2315cfd91fb60cb47e08fa31f59164e5f78a61069913165fa84c50b2612fa314cbf50b4e059c25a4627a04e40f2312d027207109ae80d8ff704d517867e88fe4847f08fc7e145df9f523f0a2eecfa91f79176e7c08f968bb33d547b544ad9eaa3dc2251c4ad0945175e7598ec88bab3acc76745ab84a23a7226ece891d3913567448ea2848b091473a418383063942255ce351ca1127e0c18e4a84e338d4725423f847e17847d5423f8412177c7cc4209841213547c1420983c212ac7b641e183c2082411f82711e3507860f08f568413126c10485dd1dc1126e21f85db1d9510fe1de85d91d690ef612885d71d3d094612885d51d150946122849f1ced09160cc82511cc106660c182451c99060e0c181991c6d09be537818104dd02060bc80c7011208bc0404383902e081c26e436d8f462a940bd877d0ec6) (ReplayFast.packedGroup 6 0x21ce5c589b116f11c867ba872090e3054c16786c501160952437c4e51f7121b6369830f00060e1a434c58104a921862218b8704a91ae626786b902e5117622e8bf690bf2fac3aa8c330d35214e4298cd9109520be72c882f1cb5216e2198eb690af408c814478f8d721e3a429c9dd13b614ea425c9dd13b60a02424ca83107d210e825904d0622409431246ffa08e412458e86fe8dd33dec7be80d30dd121065fb869918a20fd241fcbf10e1605c4498855a90732a8418a479f8f3e2fba41ac00502e920ce38b87928f1f133c3c7406f80de12fa418c51f098120b6144825a8f3f1e7c17347f597de286c3fa404180822fd23cecbf502d21e72415c28d050e300a0f1c83d03c520a641d883d02e10d767bd835d1ef920965f482f103420c1a3a1cbe30fe6325c320473d8e7a1d0c18546b39db60b8476c41cb8d66072c21d8e4e8397072c733443b9cb2396c7238c5b1c890eb67c98f91075a10ec5f746ffa08e1bfc82448238d4e078a40ecbf30eda23e439bc53b19b20a02398c7310e6e05d2408c21908ce1e12129c09305be095462e8252900f12cc28f85948d33118c34c406197e616bc661854680b705cc199809100a7016c0308053017906b65fa81ad0a620d2464284b6900b398c28e836290073ec48278fc5207e20067ec87770f450d8e71884ab17ce398c73286d51c8a09c2189cbeb06c60c4a2d8c8eb02da16c23ffc0650ffb3f547eb84e51f7217723fdcbeb05a20dec15e454197ce20243b385408ff3024c12a47f7875a2fbc4db8bf08feb23dc27f47f397c619bc39184108e9f2fcc5c286370eb2025c3b3874e8fe3096c613825c8fdf02440b9418b8afe062a2f5c5eb1d323a923f6cbf3170e0a023c3c58702121642163c2d1044a0b1a30ac6150b7e2fda30acbbf057917260a585c88a5f3dec4d58f7c81f303e4078852e8c272fcc1a58c05172216ba251c4a30c2909de13b8614849309dc309420b841609220ecc1d91ccd1ace0e58e688c2b1e1c30a42698f0e40ba126c24d0d6609a47b147eb849a3d7a35fc24d1eb909ce7f68272899b0cb45f7830f103a206426646a38d462f92172c6bf17c90b861708be705ca22b45f14757970a1d5a355c0dd0d55178647f85e08f6f11f424087b68fd32fac16886c5058118ce291816f0a3618ca3acc75917e509b61368bf28d7b26bc33586bc8fb329c43ec47e7955e24141ac46498f3219223bcc0dd0ef10ace1598bf28b13110c2c447cf86ce1f3a3f2c9c50d791bfe26c86fe8fc711641d3832508e51eae3d58bea82cb119c0b247718ee22fba27dc4fb17ed0cae1948bdb065512ae11b84aa8fc316fc5fb47df86960c7445082ec8fbb146c10847db88ca119c0b747d98ce623e45cc89f48faf118c5fa47d583262f9a3e9c9b1174e1baa3e8cba705f11f3e232831e8eef3fac13946ab8d562fca3b5c2d30592300a355c6370ed616ba230c7770d55117e22f846102dd1f3616782588f9723e433047c98946184a3e2c31117e91f0e1cf83a318051e260cc8245086a1b54722405789ca2fba029c05300ae09621e0cfd500cb1e247f383c080c72c8c824406180c2019412c405b80b6018c12c47c197c60bb464b84108dc7203437147bd8042007c0938be30ed22f923ddcfc50d3b1a7413947b986c20c2c5fa43a39ef60e8c7be45e18c7623a42d8439f9efa3dec1cf8bec87470e8c5f6426b8bc209aa2dec3ef1f7104464988110832316f45f58bc517e106360c6819102dd02b605681728f6f0e1c02ec25500ba096a3dacea11d6d14fe5f3860b0a7d1ea62c0809304bd0a4e5f38bf717d6064c3d4411d823a0a4c601433385120cca3d8c5750ac11ebe5f9876705011b9628386e4866f0ea42cf83368f570b0c61982ba8373085c1e6410197da06e46378100878f0f1c5f2463386820e9c31947a597c62294226463588ca18d2226cbe314d2182c2c3411fa08e4124226811e8eeb3ab43ba8eae8dff132c26b8bf502e62c6c37f47a38f0e40b23d0c09306b512f638b863717ea059c25e479f8cde05d23cecbf50a4212d2267c4cf161a2fd23cdc093012a164a0b2c19d02c91e4e0aa853a8f23100463783fe87c32fbc1f08c2307b51e3619381728b5b1e345f941df83be0d242d1cbf50b5a32d42d1409797e62e14550878c812b025404b478f8e2e000c0b9478d8b5e32c429e478b948218dc3a8c003083205ca387c14b04a91bfe0018174874b242c2d8438b874a0e2a31cc92f0c711b9e5f981710c5a1c3a370ca6b14c20f6209cc17105e6242c49785b081eb258407a813902e91af635a865e841f396472d8207041e05ca217c723085d172e12a807104b1092e05285ca848f092c12384928d2b03ac6dc46938ae21b9a310c17f02e913fe5f786ff0aed017e27f805f0dc113fe5f9805f208218843a886928857017c21584ff1f163e747c286948c23017c35e45e780be1a4a250c05f0941128e215861084d713fc215826a84f7017c13d43c188560f0211bc2370bcd078635984a2808b08dc359804503c23dc2124c6b304910936359824c8be31acc2f841d9846e07620e6c2370399060e02282370305072e11b81ca8b5708dc02285aa877b08dc02283bc8413011411b86b304123e5a24fc045046e127a24dc237008a126a21fc045046e10fc7644245846e01141224199846e01140cc40eb846e)))) (q (q (ReplayFast.packedGroup 6 0x3dec7be852f134e301227acfcd1f9e1b4c31043bf89ea0efa1acc3590bb5117e2cf845e8c43290431049298a920952493cfc1124b3e144738fac87373dec1cd8f7c8e371c6c4734907970a241a491ce591cb6083c0be88169243001424b44479f820f02200c40508020cec223420b9d9a082a2bcc4351d1e3a8220ac2170af20a342e94099882a0264201445f88be1b2224dc49b03c1247e26b84d902e5247647c8b850215043e823810f2091246e40487670a8924661da86348f133ebc7e087fd0f123f52308c61102dd245e0f78170922b3d4410448d991b22fca489c5d90bb5244647b8ad2852f3ab414b8eae8c0b001421745c58c0a1c942e241138a222fa40ba8619022516d65f388090eca16d2175c2eb05920b0a486c6a117c924267228be9093e243246fc67311bd179e01385e681b7036c484490f97d6085c3aa46cd807a13d436644199f9a10647e74229845203da486c4350e320eb238dcf671eb63dbc38d490981b207223a8cfcd1f9e1b4c3a8830e920f23e41a649038abe098412d490197e623dc46247f58fea1e7a40bc817103e05d247ec14710210a76756829d1d5d23ee21787790c32170e654853481ef051c2af40ef81de03dc2e148f582fa05d2474c7c1082218340e4444b8152112a3b7c83b107a1dba165cbeb05960ba416148579f9a105c7e7484396262c646024789865a3e8a366c353077e1b32308c2ab08e517de5fa90352076210a2f1c5e3077d15a653289af0a55158e2b18569180514ae350805f9506156a01fc03f04d2017c3088856875b17dc295878883af0eb401f81d688570eb401f842a8e9717dc295874a8d6700fc30845db875a176a022c5f70a561acc02245f9875a17e21eac3ad07a9060e29581828b5714ac2fb85aa877b14ac2fb83bc893f14ac24f449b8a5617dc24d443f8a5617dc21f42458a5617dc12241998a560662075c52b01d510d62fb843484a317dc29582508bd317dc2f4400b8bee002c7408e96847f0eb42fb852b0d6608fa1a9c03f06a50efe01f83be91cf0eb47cd48e58bee39f2471c5f71cf123861d68f9c91bf29c433248dd885e1bba46dcbf50ef62c2c1c848d982a615c4249415b82b6157a104c5f7075a14ac7b38208821f1ae40be8716821b2fbc5f988f9021a05c40b680ff0c850436086810f0501235e469886091ab0bf45f748d3970a024c5f748d18ec61fb2467cbf70a460eba2eac5d50415230e02180de913b052c43448878886123447c853c868f0d1c1ff484d88620022402c8f9114d1dfe0a9886885af3a9c26942a185da326416b429d85420a740b945f79cde087c73842b19d323a943bf424b9ef6268c7be402980522fc20abc33309dd04863d1903e80532fdc094812116e2229c10f815702462fd45df8bc117d6092c5f18a69056221345f2852b043e2dc40ab812116ea2efc5e0824b17c61da47a888871cde3a142f48da30d2a08dc0e58e7d1d2217ac44485f114d2048c82b8bb9176a42042198f931efa04a484b80e501c22fd418590350c1600a44ab85a3166e24147b38fe1204a3ee42fa8e991d4a3aec768888d0d7e3dcc7c48f9d0bee10ac7b78f5904163b344618e79100a060c6dc484d800a2132158c29912ae182c5f385091189092e5f581290242229c5fa889d05a2233c14c88d102aa0ac40a5824b0fc62fb2468c8691189233e5f5812117ea00144268beb05a204845fa88c710d2052c12587e317d923165f98b090a7921365f388c51099092e1258bea80532f8c5878b150d4200a4466c703109f228c226424b8ff60dec12587808c9710b44154197832e192a426cbe703260b3c01a83f9119120de53289f486b3176413fc5d703c1055e5fa8157105223fc1ac4157906e20f410f8bed1782213c426827f17ee032c3f1815717ee23345f5415797ce1a443018156909b04845fa884d0561213e0918121115e2f8a13fc1290242213c13f4081814a0eac04048cd8ba219e422d837a919705bc1bd82ab07612326199817301220972463cbf3161216b2462c15502a60ac20abc93102ae2f9209dc403185e1012091c1230276168a014c13b162a00a43818a5f14f6159a158c2b117e50a5675682951d5d230e74284331d1a1ed2094c129027a168a39dc3b30b451ce66e88dcf0e761ce460248c18532156209fc14b027d22f61a8865917d922ee2958be51b721da40cc46958d2a14ae2958be4826f3a3c750885a8243048409b85a291731afc7b948879d8a221c76148b7812a09521fdc0a507f515de1bd85d084ff2fbc13f8cd50aed22c60a88256915f18044988a6912bd22b65fb84570b7219e2453cbef14c20fb2324c9310c9112665f985810a12054c438851b0931227604a80930aed0e461c88ccb0b29226e5f582cf17d608941064621883228ec310489384163adc7664891874e05ba447c3fb18f20ff240cc1af00c9200e40c85c08bcf05540e4421597de19cc442414982ce0522105c6b30415075e35985eb1d4e075c75d85f11da217d410a83d50d7e17ec7b987c91f12185c7ce88030bcd078635981e0911b1acc10a45ef8d6617ba444c6b303ad08263598208910b2fbc5c5834c91072dec38146218c4205ca440cbeb05e20aea43fc3090e260164056487d977e2fc243dc169098121e6026805107f50166202805907f521de66b855a90eb2f8c538860b0b21) (q (ReplayFast.packedGroup 6 0x5660c788fc825b15d41d481f0820f3d6c7a8897480b32fdc02c8c7517d901665fb8be317d22984259819117ce01642d58969020e117464584df17ea056422b845d173223e45fa86ab17c625a42d58beb14c224c44978bed025a0ea45f286a10e0e08c42cf8791015202941b58377128a0a043fa86511046211c320415988960ea45f286a10d72156c0ac830914f62fb409d8b6b176a122202cce31039a072c0058e451c9e368c34a827111c63a4c2f58ec51ea20d4c7f08be717d6415c5f18a611d0a226c74682e51d4e134c5f28db912a618843b4841d0d7e082c7ac8f750e4217cc2fc83751d8a38c40e681cb1c8a393c34a827111c63a4c7428e8d1d4e134c31086bf001617ac1a9841d04163d647ba85f30e4217e45f58be71136064c2e18be50ed236e417b82e51fc2415c5f484b317da3d9c28f88ad1ede2fd481a902306220d6422e84df069e3ee42cf8433049625947e2860f0c561f243bb86170f4640fc827855108d200f41218235077e09ec825903b205201940d78e9909ba245413f8e591cb6176410385db00b23dea1bac55b0ad23ee45f68f670a3e22b47b78bf5206a408c18885cf0b3e10cc12589651f8a183c31587c90eee185c3d1903f209e1544234803d1d32090c26e823504fe0efc2ec827b209640ec8148065035e24542ed8e591cb63dec069820706e9173e5f68f6717c6254c7a88da306b112261a581de88972f8c2b48be486ef2f8c3398be717d6064c3f9832302ea0b8415a85e7057904b65f18a6112e624343838be4820f2f8c33989690fb216ac5cc8beb0326298447c84f70dda0a64244837717ea04b435383a90896258407a8141020e2f9435086410ab6056445487df0a7a14ec31d88470b9d112e5fa8b9911f224bc3fa8bed17ca167c3c8882908951a9e47c8b99025a2f8c244867314c2287c07a82dd125e181c0df87f50d4e10423fac1710c761d8c14043778a3e2fb21bac37510fd01661ba837700b10d3e5fa8be517ce0b3c53088f9150619d43bc87f50c6e0d3c49d854d02aa00d21accbf506222f9c5f588ad204640d47628e31039a3914727869504e2238c20e820b1eb23dbc0e58e931d0a3a3475384d30c421afc00585eb06a63dd42f987210bf2226c0c985c317ca1da46dc82f705ca08947f0905717d2298447c84f705322e141ac8b8517ea2f9447c8a830cea1de431b853d15410d667dc859f0866092c4b28fc50c1e18ac3e487770c2e1e8c81f904f154211a429e803d1616090c11a83bf04f6412c81d902900ca06bc1ac863711be15d41d485608feb2f945fa8a8311b61de43fa4983848608d21fdc59f07f50d36334834c8e6337443988dce902b18040b8481390262054602498181d609c24bfcf8911c925ee815903b20a211a401e824312f608d23a9cbeb030a1d4a4bec575012609624bdc3bf04f6412c8268361204618924bccf5112e9259e2ef87fe86b339145f480d10d960d741de8358849739145f48e3117ce250c4ba824b0736259a20ece851d1a135420e49779f8e3f624bac4ad11ce3d9c2ec496792460ef413f48e19d0a0ef4219827e90e329844538817994e160a1c1c3831cb117be72c88171cb516c600a800d10e1033e49780cf0b61178606580cd0bc1172622a82210b9109362f7824c9113222412645f18bde17c21a9c8890be1090e1a982428bf323842fc496591c23eca472c8e11f6107660ec88e48397072c472488d9da62232471ce6511c523a64748be288bf087422f48cb845e232a43fca8310fd1dbe65e876e923b25945f74907920e2fba2e2c5c517c5246e48d8be691bf24745f7452b8a562fc2443c299110d214e4298bf28d331a645fb478988ba16fc27e46ab81c61aaa2b4c56917e116ae46f8bee85430a845f1439187222fd2230c79508c107fe0aa81fe835f1e240d741498292259c3c241e18b5607824b5c6190a5908ae115808704a925566e88dcf12aa049a421c8432091159e2ec85db1f5d0c7618e8567069510fe21f81e0817b024405e491f923e411a47dceb70ba91a767e3869c826f3a6409b47f585ba18dc4b58174869f08c446d834f02ea00144ba47cd97ca038447d434f85ba0d3c3fa80950cde110c3e68175000a0cca4bac3f90aea016a2e1cbeb059e0894161443797ca10bc2e1843692e7236c16e87d88baf10d426a45ab8b5610cc2eb47df8fbe2f8a4b8c66f106d21ce414887292df40ec827904b0d9b11a413d86cc92db1a0c1e3496b920a23dc2d0436386c6238a473cf8711cd10163d186b280b30164202403f8eee019413b803e92d3237c63f87d892cf05542a3496591e228ec4534963a04a10aa4afc17f0dd125364a681e0890f411c824830b09b2135c2434955800a1cc20c6c18d0579254e6d18be31c622f9c5f28db90ed20eb24a8c77902e9253e134903e929b24ac2eb494b96221c0a393cbe91c8e1b541de46b997c619cc39388a1054108ee5f5837b047504c66e881311b9d10762198eb6882f105c20e8c028c433b44446441fa08e1ae482440ad883e188202cc059008e02b24a4ce6311c50e0e1c18e5a87f70edc1fd4947813e0a124a1cf8511cd24f60f48636926f09c421a493597e623e453086651732218c42588a6923f247c824493384ae30fc12c492d886a3a3a128cbe51b721da412845d3842e174a495c43509b9100617e84008a5f) (ReplayFast.packedGroup 6 0x104a20dcbf706d2106a308c3290c211a9e5fb8467072919f65f485210e5d198e331867d0a6d1a4e5fa83490c511a2634a88c68bab085c16887468123160404843ad8e960eb45f34577803e00643fb89b711aa1e422a9c0e501c61cc45f2454997ca1a8454183c68503117422b84630aa615245f98bf5170a23e45f889b7050211c42a9846f032215dc5df8bf08aef15dc5f5428197ce205c59b82810f36055412a82d1177e2faa287c2e1112e0af20ecc1d91cb2072c0e68e311c5e316472d43bb97de2fc44dd83ba89ff0a64287439b87362fba153cc63054d12765f78a7109fd06760ce8be8834b06945f74245843a1a4a09bc245026d034e0698bec89171a9c5f8446d913212720cfc19f17e510fe284843e874b2a8c1d243638a62122a114c22917e5085610a8bee847320145f7423388da08cc3c24083876e08e40638082827f0ed42ea40cf88b604fa065c0cb019d06f60de8fcc837706ec1b1401d803a00640fe44b58046007c0fe42ed85da0b84474407f80fe027425a440597e64094202438990521a2433386f9054100c61c98031071124265fb839518a21552481cbf315422e1c32842a7854e0ab448142738ffa09ca441cb811105231e48488c6926f1e041ca44bf85c22264160438d944629f4137432597e616045f98325071912ee5fa84bf189612ea0c5c50d03151276170890e864f113c0b98387064e12720decfcf0da606f249ac7670eb124c637185448ebf2f9c3af853e8123024412b458797c6182c455858691fb1d6c2c0822683ef2fcc3b68b870c79067e3b68b870a8d01560b7819f00aa07da47bc55509f61ebe3328bea862f1ebc18b853c8ab31d8415c4189831215621fcc217059e0fe20cdc29909ed058e10b819b0296058a3d3c1930f4e2faa46cc46f08e2154c11d48c79c8a2fa45f38e2f0a3a24da446c52307e901be03784b48ff30b442ba82250ff121fe11285750b9521265138a2f1809031606580c3018a21245f843a591da0e9243dc649079e05c243acbe314d21c1a428c21f04620be2421c4e51f4904de09b820a8bcf2fbc5308bf3170a2cdc40288df0bcd20ae7eb8064872f0e5c4154699812a172a19dc40b06761c4a323c76d0fd904e649181e0814f270c09c40a3814e028c389418790a2061a015cbe9031214a401545998966147c29485990efa2fa21c6cbf302a60e322eac46f08e504965f1808f084e049406f44078b4e101a09bc695046e393c4a48136887f0a6418a4089812a02243b8420794e2081a21ac5050ab1107674c843e8827210c82342df8a36104a107cbf7089e148427e420586a21a645f6420397de26e43234177811605da0fece591cb6083c5f3851d17d20814101403997ce0b7c01c402b83fa013c0154187895e061a1dec695046e393c4a48271086a107474283bd0866175221ec6090879205e40b8bf28b1f2f8c538860b0b1d144e289805290e30cf4260486397e623dc463470396421c0a42ec3d50bf52156325839290a72fcc3b08aa505010e76199839d105518c60c4863103ed213636c882f02e91ae65f98767161611221cdc6b906d9041e5f889af15061a9a069c943020e0e6c069829d04fd211e406854483af3d9c0eb45e791f22e142f380f50c0618b43d747cb94e21f2a411c2990aa9205e5cc881686fb2fcc31b854712020df240ecb370eda0c5240bcbf3166e2072401c5a51099123e29681050d65014e199805302e5122e2d38802854b123c24582a4827f086409f4803869221ea209c16f082604fa400cbf3166e1d8455583148feb0a9412b809510e906760ce816f00aa0c1a101c20302e504ae09581728fbf01944938fd4871f24c41c742db980620ac16d8258848726bc1214187830e30121f4c11101e90a7e14c8554834b0fa416e8816833b06940ce429b853e0a6c0b947cd8d6e25223dad05708d1018e03190468f3f2fcc3b38b0b0a991986088866080a70234029472197ea166c02446b999aa26e40b68111071d1ace5828b071279165e2cb884c8d4f2984088855a8d173a343da820a837712ac4a481bb11c5144e1448512833b06740b7451382a20a9211ec23d0a2519965e28bf08c8b3adc446460797c6181c39285868c770b842c344b389662fda31ccf890bf1184647c88d88bcf23e44ac45db915a2fb22e7c6e902fa0d72276d02517e617f47e384ec89ff1e7c47884fe89db1f2427645c38d8a1fea24ec50902a6160424e421594e208522c9c8eb0b2513b640086b289a7167c155856080b32f9c02c8bf308ae142446c44898da609aa225c2070c6d0db608580f507d9016602c8bf0869f03743e6405997ee01642948bec856b3f541394229965e2c1429e405997da2f9c0c88bf717d201641a782b504510c3657284f0856b2fd410e82b5025a11bc23884ed177e1fea15ac21d1732298447c88710c8e199432b886310ba2154225845d08de11c422b84ed056a1aac49a86450ff605d45978b35160e2f941b688b502220c345de8a7b069607a4401444b8896064c5df8bea8897084433b829910a508a65f68be700b22fdc0c88229177d0dde3f58f7286eb06d41084229843a0b7c47c8beb113610340c980c9018e0dac3088b85028e08a43cd826104b90d664af835c869f2fdc28f8bec84970dac3084243943e1a2a11ac63b0c7205c202cc059177d081e3378a1f13e9))) (q (ReplayFast.packedGroup 6 0x2f8c6d186a114d214ac24f82d90ab63d9c16b83091782188444783fb0cf21afc45c8bef1f4642045f38e2f07aa163c28e87cb077a23847ac84ec89f313e43b68b370ead16d65f38bef14c21a8430582150ce622942da88f111b913b67a88975095a3eb447284ec84b72fbc2c7833304b60b843fa42d9925a1c6434a42cd85b20b344a984310a3100be5f481a10e6a00bc41244ab89562524471843b04e124460ba8637122126ee13f81fd125526e62eb8433112506f603281bd1fa921265f28db90ed2127a1a1c9490d6e03aa18ec84906390106232834300811ac65fa851f09750e8659b86b085230a444cc4397872e0e84199439d8c42145a1cbc397073926d628586e293671b1c15849ad896a173a4ccc59d043a26622cbc8a50b2d26ae5fb8919126d269e138892a933f0a3c2ae44a583361294460499d9d3210cc7508644835b06b45fa40eb81d62524471843b1301257614b8e4f11c6261471889808bd317a44ae488989aa1b1c2f582b1111107e60fc8be883df26fc0f74183852e060a472cf8b11c925967c589648bf33e2c2fc47eb9f122592211c7eb0845261e3f58f748d7f1afc211488d8d7e3dd2105ceb9041507660ec8e908e0b0764749400b83b2002a0e5c1cb1d211b1e0e58e9289ab072c00543ad875a135226ec3ad09b91a561d68e8e89571a5425542378d2a08da075c0eb095519de59b8986831b19dc5fb40c1831a2faa05cc0b901811a264468bf6886b10d45fb4663803e1a22323c6b50cc50f665c283d88433086436344518c8e2fca0c5c2e30315091622882448aef270c2bb45938e0a2f8a0b6cbef0c9205b42c98170930f1db431b88f917322b4a1d2c92f13820e9214ace4f052a25224aec5eb12b925ae16a898691131884444495d92d622224adce99086617b214bc0eb046d06b60b481ac852b0a5c00e882f0529207e0e5800b1d2617aa19ecbf5089e0cf23ddc9b717e1101681285fd0f921eec20246e193622e1447c82068a0314240cb85008a4f25744ad83290dc1002629380088e97177c3fe436f8322110c5c2836f0ac11b5610e86c88b83227c2e0438997c60e240b8408d804200641688333011a085c277415182a20ccc3d446ab9f4a2fbc2ef874a899f2fcc5c38aa1120605d466186aa88932f8c3058786866f411c8248b2b099e396472d801d0816043c5f3881f0daa2fa205ec28b081e02f208cc191066d045608a811908911ab608b836c85770b9435682ba93372efc5e0890f17ed24de5fb85b9126d26662ba88e78322118c2b045d991ce3d9c2ec499797ee06ac1fa499597e62e14114499388c616e44c846778a3619da3ebc96d17c91c863eb872083632fd40b084c90361264611287b0861b2b64186498f97ea26363ed8048879b024c1e647058e0a104235ccb370d71262e2df898291333f3451b8fce8f630ea43d846118a12184228bc4231ea21afa21ac517086906ee0dd8e311132261411b80eb1b7122665fb81bb1c6222645f585bf08d90e661cc8396931318642b7498783260c4a0ddc1bb0d2926165f48e450a3a257a4b9c8991d8a25ae1588620831b0b3c0c6461188ae1842331c9cf0cc501c65f3814d00e2096a4b4cbf1177d1a2600c802100b5100634484dc83f307e42cf83a9080123462218b87170a2fbc199805b00d6096a320c7a104b917ce5f18bf314e223e43208607022e05d2263c8d117e50cf65fa833d098e12ea211c5f31ece3dca138c69504e1071e0b481c6811f2fbc0478423084e0f7a4b0cbf311e62c24463485b90b6082a4afce4f1291231e4638bf287c32fbc07483e08f4302543d043d197c610bc1e8495385d20bd460147378e6e2fca49ecbef135e0fb2459cea51d751c0645988bf180901665f18bef0e02197402c4935977e2fc20f6cbed08ce1f6c291802d03d9248672c8e5b10362084602454d8a9a2fca09dc42d081204ea205c82f081524161b5812c91eb299433986ee860f1f6c016830691a70cb45f7447b9c8e2fa45f38e3108f50f6622188d307b1123e2478be4918b10c460141ef83de1d3a3d8c59b0f6115360aa879319b61532430cbf3154223cc0f388c502aa2182474cbe50c6e1acc4b541f982ba07e40f941e58cd204420e7cbf5120a04a409181e480e301c403a81ce838f2fa429881c6904f236c5f442018402209c5f348d597da3d9c37485f4918f14f4659854c905b21ac2ae461382aa184a342c68517c911ee36a83bc88f311e423d82548a7f054c01a44db82a220b214ac29509b61dd229ccb370eda14fa054c0a9085e14e244bc7bd0db224840fe465f9396197a302c60502e5056e5f88bbe828b05140ad46c782961e12352cb370a75145648486a50729130e3638bf480771174550803a88532fd428a84c30975062e214818a8b9b2fd428f84630b990bbe2cd82ee878b05540a9831881f704644ab83c501f516ee30c85ba8b1f2f8c32e88a50ce632ac2c7465986a21f2a2cbcbe70c161bea15bcbe90c32203415b44eb97ee148c32c41f597ee148c1ca41f397d207cc60f81f488171b6447a81fc8183030405f84eb0b2d06f601b800303790cfe19f840b07fd062629e85ad053206245f3487f8532084240bc09310fd191e59b8646900b24d40ba46478c8e2fca3fbc0650e970cb47ea474797d608bc42f472f88ba2a8433c8bf2817b027c05e46f98e7a) (q (ReplayFast.packedGroup 6 0x14623abc94312c91d2e1a689428e8b078438d473d86ee158a39ac6d9092d1c7e7ac81d68ddf24b444b86948a7f24b429f46e9925a175a212c42503f91b963de834c83af261c0eb46d1877e415c13d46ab81ba038c07384ce8d4b3b144b4419797ce05bc0cb803885b339145f48251093e0b62307c25107f739145f48db917c6368c3b4849f07f5171e74c8433129906f60de9028814f23ac0534585835616122decfe10eed16165f58bbe8aef1cf43dc87450825158e38f88e48a8310cc345453f9d4214662198892885710ac03244f983562fac5df443d97ce2cdc2a086e3087a05d2262c4e51f723f020c7cbf70026003c0c7818c895b3d6444644038d4a2fca1fec3fd18fa100a107c299041d120e7ad84ac88ff16d45f7447d85560bba215c74b0d5510a61d58890880b086c1d842c589ba24ac3de838285832fac1628c570581069e0ca81a717ce1e9c5f443ff94e2241a1fdc92d1cb639645f28db90b8e0b621f2d047165241221decfb9035d0d9628f88f6869b1ba45f6433d838a17e2166c4ab130a38c212dc28911610946722895c845f102c49541d791ca07167b38f6e83632f9c167853e835b12cc27d4177977e2fc20adc0a5075605da093cbef137e0d32044c41d1225021617088950579020e0b084c0807f2f945fa844f0b4e0d240d880830dd202145f181ad1c8a002c28f833d03fa368c11b8e4f12921c142f5825b17e200fc358838700620c247a887691b72127c49682d70be223547b38431085210b427d8507023a142471782510c8a22e431c8483204a13144a9847f090211f414c905709da3f843498361206e0d942df8ec50a2a0ebc09b81ab1eb23dbc044821704b502262699081085602242de82a9063e05bc0bc804b02221d7c12a40898ed60b02042c03f17ea0d2422786b101060e1c28f803117ea169c0d68e451b722574382851f089e0d2421484c504b610b41668431010a3e8c7f0803f0362020c374833d03fa1ac41c3800b0d260d8481b905709f63d44284850708fe120c3728e2f023a40944c0892d0112246431a908107ca16f47e6815b1d8a16fc0eb408997e20dec012822f0112315c5df8584811318545f8402583560092042c03f04b62fd41a4844f0d62020c1c3851f0d261f8c040837b0f020094319403f84b62fd422785a7069206c404186e90a3e0cf40fe81ad1c8a002c5f4869308520d441b383690a463d441178bf11fc22f946dc895d0e0a17ac0448309085a10c47b384ed17c63694093808106f6127c16c8bef1f46021416b8ec520ae17c431088d5178222e41ea86790b0a25fc71781371d323d640f0897512263eb47e3860f007e42042b184d281132fd428f844f0d260d2412d852317ca2fc41a885a70112031c43c8be31386132a044cbf50b4e06b4722800b0692147c22786930106096c1b38523014a0da41178db912ba1c142f5829717ca3f845f88f5106a206c4374833d03fa01245f48361206e0ffc1308e9913663ab42f883bd024e02040e28bef1f46021476290570c422f0435f867907aa2f9c7178981125a3a844498f59130e25fc0448bf114c22f0482b8fe10a561f2c7b38fb907f640947b79081085502266d281e112ea3eb47e3860f080a029415588cb16ca0222202d081007e244c7b343bd80161c142f58f510be23f845f880a506a21ba45f18da30ed229a424f82d91ece23541de8ea117de3e8c32289350ad20f5445c8ec517823ee41fd9057112619e48408f5917ce3dbc3e5896287ff2fd42d381ad1c8a002c1a4851f089e1a4c041825b06ce148c0528369045e36e44ae87050bd62f945f88f5106a206c43748be9098a10a428c8f6707fe2fc41b38369010a2f043f443ff97c6368c3b48a69093e0b6416b85f111aa0ef45f78fa3126a0f5476283ff17e22f8c7f080a506a22fd41a485a70ad22f047dc888f07f6415c33c82c11f4642045f3897f0f961dac42b840489db2fc43508a6910ed132e534852a807f177c7ed87fd007d0226368808887ff188445c43bd97e2223c4e1852a84b72fac5df8bf081072fc40418beb177d02165df8bf08107020c5df8bf081072fd45f28bf1013e00642d3851f0692113c358869303620ef42bb80830fc60bf410b85bf04b614245f3847f08fa00643c08081010a0eac1ed83b10b1e0aa43db425b872a07d41a8808107562f8c534852b07fd020e5fa8f511d8a169c0d68e45001636e44ae87050bd60d4c5f483bd0a122f9c28e8e2f130224b416b86210d7e3e8c1ea8bf10692113c358848308fe120423e829917ca3f8482b809f0032147c349833d0aee096c04684cb09da147c04184f889db42046d285bf1ea21ef436981371eb2261c2768e9903c116d6118811889f3148c4d544cb97de29845f386a10c1608544528673063223c43778765085d096e5f186a1042e096a1decbf51ea23b142d381ad1c8a002c6dc895d0e0a17ac1a98be51fc22fc482b809f0f7a1b4c5f48349089e1ac428f8693009213ec1a885230aee0ef45fa85a7013e2fc42bb8179035a39144ae87051d8a3d4482b87bd099605ac5f4808d010602048408bef1f462f0433c84fd17ce38bc3c1851d0c92260449682d70c4216d46d281371eb213e44c38f511d8a2fd42d381ad1c8a1ef409b8f590016257438285eb06a6260449682d70c421afc1ea8fe10da613b474c81e0877b) (ReplayFast.packedGroup 6 0x19e20d8c93517d5011681a8db91b463a147188be317ca1da41d68e4504e22fdc5f98be70a12054c7d18bef204a2fb41668e8d046e072c15885eb17d23a644ce84330e82093447d842307aa2fc453286a10e3a2fac7628193059e085c16281c9081a3d6c30682f703ae1fcc02284e5069e1ee482b8fe10e3622b4458404597ee2fcc5f385090e3a2fac1678153032607241898027042e1034022857108ae0a9c269404597ee2fcc5f385090e3a2fac16781530326072418980270362085c76284331d322f8c5f287691b7238c47d18bef17da3a146d19057031a012c0ab8fe1112e011238ecbbf17e10f1674289791286225c448871c84af095c27782e10789091e19482468f0725fc2b18897106a0a74449474b9c8a20bc5f447419b461d2c5f142099b4608245f142799d0a10cc74c8da317c609e4717820997ca36e4104471d9246171a36fcda310922f8a222cdd11b9e1ef43a0835883f72fa4187844503f5106674286d308320a3c4dd44158da61052365c71d0679121e8128bf3206a1ddc09082770c3a17944c1853708d21b7c8148bf50f06234c1e04045846e072c16682b10c4217a47468ea11126108c200827f1eb6261c19e903517ea3ee48128bf31c8a2fa40eb85ff102a250c022801d096a1b2c3608751090d205681a8bf51f72409440a8bf291c7225c44889228e972f946dc8769080119162198644890f121c3a5482f97ce38bc28e89a6902b18ac7d68fc10f051e367dc862b0bfe1d22334c6690fc9174e0d486a6843306a410c457d8ece0c5220ac41903f909e65f98e850b8e085c20a8913073e0e8c44b88350666174c2be895304f11e0e3e48777024218743a485e5208e41244c184d9163a14dc3a887828e7f1cfc272895a8e7f3ee426685dd0f9220ac40a44dd8eee40942fe83c104921f3224ec2dd0939030682386ff08ee0246145809080ef2fcc5f58be700ee0c9406044bf85ee12fa104c76904110b162198e991d0a368c5f185c704fe1b0426e82c501ca125a37cce85066e24ac219827e8ddf40ac377878d062209a439f41bd878206f44a79023093220ba0ded0290dde1f140de86f8864f064c16785810a1201c419348b38eee09dc4a488e30c490c9e0c982cf02a606c402e8326837b413c18881bc8feb415c5fb8625205226643778bf5206a1f14188896e8e3314643fa871907591e363c68bf48f8b18fc30e8311206d189681486ef0c4a0c4431f89188c4b2fd481b89930c3a40ec2f290510c491e3681b88b285431c8c150449986c21f12106cbeb059e0832249cf59204a3ee4266862b065a3f043e4877707821f3203bcbf30b022f9c2848153064a064c16785b103620724013851b09321b14249807700ba1e323e6d02517e640a437786df08d214dc3e6898a818316045f582170b6203024adc5fd07821f2440a494d865a232a166c237059925263bb827704d2253c48cc5e5209e1896312898a920f1c14158434782de10a41a34903a05211a481d9050916317f47d688b091ef14dc4c544c99eb213343158748835f22e47dc85631eb213347b787c9105e04843bb869f035e18aa0afc15f09921302459c61d12f5078e35a81e28cb7196c5f747159226177a32dc0e90e2a0f7a2dcc5b90cb507a60f481748d6f1adc25542959d3226cc14a88b291cb13d434f48e386c2408a0ded03717ea413c828904720921b5c81d84d1037923765f88bbe919717f4458c9770e911ade35b895e911b3f0444a8924830703ac35b8182905f187439f4815a05209a431186df0df3179437c48138a6e260a3e6c03d0f47187431f836120691e0e1e0846920521b7a3afd0290c451d2e34f87498f921ddc30b81210e7f179482786f99306189623485368c371894826426984d2186a377c269208118fe3d1861a8c471e8c820460f9f8e3f6a2ffcfc50bfd17b67e28fda89ab13542f645eb89aa17aa005c00b0bd5179684086228bc742042f24537a102178a1ffc0950a6d0c0631f8bf282a3006c0a84009860200221ccc0eb0ddd071e0e38be8872f0ffc5f740bb87320e5a05cc0bb01710fee3078be484370fec5f2402586d20092020c04117e9056e10d815a8c8f1d245fb43ad8d2a0eb222ac83d0c8d086622a82188d2b12ac34a418383062522327c3d50bf917de4bc8fac8b572f9c304864e8aef1be439f8576877f1d8c40a427b97de26dc2d541af8da61d2a032d03517ea3ee40d785dd00ca40a481d86df08d200f44c183bf04f6412c2fb90472092204c13543e58016256a031c06307ca07a4446422f845e09fa2d2c2371c9e1f3424f87830ebd00262d28008877b1b6441783bc8c573ee43154363870e0d8a315c62b038a3f12266cfb90bfe17ec7e2832d1f461c7a0e2c1c512c9111622288990999204e58e84d90ea1133640984cc815b3f347e78835112a02b2207c09f081e1e42412cea10d2a2094496428f9d5e0a3c7564897804600841a6489581a203741ae489181ca039c1ae48358032006c1a647cd8f9a12aa1dec83503f903c61de806481db03c40768956911b411c82480630e9a2ca437842fd87520bf43c84877869a244a433c8670ab9209625a89548c7f1c5c31f47fd9182240a3fac5d70a311fa632988c10ca11ede5348bf08f4f17647d643439c9e0d0a330c8ed0cc114fe74c853e8f071a5435b892c8ed724b44ce475f9d42))))) (q (q (q (ReplayFast.packedGroup 6 0x3ee47a88f6717da03c440c89130e860d6213ccbf70a52115c2dc425b91c2244a12bc1cb0bd501de4728776806700cc03b866517d506c65f18a710cde1c8c176404592ea250c02281b111c101de5fb85bf006501167a88f591ede09e2019cbf1046e3a140e582cd17c62fa45f68bf317ee0114019807717ca09340bb8ec50bd20ac43108f510d7e3a3428e8e45089e19e4717827113723d644c3833d20ae086410b87690a3e16047f08f671b720bfc4bc825b17d22fb45fb8033008a01dc1268be317e62f943058a69089e147c4e1852b06a20f5c14f84fb0a0e140c0d58219042e147c2c0834902b618cc156808b10060c8c12b425b8fc616d42d381d30926022c1d58faf04b6103c43b43238176215217fc43317d214747428e451b463a6424d424d97e6113c28f858117ce0c9c2d883250a020884291420d97c6182c1dc863b0585074e3c080c18a460f5a044c329012a27941ed40779fc22fc481a8bf5008a2fcc0198bf7204a3a141668e8d046e072c15885eb1c8a2fa45f18433042e01dc28e8be50112115c36f85d70c8a0834126842302ee415c7b383770d9603045dc8bb505fe0b842088f5b0e3607140e9858117d214740bb8411042e136c331834d1ece3ebc7a8891285ff2fc45f18bf7006601dc5f286a1089a1cac05e8045042e2fcc019858117c62fdc03b8be91d0a0b347468bf10866391404486df041a182c5348be50646025412d86a117722fd45da844d0aee08dc0e582b10a3a175c32285eb049a108c7b383770d9605dc762905708ae3f8481a9025069a3d447ac8f6f128607144a68faf05fe244a060ce85046e072c16682b117d22f8c5fb8033008a01dc28e8e8d1c8a2fcc04486df0bae19142f5824d17e210cc106842317ca3d9c1bb86cb02ee2fd482b8a6908ae1a8410b8fe1206a40947dc832d0bf610447ad871b038a18ac3c6848701823f043a186c288233b1417f420d8a3a175c47d8e991255074e4a680c10aee1a042a4408997ca2fa45f68bf70066011403b851d206a2fd45f98e85059a3a3411b81cb056239140bb86791d8a3d9c71785e90c4209c428b89b906ee1b2c106841117e600cc2c08045042e0b8426d8663069a368c11b8e8503960b341588ec50c423a345f4851d1c8a2fb433c8e2f04e226e41bb905717c62fc435087691fc240d45fa8bf7204a16d41968f511eb23dbc4a181c51b7210744898faf129a02240e98fa488232f945f18f671d0a0b347468be917da2fdc019804500ee14745f98bf102ee3b147228bf50cf238bc13889b90c1640d411b81cb056218842f4851706ee1b2c7a88f591ede085c2c08a690646025412d86a117722ed422685770e56415c7f090250b6a02f41a68943038a25347d785c712250c2e5f88be3099624bc541860b14d21a8420887e5085e118441f42458ace2532106cbe31ece0ddc5f986791c5e415c03b860b17e229a435082171fc216047dc85b5065a17ec10682e10cc6136c1a68f5106ee40945f98f591ede250c26484930dfe3eb43f98fa4841b0cb41388be30c162fc453486a11fc22fcc2c090251d0a181c226844906461cac1858095017a1d2412d834d0d3e1fac2e3871a82b7056c319405b800611ac170805a80ef05dc03b40658d020f1a022cbeb177e2fc2019cbe317ca2fc40228bed17ee01941068be9006608945f98571089e147c12282190b0a0edc0fa4279892e25e2106c2371d0a072c16682b10bd63a344ce824d1d323a842198bf300ca2fa4022851d1f462fbc5fb8bed1c8a3f84106860d1c5e1d2c13888fb08460f547a8871f1eb23d9c82b8f6f093a139443e8ec501a63eb44bb84dd04f2177a24ecf591ece3dbc4c38fa30e3e2fcc1b08bef204a3ee40bb8ec501a63eb43158fc104f21ddc39f420d97e22efc5f541d784d621b43a88161106101965f78be317ea01944d88be503ae2abc5588bf114ca2a0c5b68669107d075e5f48be3008a2f940198bf500ca2fbc4d88bf3042e083435181d70ae22fc42b48a6515062d945ba8669125e122c348877d0aae11840aa849d0b8a19ec17088b683af3e8c74282cd1d1a08dc0e582b1133a17ac12684331d323a8410686a51126108c1ea8be30d462fa40228be517de0194272903517ea14748128fe120ae0bfc7ad81d70e363eb446581d285ff3a1472285c70dbd074e5f18a710e86182c823904906162c6440687250c3217141a785870ade228c45f81d2841b2fa45f1804517ca00cc10b8bef00ca26c45fa820d17e215a454186a116ca2dd4497866909161a4423084bf0939083611b8e8503960b3415885eb1d1a26741268e991d422fa45f1804517ca00cc10b843317ea01945f784e5206a3e8c5fb902514e205dc762820d11261d2c21183d504fe2fc47f08f5b0d42415c38d81d70e863eb4465830b0b8a12fc0d382fe897f2f8c2e284bf056d125e4a186e5083902268128bf31b462f8c13885d70f0625dc46584dd208e41242ef8b1d1636136424b85cf011106c60bf8891092d01965f782371d0a072c16682b117da2fcc02281b102ee3b1431085e91f7240d45f4851d1f4640947468e451d3210cc750889308460f5482b8fe10dbe171c7ad898703ae17fc3e48f5112f218ac40a8777115a0484717861d041201922c2cbf308ae16140d484d283632fac5df8bf0808b2fdc5f98bed17ce01140d8860d889e) (q (ReplayFast.packedGroup 6 0x1765508b0b022e16bc43f81551251011e7e08beb059e2fd481a83110c2e048482786cd05be40a41e083f70ea100d671886951d0a1c6423d402d869e0e82013cbe300e20bac5fa857501122fdc44d86a3081a0bdc5f58193059e00245508bed115a04b401a8b0b004e2fc45348be515060e944e1805d16ea05543ae8255107e025432f402780ea05fc238854f17da15d40aa87f104aa022c291836b005a009c0e481d109be0404023826305f901d65b28060806b04b40388beb17ee2f945f18bed115a408c7a88ec51b4608dc74281cb011238c415886211ece22e47f0800905d62fd4188903504ae0d4c35f87691b720eb445d889b0d46103417b819320ae0b3c01a8155029a173c31c805d1f720cb42fd87c90c2e10cc4498f591ede250c31587770242413c36682df205203c4489827f058a1c9a02ecaa117e22f9454181c316ca2ed45dc806111d20e8201ac4710aa2153c5f28be317da2fc453485750d4600243f8825500ba025404580350cf6148c1b5829909be00b401381d100ea02a45508bf103862d940ba863707b902a6080804702e60bf4002833b0151070e5f28a830ce902260388beb17ee064c0048be301120bac5f787cb038502260448bf085d72fdc4c98bea83cf2fc44e184cb03870d440ddc3f517d902260388beb00120f446d182371d0a095c7a88ec506a62f8c0e5807117ee2f941c581bb12e61afc3df8e5b1d1a228c3e388ab17ea002459b876911361a8c6dc8beb03260b3c5508bed115a0c547d283d50112243c7224089893e26e404480dd01c62d943ac408997c63d9c7a88f591ede2fd40048aa1166e079c18a902311722fb42ba8fe114d20c4481a905700e210bc3e080950b9609542e781c3128608442a882eb154229a44e18a8316ca2ee426587370a8e24e40448b0506390f465f185db01f50e864878be885d73ee4266862b10321f243bb826905d50e2e2ba8be314d22fd40048b370c1601c45fb8be511361a8c5f582cf0b2202543bf825502aa2f8c53484490c0e2d943ac4363896614a441343558db20d72185cbe314d22f9c35084490c0e2fd431b8b370c161cec0674071832201c2175c1212052413c36682df97ea40d418886dc85372e1447c8b3715420df439b85f30f660ada13cce2f17ce3d4448a8913096a1b642e740cf84f22f9a038cbf1177e2fb40678be51ea2368c11b8e85039638bc1588ec50c422f8c7b388b917e21a843b482570be21afc5f5800917ce03ec5348bf71fc2408c59b8993025a0cb41d48bf508ba36e4175807108da3d643658607089a11247b7872b0e9e02f47d283bd06b21c7c4a185fd1f5a1f244bb87770fea0f0440c85df1f72244c14d82de85d72f8c0048be717ee36e4096845d07522fac4c9859f1ea2368c11b8e85039638bc25582b11d8a18847b388b917e21a843b482570be21afc5348fe11d1a2fa4722851d04e226e47ac86cb1ede0a6c266840f0f921074164829f0c561ddc3fa429b97ea2f8c5f88a6917ce2cdc3058a8313862e9c0e78b7509da0c2c2ac81110d060d5413cc3d10ece0c6207dcbef10020792067cbf701f615c4067845703222fb420d84d2823329a445e895881f700245f48bf117c629a45f38b370c1624345f280fb02322fda07dcbef03ca23e45c2874315561d843ca83a101f615120f2cbef06b607943e54007823e001c209420f885e2c5c107424d85d62faa107c94b085d013e41a829b0f8500ce0a582210abd00766d180710f7a3a1471784ab1d1a2f9c4dc801d01ca0ef200ece851b4638bc2558e8d17ce2f8c038873513710026004824d17d500265f9800917da2fdc00e82230c1900761078835003600646d182371d0a095c7a88be317e600cc5f68009009e0934762835311aa3d9c0e58e2f0562188445c863914e22f945f886a117ce0bfc00e8bf70b9215c4112827903220da423e401da0ae2fdc7f08769003a40946dc88bb00e23d642668f6f0f92250c31587770f9a171c14f424d977e2fc2107cbf3001200cc5f68bf7089e03061dc8362809f2fc45df8be3006600245f783db17d62fc45f286a117ee06845f9844f17da0d242e48bf114d2013c2c085310446335c20d80c1049a22f42ad84290116182c10783090716149a205c3490b3613021edc3db177e2fc21edc03317d600241dc800900662fcc5f68bf7089e0d8a1dcc5a7042e0bc40b4828b128d0dc61c3887102e50c9e5f186a1119a3012038ce851c5e0eb403842ff90fa2fac111816285bf391c47040718866224a01ac05d17c601c401a860505d90b264a18979112e224420588e084471f843d740d39ece082c36d80d282c72fdc29481a117e20f5c66b8351099500260b18beb0fc2058c5f58009044608845f6803317e603065fb8529034203020b1cbbf17e100260198beb00120b3c4cd8bf081333f04028c835124900267178da31d0a2f8c5f2876917e600cc5f68be71b720eb47b38f511d8a08dc0e582b10c4222e412b83530a2e182c5f5903517ea40945f88fe114d21a845e08cd7176a2ee45fb90570a5206841eb835106ce0da427684cb061229ec0048bf117da00cc5fb852917e62f045f581a107ae0da422b816280130bfc21982df13360024236889305a60b243c386cb1eb213247b789431ef60e8c1ac83710132014434d42ff97c615dc427841282c715c40b184d2853f) (ReplayFast.packedGroup 6 0xe5c088882903261d8c17c8061174e2e7c5fa851f1182131c31e894102ea1c0c2c9405984462fb45f18bf301e60b7c5f8827b17d62fdc0c9805908ba2a845fa83490b4e147c5f28629072a07d41a883ab014a1dcc276405997ca2fc40138bf3170e04745fa8fe117c603cc16f8beb02462fdc0c9905714d23b147a882371ece05840138be31ece2fc45f980f305be048c3b4811d17ea0c4435590351fc22fdc82b902306a213b402c8b371c623d447628da3046e12ac4d986211172222435f8c751d322fac6dc86951d42216c7ac86cb1ede13244a181a31ef6225c1ae85cf1c8a0dcc0be815d05e218c20b0c1df1c8a0b3448388890c421afc45c816105322cd45978cc3031219b41cb81390e4613b445082ed151229ec309402980520be20c4c87517e62fd418886ab206a2f8c13d832d1f7229a45c39023099e18dc1ae80610c7205542fd87490d3e25fc7d28673136e0bb441b83c90251058643a8bf3170e2f8c3288059072e13b202cca7b151221d43558be314d22fcc5c389610ca210bc09c84550b26228445486010696018402c88c6823b2f8c5f980f305be2fac5f8812317ee064c13d8b870a3e2f9443a811d02c20c242768351072e1ff20b0cbe517ee147c2d3834917e62f8c44780a502c2147c1b485230fb6059c43f84c1161a05220b0c8c1072a19440f68188823b2f8c0138bf101e62fac5f982df024609ec5f288751d323d9c5fb851f0b4e0d247f0819320ae29a45c390231d8a3d4411b9037036e0c24218842d09da0d441cb84350c8e23043a6850d0602047425b84d502d205841a98e45059a086c4838ea10c42216c35f88b91eb21b2c7b784c9035e250c7d286af06b906de5f28bf70a3e169c1a48beb03262f8c44780a5030a0e540f686870a1e09d432984b711820c020c2c5a706d2148c0b3898e82471a845f240f397da2fc407989c317c62fac5f98be9030a29a45c38223036e2f9c452860b0eda2cdc162854317ee14a417882bb08921e942d5875917ea19f45f28201018a18b409141b797d62fa4167875281e7088c5f58be917e22fcc0db8bf515422e1c1788be3030a0aec16182e1059e2f8c5348bf317ce1db459b87a5089203ca0dbc1b717d616fc5fb41b797d62fa41788be317e606145f8888105760b0c5f682e10b4e2fa40b48be317e629a45c383490a622f9443a865303a22fa45f18beb17e60614178816903e6071c1a485a7036e2fdc1088647060e0dfc43c41d197ce1db459b8bf70eb21e7425b845d0601068e4a189ad039106160d1818503a1079e1e0884302fd077e3838bf717d61d540d0852905c21fa20c4c50f02730a845f14027804e2fc45df40b983be0ff203ac5290311016647686968057135c58d8138804f06440138be316ca2dcc5b7802b17ee07e45f18bf114d22fac0c9890d00ea115c28484fd0b6a016203acbeb03260b2c3558bf517ca2fcc03a819317da079c05c41f997ce2294305876507022f9c5f18bf117d6243432e85b517dd00ae5f5802717c62fdc0158be703f22fc4486865d08fd07e60138be300562f9c4528bf716de06445f9845105be2cdc3b688f317d21a6c3518bf114d21e9422485ab02e900ae5fb8b7317d6009c01585b503f100ae0c88bf716d62dbc5b9802717c600ac5f8890d042a2f8c5f88beb032624345f687550a520b840918be4842b2fa45f28be317e22fb45f983dd10ea0d441cb81751082073a0fccbe317de184410a418784661a22091cbe317e229a45f9833507ba21d43298351022205d446088f3098d00ae5f68be317d62fdc0c9819117e224345dc8bb5004e2fcc03a82cb16d62dbc5b98b6517ca21d401580b917ea048c450818717c622845fa8be517e629ec1a5885900c1061e276839705d6133c31b8b2f025209bc0c3806082472fd40138bf110ea2f8c5348bf316d62dbc5b98b650ca60bac26786371986048c03085a3115e1d8c47f817107120b144a2838480572fac5f28be303262fc44868a6917d200ac178834f071607e41a883f481730ea42cf819308c6239c1e88349042215ac09d850506be254c05c43f58612156a1c0cbe717e6018459b838087bb132c5f843bf97c619540ba863711e604cc2f083bf15a50a8633682a087b72f8c3dc866d17c6411c2bb847508ee0bb21e8c5650b1a239a03acbef0ce601d21d0c0a710510e5e5f18a6908aa1c8c08885930ec625144a087ec871714a43aa88c105c2194c175434f97ea05a4390433b9d42216a19cc31117e50c76054877685d72fcc5f187b70e0e2e1c32842df8b2e2f9a162cbe30cce0ce20e8c53917cd07266d18be3128625e422281e0804f064401341838932408a0bfc5df0fed02a6196897681130cb42fe40459ea23d647b78e851b4601145f1407597de1eec1cb4027804e2efc5f840718f963e9202ec0e101da10da023cbe317ca1da46dc8da31d1a060c1fd40279d8a368c11b8e850396022471882b10c423d440388db917c62f943b488bb006a009c004825706a61afc7ac8987067a2fc45f78a7111f23e8c5fb8beb03260b3c1ad87bb170a2fb47b380950cde229c456804700ba2fd4231884110fe2dbc1a886ac808f2fac45690231ea23d647b78fe114e223e44c38bf711361a8c20682f70326415c167835d12863eb4023802d05b9011e7dc84cd0c561f243bb804708c6210443f835101e9))) (q (ReplayFast.packedGroup 6 0xb40e184cb06a2011c28482ff075e0f5c01d8be917ea0d8c5d38136808f3d440488be3004e2fc44e18beb17ee064c01582cf0c2a1a8c7b38ec5046e3a140e58223008e0b5c31088b904ae0d4c35f8be5099624bc1a88a69018a103417b81c3005a415c7f0800920463a64219899b1d421d045f48e451126034c13f86df1eb21b2c0e2805d15422e9c31b812f00b2408c7f08ec51ea2368c11b802b1d0a095c1a981cb17d60b3c5fb8193004e088c02382d70c421afc0488be317e2270c30a86a31ece22e42198e991d42224c3658f5913361d0406981c5001229a45f280c5099624bc1a8827f00ba103417b81c3005a18dc09780890f922a847228be905ea0b2c3b48db920ae191c25281230a1a129c254804f12263ebc0548777065a09f43128383078205fc11f8fa51c622e141be4059a06a073c02c81751f4a0d8c5c288f9118214f209bc1cf02e904be5508bef06b62e143e983e700c101762068beb05ea064c1659023059e0bdc0e1802d0e9a415c4e18f5117ea40dc28f864702462304286845d00ba013c12240919d8a3d446d1823700563a1412b8353039604dc16682b10c421afc7468e4517d23f845f58bf703262fc4167802717c62f946dc86df0ed21c647b38f5911720cf47b784cd1d320f1421987410c5609fc0af816302a6142409c8be30d423ee40048f51103203c40d8891306b2225c41a8091025e055a09cc2230272415c0b04163805600240af83111ea2368c6dc8be317ca1da47428137059a3a345f48ec51c8a1b7c38c8f59046e072c1588621004e3d9c45c8f6f078a18ac12b83530d7e0cf42668fe10eee09dc2198e990e8209fc5f886a11f722fdc5348beb204618fc111840d20ae0bdc2f2898b0a6e11a48278623205220640788913112e224449189151c621d0c14d4161a06a05720afcf511b4636e45f18be50ed200ac7428137059a3a345f48ec51c8a1b7c38c8f59046e072c1588621004e3d9c45c8f6f078a18ac12b83530d7e0cf42668fe10eee09dc2198e990e8209fc5fb800917d62fd481b803f2046048430e822320ae13242f2904720921b5c4c584d10b9e14dc48980f1120504e62278678826f088c5f582cf0ea504be04a835a81e72254087405d97de29c44d88b8511f20fb408b805d05b9013e44b88350f86013c2bd87f1126605343f7409f912e013a02ccf5104163d6404487c900b200dc14786d704fe17dc4a640599ece034c7d6897711961ddc08786f9037a20d438a402b97da2fc40158137013e01645f18be7114a29a430582c5079e04444e180f317c901660c4805881e7132c5f1409f80562f8c04f833517c9027e0158bf113862f8c5348be5018a009c5f8802b026e04e40af8beb00b22f8c534809f176a2ee4111872f17ca05847188ec51ea2368c11b8163059a1b1c2f583531b721da416c82d70c421afc7228bf7032619e443a83db206a415c5d389c31fc2132c7b38351125e044445c83eb105221cc3be82f917de3e940978391170e0f540be820f204a15244a686811f5a3a6407981a30e8905865d38be30f4a05843f3890b041e168a0d1ce591cb617bc410881b071a12bc014415f80b22fac04f8bf482732fc45f186a117c904de0158be300b22fa417f8be4813f2fdc22782230cf100ae5f6805917e200ac5f3818917c629a4452860b058a2ed45f286a110ea04e43d2872919ae2ee404f887b0c922abc4978711063610bc371820f16661dec3b2882d064d027e0138bf120ae2fdc66b822300562f9c5f2858f17de0cb47dc8fa51d8a3d446d182371c5e12ac36385eb06a636e45f188bb07320b5c31086bf07aa17ec02c86a110ea229409c87b914d21da40c4860b058a2fac5f48e47034214a47f083d71ece0d4445c84ed026e0c2434f809f206a05743a48819204a2e1c5508b371d320efc2d286d90e89027e5f485290692169c0b4844f005e057c447809f06e104de7178be70e3e25fc1aa8136831300fc5fb417d9ea2368c5f1897f088a05f208ec97f0e3e225c44889230a7d00ae7f0811d1f722f8c5f88a6900b23b145f580271ea208dc5f28db90d4221d47b38223176a2ee433c8bf720ae113c0c9903507b6062474c802b17d6088c5fb82f1081900ae72282cd0436241c4448ea110b618847ac86bf11723dbc19e84cd00560cb40d18fa50e3e1a7c0ae8749103240944a188971122248c0e48e31114a182c1e78161058a1982015cbe304f600aa0d1cf51099a3d6445c844f206a321c0a98be50b1e38c45f1867317d6064c76281b105da1cac0d18979035e25e47a880f1122602f41ac41af8c5625220d1ce4517c62f943b48db91b46078405e838283132fac1118bf717d20bc4206417d846e12ac363869505ae188438f897f11c604da0b0cbe314d2229430582c510f505763bb827712920c443e6411d80b200fc5fb40f39d32368c6dc8695067500ae7a88f59130e13345f7858f1c623e8c81a8bf517c61da48128da301e620548239049005625e2079cf51099a3d644c384c90e9225e45f187691f723d446d18bef1f46163c38f8e310d3e10540f0405984462f8c5f980f305be04745508bf508ba2fc402c89c317da048e5f58bf70326147c1ca835109962f9208ec22317da2f8c5f980f305be2fac0138bf100b2048c5f289c317c629a45f98b8710ea0cd426580c517ee2ed45dc8351125e) (q (ReplayFast.packedGroup 6 0x253c30e8075130614dc04880b302b61b3a0b0c15d0a6d057e03a809110250576090809082b7060c812400b819e002a0a9c1d900150546382800a819f033c382414f81821c1209cc6e90a3104de44b8835053904d630c830c81d31ddc34f85ed083203a2099c3d31f4904be02c885d0e3e3f347e786d3084a14fa02dc4830f4d013e027886f00b5048e4908a3d0bdd04664358b170ab904061b090350d9d03ee2298c9d0a2103ce37f84890c3503c60a7870081d3120c3d38fc081a70cb402740cf846e1adc16640c184a20a5c1a1403da0a200f2059d0510f69029682785e28123413c3da4089a052189a03ad0570bc901c682b84a080bb18e42ff405b8bf217fa02cc3d50bfd015631c85fa809f17e42fe404d925a0b5a025c5d912c9011e2ec8fae808b250c7d7403b83a62fda011c02302a100be0c28bf4805b174c5fb402b9016203c4da402795421f4200ecfb9065a1a7a004cbf1177e002410b8bea801300245df8bf08013088c5fb8bed005a2f9c017851d008e3b146d1823700563a140e58e2f056218846dc8be3117600747a88f59130e095c1a986bf067a13345f28bf100122fac013804d00762fd481a831120ae3d9c7f080451ea200ac0168ec51b722f8c7178da3117600747ac8f671ede2f9c0178bf1004e2fd482b8009206a147402382371d0a072c1588621130e095c1a986bf067a13345f286a114d22cdc3058beb03420bc4236820d06321124395876706ba02f44a185c7009d01167228045009618ac0788948809f0a7c315815c809b2f8c3508a6917ce2cdc3058bef01f607945c287f3007e2aac3b0879506f2211c488403b9ea200ac0168ec51b722f8c7178da3117600747ac8047046e3a140e582b10c42261c5f3802f0a3a2f943b4803b0a3e2fc40168be70c922f8c350802b0012034c5348b370c162fac178846d02d20c642c880cf0c0e05543b38761026a090447983b3026605940b885a102320d440bc89a308ca04040ee80548077391447089790c56095c1a986bf067a13347f0877704ee009c7b385a717e219243508fb90012034c5348b370c162fac1969057009a2a8402580f10076189437781a903560654811826b085218cc0ad891b0b0217740bc808b014a0aa47d281710b960cfc5c287f30ec2016c488404d9ece3d447ac898712f218ac2669037007e22cc81180f1053e1324489801901e5012e0158da3005a38bc6dc8be70a3a2f8c5f287691d8a23842198e851d3209e201dd057065a3ee4078804a805f2fb45f48529005e40d45fa8beb0342391c0238ec51b4608dc0158e85039600b471782b10c4236e45f188bb003a3d447ac898704ae0d4c35f833d099a2fc45f286a10ed23ee40048be714d2009c23684490c0e18dc7f08f671ede0b24315877704ee415c0ae803b103219641eb404b8c4a1bbc811826b075e17741a88070805f2fa45f5802b1c8e011c7628da3046e3a140e5802d1c5e0ac43108db917c622ec00e8f511eb2261c12b83530d7e0cf42668bf117ca1a843b48a6900122f9c013846d077211241de88e112f218ac5f68be90a4200bc1dc841f17c629a43508be708da181c2248fe1053e1ddc13b804d0c6e012c82b803a809b40dc82b89488097113c060404797ee088c74c8f51005600b47628be31c5e368c45d8db9003a3d6411b8e8503960ac43108f6711723dbc5f2876917ce0024013804b17ea2e9c5f88aa1009a0c2c2368e4505920714048851d17da095c1a986bf0d96415c219903513862cdc3058fe10996011c02e835112360d8c0ca83d6809b3d44015802d1d8a2f8c7178da3117636e400e8f59004e2f9482b876900962fd481a82371d0a072c15886211ece22e45f68be717d2391c17f8fe1009d012e74c8bed1d8a3d446d1823700563a1412b8353039600b471782b10c421afc7b388b917c622ec6dc801d0d96009c0048bf1009a2fa40488f591ede2f943b48be71c8a0b240e28089065a182c59b84330a3a147c5f589c30446132c1a885d31fc208247d780a90eee09dc03a81ab032a10a448d805907821fd48118633089e056c0258555055212444344075865a415c28f8b37072a0ebc22e90230c4a0f040bf80590afa3e92026cbf113862f8c5f284cb06a22ee411186a117da29a40158009005a2f9c59b860b17d6068417f88bd08ba0134178846d041a033c12088f312ae01d44d08882809b2fc45f589c317c62f942658223117a11940158009005a2f9c5f682ff01f60d440d086470a3e174c1118beb034209341a4851f05e205a42d386f70cfa266c34d819d100610a405982d3009a03a4142864b080d034e59b88ed090902464e18a6917ce2cdc3058bef03ca237c02b87610f2a286c498405d89563a347508893046e072c15886211ea23d644c3825706a61afc19e81c501123d9c5f18be51b7208243b48faf01521ddc13b8059065a06f202ccf511b462f8c2ef823f1f4a1b841ae405797de2e14273404f9ede3d446d182371d0a095c1a981cb0562188435f833d05920714023d02300120c44023902300122a841888f511b462f8c7d18fa5129a26c45c288f9040e218c35c8faf06ba213412d40479f5a232c4a6805680770c447dc90230c7e17944c5853708d2413c3119029103223e404b402d97da2fac5fb819317e200ac167800917c602444e182230c2a103435182f717ca) (ReplayFast.packedGroup 6 0x26a44d2852d010a03c45f2412f9f4a04bc0c9896b01921f6c0a28bec825f3d4476281af1c8a0f941a98e991f722fa428e8e2f05be07346d28985019e09c4158876b0a7e1afc5f2812f095a36e43988160809b046c08c9037065a032c8118bf1177e3b140198b8717722ed466b8b370eda06bc5f4851d1ea23f8472281750e9a23cc0fb853b027a09045928b1f0c16180c6d2862d059a033c005808506a63e945f28db90e72127c026876b0a7e05020a2cbf5028a2fda0b0c16303c2120a0afc7db17da051601783f082831afc0b0411b82322fd45fb822308c6264208cc0cb17e200cc5c38bb9176a335c5fb8b370eda06bc5f48aa10eb21cdc0cf8609101a23b45838b05023206bc5f4880d0c1202045df822304620ea42cf807101920dac2ba856082332f9432486190d6620a42b78b79134a2b8456b87010661032e0198b8717e2335c5fb8b37035e2fa40658bf7044603cc5f640cb81720f3c01f8bec818b182442340b997de080c11c8a6111f20fa2042ca610cd627d2038cb370eda174437d8545034e021201ecb9914c223e4121403384462fcc038803317ee2fcc0e4803d007e2fb2038cbe7014e2fda01ec1af17d201c45f2403397ee088c5f98bf103c62fc45df8be517e607945f8822317e640940e4803d17722ed466b8ec50eca06bc5f4880901ba038c3dc86c114c23d447f08e45079e2fb47b381811c5e07344c2870502a20d4c0658bf30446072401e8bf119ae2fb40c08bb916de2dd45b58bf30b6a0a040d78be9079e1dec5c58bf114c22fb406280c705ca032461981410b6a08c40d78be9061229ec0af81a70f56084428185070066147c0c38689090205b2019c8090eca1dec08c803305f62d04588859480670ba417a859f04621b542b882ab0066052c130827504be02543b88865082e046c05c41418ab6122c1a8866b110a0ca409f824b126e201c58e8571038d031614081af018a069c1688312819707447d18141018e0b940648db90a36260402686210d7e22e40658351022219ac29f88850db61c7c49f894100ee151481a851f0a29032e5f48f671ea21b0471781cd130a3914382804d0c4222e40a883530d7e3e8c5f68bf10c922e2c06e80e30f7229847f081d70196156c17c8a7b0a7e16a40af86db0e3e069c1088077206a147c1a488cf02ce08b42af8481098105060d78be9079e1d944048bf114c20514088866b110a24fc4a083190a8a0b840a041459ea23b140d78e451c5e07344c2815106a61c145f48f6710121d943bd811917e219245c586c114c23f840eb82950c421afc45c80cb028a0be429f86db05a20c4c0d381eb01f6227c578852f03b9079601f8bec83c72f9c5df81df83022fb203bc04f1f7201740d8883500ed05060d3831281972fc45308be90c92075c40487650ef604645c588290ede211447580cb0aba0fb43548b1115b2050460287010662170437e86f30ab5075e5f488090eca1dec08c83cf17e22abc179870b03c6156c384870d14f61bd45a08ad510ce30120e8cbf301e62fb20e3c14b092905b60b3840a82bf2fa440487650ef604640f580fb16820bea0a2c9811b7103165f4823103d602140d581a90ae2134a01ecbf3018a00f45fb40c597ce2fdc053c0a717e22efa053c18117d9022618e81b0807b072401e8bf317da00fc0d78be917ca01c61e78bf1135e29840628071079e2fc44d78a61018a1af4053887a80e320f41d0403d97ee2fcc5f681771d8a00fc7b385bf1f7207248128f511fc22fc40d78e4517d206045f38e2f0a3a07344c28705103e0d4c66b8b8b079e3a6415886210d7e22e45f28db9037a146436d80f31f4601c4044878306ba369402c89250f923f042f6877702be2fcc5f680f31f4605dc6dc8be5042e06047178ec51ea20a042cf857103e200f41db83b503c21e044aa81450ff5057e0af83c110563f342ee891d12261cc40f040f3842e0b440bb87e301021e043d587fb08b6071a044ca610ce61a8430588a505460742038cb8b0ce211540b6403d97e62fb401f8f671f7240941ae89130bba20ac3af87a3007a40d41b08349012201c44c586d12096075c044403da04a2fcc41586cf016600f44c586d101e6412a0eed03500b9074e530892f11d60db202ecfb90eae01740d88777003a17b47d1892683a310bc47a41c997ee07245f641cf9f720cb422341c98b7e2fc45df8bf317de1f8c04087810392116c11687ab05a2071a0e4cbf317de1f8c040878106f60b4418941c78066052c13087a8838b2fc41ee83350221060616a81930cf2063c189845906f5047e2098181023d06f61288e4517d22f9c717851d130215e20dbc77703632fdc3e480a4835f2fdc2df88dd17ee085c42f41a397de26dc40081110bcd06764bb84c50c1d017e5f882e500be2f920cac09307c215ec32d41619f722fdc42e871f02c10626241804a830b36e4075882517c9060e5c3802682ff034c3e48925063a02920bec83d13962de2090c78106250296090863f0149058e1968fb90eae00743bb8277124a058a0b4c419026e1f7a074c71f00b21f2430b8075130614dc04880e9024104de44b8891026e08ba0b0c7c902c1059602c8fc10d3e1f241e082b502bf1d7c0af41618c2e007403a877702c2262a0b1cfc10782088c0ad40a58122029447b415f82b6057c81a83610671057e134815e82b7)))) (q (q (ReplayFast.packedGroup 6 0xf67a88bf1177e3b140d78e4517ee088c0178be712d636e4128815106a638c44c0814f00162f9454180c905ca031c0198b8717722ed466b81931fc22fa41888ba7074a2a845f68851031a1eac81182f7007a088c0178be717ee2fc45df896b018e03244828bf6807b060c0be8e99056220ec41481070c42071430f8fa50d7e36947b38105091e061445c835d00c2216c4bf81550db605fc81a87db0f0a0212005c02f17ce2fdc0c9822317e2002c01e80e701c603745fb8223177e077c267403d97ea2efc4b580c70192057a005c02f17ce2fdc0c9803304462fc4024805517e200cc0178be717ee01240258bef1732088c0058bbf154240d44b580c701921f6c03f400b80660c445f8804917de00bc5f38bf7032638c41118f511fc206bc722835d177e335c13d8ec503be36948118041019e002c138829906a62fb47b382110bea0a0474c82b1030a188442d803c80ab2fd45df8cd712d6077c06380c900821f6c43f8bec80972fbc5cc8657136d00f645c803c809300bc5f38bf70326088c5f88081177e25ac064808917ee088c0178be717e200cc5df896b01922e1c0408aa1009240d43ed807e80933d445f88033005e2fdc5df8ec5035e39141118be71b7209440a88353029e012415886210d7e3a641888e3113022ee45da8cd7065a3ee40c982d51fc22fa410b82cb0f560bd40258bed1ece060445c90230f42062c038805500ba06c436d87770a7e216c00e8e591cb6061408e881b104236947d2850b0fb1012e7a88bf1006600bc5fb8bbf1d8a06bc722822317ce25ac6dc825102a20d4c0a780490562188435f8e99062238c44c08be9009614fc42d8383030a018c6d2408997ea1f6c0a28bec810b04bc5fb407f97ee064c03f8bf7045a04bc5f6407f97da169c5fb851f069221fc0fa814902ce2c3426040718b9e027c3e1814d0af6097a031c0d70179013638983c680973d442568fe106ba012c811805d0db63d9a025cbf703022fb2024cbf1005e2fdc5df822317ce25ac04080c9120901065f78a6111be23e45cc80b91556131a01ec6db00b900de241805b01a60222017c033006e2cdc1118bf1177e2e1c017803317e200dc07180dd17ee2cdc01e822317da03cc5fb403d97de080c53088f9071e18b433b803f17d900be0428bed0d562fd42d3808117ee147c017802d007a1f6c06484f905a20c4a01ecbf517ee147c01e81f50c9a1e0419484b8807b2fd428f84b0806f01c45f8803317ee0104025804d17ea335c5c38657177e2cdc3b68223035e2fa45f2864908aa1b9c316817b10761e54182816b006e25ac064837b05220be42d48118806f3d445f88bbf1d8a06bc6dc8251052e2fa4019876d170e01c40208be5111239140a782b10c421afc59b864908aa1b9c3ca862d060a05ac41d8e9900961a04541902317ee013481b8bf5007a3e94068803701ca1dd466b86570aa62ee45da851d1fc238bc16f81bd1b4a224c0f0871f00b6193c054877700c600cc038804100962fc40d78be90eda2e1c5f28bf7009a2cdc32484550dce1e54316830502d62fd4231859d00922fb2031c1b105f2043c03185a9078e2fb4172802501022632038cbf100660104025804d17ee00fc5f6404d835e2fa41d2804d17c9012e0388bf50b4e012c8118bf119ae00cc5c380410cae02041968fb901ca03443ba8553177e3b145fb8b370eda06bc5f4851d04463d447f08e4517ca36e43248455052e09440a786e70c5a3a64158888910021e5418286211f4a05ac35f885d0f9201fc4b580c9131e2fb203fd03717ea0cb47dc8bf71ea239145f48e2f05be06f46d2889303c21c7c02d801d1f821ddc1e0899302b501c60258bf100662e1c0208b370eda06bc5f4873711da2f94026c45510f5012e5f8803317ee335c5c380410cae088c0798bec80832fc45df8ec517722ed45fb81af17d2147401982231ea23f84722835d0196408c042804d00e22fd481b80f101c20f941a9804b05aa064c4b580c705ca03245f28db90fb62a0c324873104a2053c15886210d7e01040d78be904462fdc4b58be50c322fd406380c90fb6064c5c38b370eda2dbc118859d08a21eac47682f70d0a14cc34186e70d2205ec18280ef06f605ac259807f1211010608d8fa500820cd434187d71b4a14cc031849f05ee14fc16184ad0e3e08b40bf86db025e3d92020c1af17d22f943248b87166e1db4373862d02f620ec3ca830506f60be40b585a900822fb2025cf5117e22efc76281af1c8a088c0198bf7019602140268bb5177201c407883e506a63a645f4880d0c12038481b902306ba2e1c59b876d0a3a3f8471782df0df615140e68da505c2069c3cc8795130a033c13883130dce0ac43b5853f05ca20f435f84ad17ca36e454187310d061af41e3853303c23e9403182f70906012c161823102fd04be28f81f482372cdc3b6881d100209b43358b6d0cbd04660208bec81e32fc4111803317ee2efc5da8bb9019602140268071170e2cdc3b6817511e607dc29d845d0e2e2fd45f683490d6101c65c38b370eda06bc5f48aa1174e0e943ac819f10a21824406807105ca2f94541887b0d6625b2042c20303450136065835d17e22efc5fb803304463f840d78be9010204645fa903702360134070812f0c122e1c5da8cd7166e1db453088f9100219fc076853b037e255c5278a570222) (q (ReplayFast.packedGroup 6 0x65a03ec42d118901ee0d38797057901e674280a680c32a0c3eb404380122efc5f58223021a064c7628cd717722ed4008801500160b54742804317de10cc487821717ca36e45f48e4504a203bc07481d9056217a43108a611d321a3c449842300c211bc3ed8bf5206a2fcc1888ec50c423f845f5800b17de3e8c81188df1ece01a41bb807917de2fcc47c8be5170a2a0c0138145174e23a421c407980963d4436d406184462efc5f5804317de29840c98be5042e0b544878be901d203bc0868bf3170a335c5dc8bb5002e004400a819b11f2237c5f6811d17ea2a84082853d149e23a2021cbe5008601f403c807b177e2fac0c9822300c213dc28280f30016024c16a810b02762fb2021c07d0642088c030890909662efc5f5819309ee141400b8015033603cc005809305aa04345f980111506243c10b83f902162fa407780e917da04745fa8aa110c2236c047809b00860704464409b884e049409580de811f070c4a8407d80c212e45f64061977e2fac111810d0022005422e846f00fa026c05087db17da088c5df8beb032610d45f98bf5062240d47f080f30016024c74282d520463b1466b8433121e085c1fc83130596042c5f28db917d2391407780bf073e04c4213813b04a203a40ec83d915060ac42f486211ece145c0478ccf1d321a3c4498377032a23e47a886db08121d5c06983e303621ddc0ce8045122609fc2008da501b21de422585ad00c2221c0ea408f9506109c04982d509da017c53083df011e108405788c302e5043622c86ec82172fac0dc821712a61032006c00d002a170a07fc75717ea40d4188817e81ef0b9435d82bc81df0b9444582bc81d30bdc45a87aa81b70d5c3aa40d58f76015a02dce45130200f45f4851d0b8e016a053c925026e029a066c90105660a640ea40c385ee22d418140b78c6e1b8c0ba877b133d02d65f98b370e6e214c3b3839a80ff2fbc1ac834d143e042c2c184430d3101a62198e851d8a18846dc811b0e7900de0c4803680ab3ee400e832d10ba06da015c51f0d4d003e5f68bef0352002c110812f17e226dc7f08ec51f46005c007801305a23a14015806900aa2a84009800f17ea1f6c015869280ab088c0058221035204bc3d582f717de2fc416882bd05ca2f9400b80130f4201544db8b8504720d6c14c884b02aa097412a80b5016e16242c5824f077623e408b8a6111be14f409e8175001e2ee45da87471022050c2ea826304ca2fa45fa878b0c321acc342879080d33d44530806903521e22034cdb9052e3d9c0e585eb06a6088c30a806904220d4423380670a36043c02f80ef206a036c81183111c6218bc6d280d50562373c31083ad0332145c45c80350f0601fa02ac017001e004c24680ea80572fbc0d4800b044204bc168851f17ea2a84015829909c2137c15e87ab00aa030c0b5855f02aa0c52061c1a9001608840978bf10056137c27087ab01d20b4415e80550a522fbc259851f17ea0a645f282f705ca2a845f48b8502f603dc06180cd01fe186408681ee81ff0a64198821309e22f9c1498115087e1eb414181fe81ef002c01584df03520b44110812f09c20af43d580550a522fbc5f889b70966147c5fa8be505ee2a8463a8b8502f603dc198829915422fa45f789b7170a187c0b888ef022e074a07bc17b17ce044408240e98352002c11082d117ce051c07b82610c8101560a5848d054d00ae09781a904422fc428f8bf517ca2fbc5c2817b05a2050427482bd05ca00ac0a280268057002c11081a9025e050427487ab05ee004c007851b20463b1474285291c8a07646dc8251056218842f484331d321a3c44984230a3e2fd418890351fc23e8c0bd8fb901d214a45f2851f17ea2a845f484b317de2fc44db8b8500aa2fbc5c2851f17ea2a84431852917d22fc45f28bb9136e2ed447c8a6106b608e43248b370b5a237c07f802b062e04d411a40558dd623e45308239166e16b446f831715c20152074ce3113023d44074414597e22fbc08380ff06b5050663a81a9044613da097cbbf17e101b659b82b70e9d01ae036806b0fe104763ed80848237030434540eb8d8a1c3c0b7403d81d62fa4722851d0079046659b87d510fd043e0048bf508ce13cc3fd410597ee064c376819b02032fbc53080e481e716cc0c540f184422272077cbf3170a2cdc072cbf311f21ab206bca33146a17ba068cf510e3d033e0c888408167024c171857f04b1024604881010165032e0058beb11b903164d7848a8093007402440bd83ce073a05cc2231305012636d8fb90091029e7a8805a813f1bc40f440498092037403840899f4625fc0448bee81333e8c5f785df0c1e1ddc25187ff02b50226027892500ba06c4272869c80ff1b6c0254077876e0cba038cfb91f462fbc34f85ed013213d2031c09101660c4481b86ce80ab1864198404b80ee225402e40499f461c7c36d80419f462fbc34f85ed111a0c3a01ec981027100ce0628be6805f0d440dd400b805e002c5f3822317e22efc0198bf70d5606045f6403397da2fdc1118bf1177e25ac06480c717ea1f6c0c981448017002c5fb802f17ce00cc1118bf1035e2fa401e8bef1732298447c89af014e24f40d28bbf176a2ee4020896b165e017c22082bf17ca251449d8733131100f65f68bf7044600bc5f38bf1177e25ac06480c7007a2fd43ed81930289) (ReplayFast.packedGroup 6 0x74020407f9efa24e403f408f80b221bc3274075a0461ddc124903517ea2fcc811831100e902367e080bc81173e945f7832d0c9d021674c85408047024c14485cb00461d6c1134083866602cc16d40758c2e0574016c02d000601d203cc0ff17ed00be0178bea80ef03145f84071814a2fda036c10d17ed00ae0158bf680cf25ac5f5405581f62fa2029c00b01e10136005808c807b0ac42f4839c80731d9c5968402806b38bc01e402d805a02e2005c00b001100b629b8002804b147c1a48387010500565f98aa1170a2cdc46f88631009000e5fb800317d62efc5f8400397ca00241688bf1007208940168bf50322000c0d381a1032606ac5f48be7002a01543c083b5004a0b9401a8015032204b201acbef0f7629845f6859f08be0d0409f836f17e6068c19487a102322a8406a864311be03f429e806704ba0df42ea8289037e1e2c0264025802a0644096802d17ea000c0d3819317ce06840c88be9018601543c083b517e206ac5f7845f0069005600181a9035611bc140855106d60dec5f7808b0809000e1688039044a0644029859f0006015400a847105020dac1bd8bef17da0b1c012881712fa098c17e4015844a064400182d117e200e400a8bf105a2032430a401582de0054036854b0f422fcc0bb814b0f560a9c15e406d844a06440968bef17da084414c800305a200e40168bf5002a152c12a80eb02aa20e45f94055818e01da00ac00302de05ec1128191025a2fbc5f6821105322fc453087bb0b3e0b4407b802d17ea07c422f836f17e623e4550864311be221c35684bd117a044407681bf17d203f407485348007167c5f882d1044a064407b8039005a2fd400a8011002e11bc1da890509a6117c5f7844317e61eec5308bed0f4223e408c8aa111be13ac09f853d0e6e2fa431b815501d2000c07681bf04ba0ccc051852c80a72fc41688225032203dc01c802d17ea270c54180db10fa2fa43d582bd176a2ee45b28b6f16ea03a45f680c9018e0dac108829900da0b445f88039044a05ec02987f90abe2fbc130810700aa0972036c16f0a4607d400083b500862f9c324806d02aa0ae40b887d70d061f9429983ff02121d6436a826509dd01b61da8bed17e22a0c5d389c305a200e411287f917de29840368bf1012a1e6c3f28329020e0d142cc406d84aa15c45f988df11d2221a02ac68307fd014e5418155029618f42a38bf316162c1458388e9013e0192016c19108c6087401687b117dd00b60168beb177e2fc201cc0cb001100b65f6803906a2064403c851f00720d445f8822508c61eec0c88053166e01544c9859b00da068c530820511f205e446f89970a2a00b406782ab049615842b68be500e2173405880ab09fe08f4195407990822f9a038cbe9170a2a8443180970e9e1b8c56e8ae90b7501b601c835108c60644346406597ca2a0c032406782aa153401987370e2e1ac202ac053007215c428f822503220bbc1da857106a2118c1028491126e002400582d10455014e01c819117e60d442b8851f044a265c016847c80732fc423187bb03222fb44c98a6116de2d94029836900722fcc08c80e480a7166c4c9851f17e208942318997005a208c15586c9020100e611281910ae2086423e403597e626dc53088df00d900be16087ab03520dea014cbeb05a20482013c6b517c900862ef8272803f1b6c03c40198032007c010805280273a140b4400d803a01c2002cbf1177e00245fb800d005200bc5f6800d08ba004c5f4851d17ee00240028bef011e2f9c16882230442063c233806711ae408c013402f86f6026a014c01317d214745f3809d008500365f6801317d214745fb8009000a2fbc0478be703260034111802915422fd40ac8084805339640098be90a3a2f9c5fb8193044608440da8679204600340148159010900a6004800517de004c5f4851d17ce002c013844304a5009e0098be90d8212d42e7800517de00bc7d28ec501360b947f08f671ea210ec004800b1d0a054c1a981d91b720ac431086bf00262fa428e8e3113021b0425a8be512aa40d45fa8bf7011e0cdc5f38193044622e44bf817f00aa1b6c5418ba7004e00d4014821f1b4a17bc0748674805f004c5f4851d17ee00245f381930016088c72c88d917da0dd43fc400580262fa428e8be717ee064c66b80090016088c72c8a61000a004c5f4851d17ce2fdc0c9800d0012088c01c818d17d900165f98005170a23e45f6828116d62dbc1088119036a1fe407288df07da00bc09485ee800b02840098be90a3a2f9c5fb8193001a088c5f28fe117da00140ac80848143004c5f4851d17ce2fdc0c9800d0012026c06487db1fc200145f2409b97ee004c5f4851d17ce0024111896a800b3d9c0098be90d8212d4004895517e623e45c28a610a3a2f9c5fb819319ae2ee45da8ec51ea210ec0058e8503b20b441118bf5206a02845fa801317d214745f38bf7032600240058e59000a026c0fe81b30ba902862f780a1014e17bc0508970814f27d46d2810902060ac431088b9014e2a0c01383c7043e03ba053c01317d21474718843b04e23d44004800b1d0a054c76283530d8212d45f685cf1ece17d45f983372046017436d8db90069004e0048bf105a2266a006c0090446004c00640a181ae048a04dcbf315422e14066408f8126002c5f382cf17e60c942c080f10b62))) (q (q (ReplayFast.packedGroup 6 0x85c00587a110c22f9404e8be90c9200048118e851c8a0764762803d17da2fdc5da8bb90446214c39b82290b5a1c2c0b88155160e095404f80251f72003403a8465014602ba012c009177e2fac5f282d1013a01845f440158012001c5f98bbf1d8a2fac0058e8505a2027472281d91b720ac43108f671ea222e401e8bf717ca2fa466b8bef1f46003c1ad8a61170a23e40098be71c5e00d40d18b370db6158c01380fd009e3f8401280b5002a293c30c880d0c1206fc07c856e804b00245f68bf317ee2efc5f5800f034605e400d834117de2e1453088f9024e36947d18f511ece002c6dc8be505a2027472282231d0a00147628bf5206e147c2d38465097601bc01c85cf12aa016c20e80b8803f00245f68bf317ee2efc5f5800f17ce068c0bc801b06822cdc66b8bef14c2237c47c8b8500161e84168809d17d2088c10b82c100f60bdc00f8bf317de23e45c28a6106b6335c0d180b5002a009c07e8a4f0a65007e5fa851f0b4e119425d84c304c209740198832803700245fb8223177e2fac1bd8028802700245fb8223177e2fac10b8042800f00245df8ec517d6002c74282d1013a39140ec8db901820ac43108f671ea222e401e8bed17ee335c1118217000a0134003801b14c200c481a803b17ce38bc01a89810db6014c7d18563009e004c0048bbf17d6002c74282d1013a39140ec8db91d8a00f415886211ece3d4445c803b006a1b6c5f680531f46158c0278bf7000e00940d581a9034e38bc4c08be517ce00c481a8bf5003601345da8bb9042e0bdc15b8065000211640d681fb1fc2012c2778289069a24947b38bbf17d6002c1118e85000a3b1404c85c71225004e1608fe11d32171c00f80a501321ddc48982770156004c03f80a6809700245df8beb00162f94168809d17ee00940d38055056e3e8c5308ec51d0a39140ec82b10c423d9c7a888b919ae02543d0902500960b742c1824700122efc5f5800b17ca0b4404e8be90c92298466b82170b0615cc478844316c6044c0ed82b90e16245a025c009177e2fac026800b1d0a0b4404e8e4503b23b1401e82231f72012c0018051123d01960048bbf17d60134762800b1d0a0b4404e8e4503b20ac43108f67117200f41118217000a05bc04384ef05120d342e380ad0eae244c0238081012500960048bed17ee088c5df8beb042e0b4415e8025058500ee0048bed17ee088c5df8beb042e064c036818f047500c65f680b117ed006e5f6805317dd001e5f6800700122efc5f582170f4202da003c0c917da40940298009003640d45fa8f511ece2efc5f5800b1b720b4404e8e851d8a2fdc28480350db639140ec82b10c4222e47d18563000e00245308bbf17d60134762800b1d0a0b4404e8e4503b20ac43108f671ea222e401e8bed19ae085c44b8835112a0d6448f81570a26038c04a844305ce3f84025400780122efc5f5800b1d0a0b4404e8e4503b236e4762803d17ee142401a8f6717da3e8c2b1808f0a0e01345f28be9176a2ee41118217124a00c4271852501ee0b0c0038fe105d20224001811f0dfe3ee43968064806300245df8beb00163a14168809d1c8a0764762803d011e2fdc64385070a0601345f682170186001c0658fb900760d0405f82a508e601c41f78031123d00ee0048bf7177e2fac11183d703522fb4061800b05a2085c01d837b010e0ec427783f3017601f2065c009177e2fac0058e8505a2027472281d91d8a00f41118fe1000503260298bee817f2efc5f58bed17ee030c191400797ee141c5da8bb9177e2fac44c8857000e01c200dcbed01922fb4029800917da2fdc28f80bf204a3d447b38bbf17d6002c6dc82d1013a3a147628509006a1b6c7228e2f130207641588621117200f47d18563011e006c49280a5019602947f08776819709240488fe11f463d445df8beb00163a147628f67000a10ac2e389128193014c5f7401b80122fb45fb8bbf17d6013400d834c80fb0a341438bed00fa0e4a05fc009177e02fc5f540939fc20262029c009177e2fac168809300a62fdc111821701021f8c06440438086018a064c7810ff501ce0048bf7177e2f9411182e50e160004014406b8012002c10b82d1051201ac3f880730981031e1d383210c6903164c08012804b032400480c7055e0ab43ee401b80360092061c5b705ea200a05fc7a10012085c168800b08f202dc27d408380120b440058217079a0bd417480830afe1f0a051cfa31f4a028c1e1831e80e3029412485bd00e102f65c288f906d902e64898098816f0024168800b0922123412a40b380120b4411081a9057902c62278364815f249400140418012024c14588fd0031003600680dd008102b63ab804e8007000c0b24079800601e2007c003001d02660018098806f000c01b408980060222055c00302b501c600180708097000c025405d80060172054c00302c5029e4d7805e8117298402f404f809e022a050c0e30141020e049839f0746225c41a8082811b244c023808c80c72fac0c987fa80b31e0c02c402d8ebe1f14031802c814b06740548bee814704cc7d140a181ce1d9c05b4035806a2f9a012c44f0b4e009204ecbeb042e088c3aa8bf6812340945f9875f0f46024401640139f72007c36d8fc112ce004c1e080ad1225007e7428139003d00ce0708be7006610f4170875a81371c7c32740419f72) (ReplayFast.packedGroup 5 0x7646dc80c11d8a00f415886211ece3d4445c8fa300063ee474c868f00b21f24042806900921ddc0488bef000a2f9c71780c4800f00245f78a6117da2fdc000836706a22efc5f582d1013a2fa466b82230016085c3d0800f11f2015c46f837b0ff6018c2798be7003e046401f84ef01ea19fc050400380122fbc5308fa3177e2fac1688223042e2fdc5f6800106ce00bc17b8fe106a23d440058e85013a39140ec8db91d8a00f47b382b10c422f945f48cd7000a2a0c272805f0ab618540338029004e069c5f38e2f006a021c0d1898101a2026c277804d05120d3402d85c712260294010809912ce09dc81b8091166e0adc05080bc80030024003902317e62efc7628beb00163a14168809d1c8a07646dc82b10c423d9c7a888b9007a2fb45fb8be517d2088c10b8005002a02047f0800102f6005c0d4802b00e600bc074808300461b6c056875700f201d47d280a5008a244c2e388f9130238c40048bf317ea2a8418890351fc2408c5df8ec517d6002c74282d1013a39140ec82b10c423d9c7a888b9007a2f945f48bb5177201e402e8fa5150601dc04b8995004a2c1c37888e8800300245df8beb17ee2fb400a8fe10102002c0038bf30f423b1474282d1013a39140ec8db9056218847b38f51117200f410b801300362f9c01a801106820e9c36d800317ea40dc28f85a708ca031c18f84bb098601ac194800d015a00c4004800700262f9c00a8bf7177e2fac040801b00062fd40638bed0682119428f84bb0b4e130c03583a7063e0ca4006903717e62cdc0058be505a202745f4864900023f8419687a11ea22ed45dc821700663e940518b851002006412a870b02e21e4c0128b2916461bc43c7403380123d9c5df8beb001636e4168809d1d0a3b1401a86db1c8a38bc4c0902303b20ac431088b9007a088c002809b0ac61f2449280a50eee02ac21585c7122500c60548fa501460f2c12c8267068d008e0048bbf17d60b440058db9013a39140608e851d8a0212006c00917e62fb45df8beb042e0b4441a85cf11a200e2001c0091ea23d9c5df8beb001636e4168809d1d0a3b1400980351c8a38bc4c080150102006c1d38bf717da3f84003902317e607641588621117200f4002831100060ca447c87cf1f4a40d42e38036800700245df8beb05a2085c0038bf300262f9c59b800b0f4221845508f511ece36e404e8e851d8a00d436d8be517d2192400a8081003600047f0832d204639140ec82b10c4222e401e8bb51772088c02080230f3e0d340568757001a2d8c5bd8b8511ae15647d2854d0e1605c44928b050006027c0128fb8801b00245f98b3715421e7c5df8beb05a2)) (q (ReplayFast.packedGroup 3 0x2efc5f582d10446085c5fb8bed00020d9c017800301063f841a88ec500163a1404e8e4503b236e415886211ece3d4445c803d19ae00d436d80ad0eae1f2400680b3002200245df8beb17ee088c00680b31ea23d9c0058db905a202747428ec5006a1b6c7228e2f1302085c5f6800106ce00bc00180831fc20d4466b8005065a0f042e38913011a011c2ef800f1f7100460168777003a029402f892514c23e92007c08b1f4900360048bf717da00045df8beb00060204291400797da014c001c00917da2fdc000836704462efc5f58217000e2fcc001818f00c5000e0048007204a3f845df8beb00163a14168809d1c8a) (ReplayFast.packedGroup 2 0x17e200245df8beb00163a14168809d1c8a0764762803d1ece2fb4158862117ee335c11182171ea222e4000835106ce00bc7f080030106001c5f99023000a1744031802302b21b6c5fa903500f20c44007805c800b0024003902317e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x8080400000060000040000000000000000000000480100000a0000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x8080400000060000040000000000000000000000480100000a0000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x8080400000060000040000000000000000000000480100000a0000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 53, 55, 76, 87, 90, 182, 205, 206, 234, 243, 251] 0x8080400000060000040000000000000000000000480100000a0000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j11.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

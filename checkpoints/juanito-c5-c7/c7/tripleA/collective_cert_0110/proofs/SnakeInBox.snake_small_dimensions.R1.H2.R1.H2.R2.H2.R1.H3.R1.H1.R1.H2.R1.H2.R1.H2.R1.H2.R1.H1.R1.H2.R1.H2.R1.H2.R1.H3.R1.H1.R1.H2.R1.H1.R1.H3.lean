import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x400788ec1d034058070)) (leaf 0x1fa1f43d875)) (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x15a2ac1682b)) (leaf 0x1b22844c819)) (.fork (leaf 0xf616c2981b) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1141fb)) (leaf 0x15626c4788b)) (.fork (leaf 0xda14426845) (leaf 0x17e2ec5b83f))) (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ca2a452885)) (.fork (leaf 0xd618c2582b) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1161f7)) (leaf 0x14624c45883)) (.fork (leaf 0x3004004107c0f01c020) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (leaf 0x14a0d412805) (leaf 0x3785f0a013e2684b01e)) (.fork (leaf 0x1c61ac33863) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x60040)) (leaf 0x1a62cc4d893)) (.fork (leaf 0xb215c29817) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (leaf 0x820c417829) (leaf 0x1762b4558a3)) (.fork (leaf 0xfe1dc33837) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,(up h 62 [61, 58, 126] (by decide))⟩,⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(bitC h 60 1 3 (by decide))⟩,(up h 69 [71, 77, 85] (by decide))⟩,⟨(up h 38 [40, 34, 54] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 82 [84, 66, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(bitC h 58 1 4 (by decide))⟩,(up h 65 [69, 73, 81] (by decide))⟩,⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨(up h 18 [26, 2, 82] (by decide)),(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(filled h 31 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨(up h 43 [44, 41, 11] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 85 [86, 81, 93] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3d45a875)) (leaf 0x3f84007f0f41d83703e)) (.fork (leaf 0x17e1fc2083f) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x15229444885)) (leaf 0x1422744d81d)) (.fork (leaf 0xfe1842f85b) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fe3ec778bf)) (leaf 0x10e18d)) (.fork (leaf 0x1a214426849) (leaf 0x19231442845))) (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1ce2a453887)) (.fork (leaf 0xfa1e43a865) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3f47d8eb)) (leaf 0x15224444885)) (.fork (leaf 0xca15422805) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (leaf 0x620a413809) (leaf 0x1c629c51883)) (.fork (leaf 0xee19c31827) (leaf 0x1c2364688a1)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x3205404805)) (leaf 0x16e2644b893)) (.fork (leaf 0xf21842c849) (leaf 0x1e2384688cd))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0x1f22043c859) (leaf 0x1fa3b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨(up h 31 [32, 63, 95] (by decide)),(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨(up h 47 [48, 45, 63] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,(bitC h 5 1 0 (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 83 [84, 67, 115] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨(up h 34 [42, 50, 2] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 81 [83, 65, 113] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨(up h 44 [48, 36, 60] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 60 [64, 44, 124] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fa3e47a8d5)) (leaf 0x1fa1f43a85d)) (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1b634c2d853)) (leaf 0x13a26c4981b)) (.fork (leaf 0xfa1842e84d) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x4007e8fa1e83705e07c)) (leaf 0x15a27446885)) (.fork (leaf 0x9e12c2380f) (leaf 0x400608be1782e050040))) (.fork (.fork (leaf 0x620b41580d) (leaf 0x16e2a4538a3)) (.fork (leaf 0xfa1b42682d) (leaf 0x1de39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1f23d46c879)) (leaf 0x3105208c11021441004)) (.fork (leaf 0xca15424845) (leaf 0x1762cc5589b))) (.fork (.fork (leaf 0xce0a413807) (leaf 0x1822844e821)) (.fork (leaf 0xde1a433863) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x7f07e)) (leaf 0x16a2744c895)) (.fork (leaf 0xb215c24819) (leaf 0x1be3446788f))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1d62ec5582b)) (.fork (leaf 0x1f22043c877) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,(up h 62 [58, 46, 126] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨(up h 46 [48, 38, 62] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨(up h 39 [37, 35, 7] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 83 [84, 81, 91] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨(up h 34 [36, 42, 50] (by decide)),(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 80 [78, 96, 16] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(filled h 62 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨(up h 44 [43, 36, 12] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 85 [93, 117, 21] (by decide))⟩,⟨(up h 60 [59, 64, 124] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1f23dc6b8b7)) (leaf 0x1021fc30841)) (.fork (leaf 0x1821041f821) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1a2334648c5)) (leaf 0x3705e0a013a2684601c)) (.fork (leaf 0x1c21842f85d) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x4007f8fa1ec3785f07e)) (leaf 0x1a224447889)) (.fork (leaf 0x1a616c29813) (leaf 0x1111c5))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x3a05c0b015229044028)) (.fork (leaf 0xfa1d432855) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1fe3ec758bb)) (leaf 0x15226444809)) (.fork (leaf 0x3203405809211822008) (leaf 0x1822fc5b8af))) (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x16a29451885)) (.fork (leaf 0xf21a424829) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x12223c0880f)) (leaf 0x1b22844c897)) (.fork (leaf 0xba16c2984b) (leaf 0x1aa34c49853))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x16e2d4598a3)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,(up h 64 [63, 48, 32] (by decide))⟩,⟨(up h 32 [31, 16, 96] (by decide)),(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨(up h 48 [47, 46, 112] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨(up h 41 [45, 9, 105] (by decide)),(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 82 [81, 90, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨(up h 45 [46, 41, 37] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x400788ee1d83a058070)) (leaf 0x1fa2043e875)) (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xa213424845)) (leaf 0x17627c4e89b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1fa3ec7687d)) (leaf 0x19a2744688b)) (.fork (leaf 0x3303605009a1282200c) (leaf 0x118a2f))) (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x16a2b452825)) (.fork (leaf 0x1da1b43584d) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1f23dc74879)) (leaf 0x18a29446885)) (.fork (leaf 0xaa13424845) (leaf 0x1f62fc5d8ab))) (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1822844e899)) (.fork (leaf 0xda19431825) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x6604c)) (leaf 0x13a25449885)) (.fork (leaf 0xae14c23817) (leaf 0x1da3446688d))) (.fork (.fork (leaf 0x107131) (leaf 0x1762b45582b)) (.fork (leaf 0xf21dc3a859) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,(up h 62 [64, 58, 126] (by decide))⟩,⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(conC h 11 (by decide))⟩⟩,⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 82 [86, 90, 18] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,(up h 66 [70, 82, 98] (by decide))⟩,⟨(up h 34 [36, 38, 42] (by decide)),(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 80 [78, 76, 96] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(filled h 37 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨(up h 43 [41, 35, 11] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩⟩,⟨⟨(bitC h 23 0 3 (by decide)),(up h 85 [86, 93, 21] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fe3e47b8b7)) (leaf 0x1021fc3e861)) (.fork (leaf 0x820fc18821) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x16a2944a885)) (leaf 0x1422744681d)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fe3bc6f8bf)) (leaf 0x11718d)) (.fork (leaf 0x1a615c2a853) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x15229c52829)) (.fork (leaf 0xf21d432855) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1fa3ec758db)) (leaf 0x15222442809)) (.fork (leaf 0xce12423807) (leaf 0x1822fc5d8b7))) (.fork (.fork (leaf 0x1521a414825) (leaf 0x16a2a4528a3)) (.fork (leaf 0xd219c24829) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x11e21c07807)) (leaf 0x1ae2dc4b817)) (.fork (leaf 0xf216424819) (leaf 0x1e238468891))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x17e2bc5388f)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,(up h 64 [63, 62, 48] (by decide))⟩,⟨(up h 32 [31, 24, 16] (by decide)),(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,(bitC h 5 1 5 (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 84 [83, 82, 20] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨(up h 35 [36, 51, 3] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨(up h 20 [18, 52, 84] (by decide)),(up h 82 [81, 84, 90] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨(up h 44 [36, 60, 12] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 87 [83, 95, 71] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f23d46a8b5)) (leaf 0x3f83f87a0ec1b82f03e)) (.fork (leaf 0x17e1041f83b) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf21d434865)) (leaf 0x1b62ec4e89b)) (.fork (leaf 0xba1542681d) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1fe3ec7b8ef)) (leaf 0x15a2344280d)) (.fork (leaf 0xc21442784d) (leaf 0x19a32462885))) (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1ce2bc548a7)) (.fork (leaf 0x1de1fc37867) (leaf 0x1f23c4748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x4007c8f61e83605c078)) (leaf 0x14e25c47887)) (.fork (leaf 0xaa13422805) (leaf 0x1f62ec5589b))) (.fork (.fork (leaf 0xce0dc13807) (leaf 0x1c62ac528a3)) (.fork (leaf 0xee1bc33863) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x790da1ac35061092)) (leaf 0x1aa2744a885)) (.fork (leaf 0xc21642a819) (leaf 0x1e2344678c9))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x15a2944682d)) (.fork (leaf 0x1f21e43a869) (leaf 0x1fa3c4768ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,(low h 63 [61, 59, 55, 47, 31, 127] (by decide))⟩,⟨(up h 31 [32, 29, 95] (by decide)),(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,(up h 70 [66, 86, 6] (by decide))⟩,⟨(up h 40 [39, 38, 48] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 83 [84, 87, 115] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,(up h 67 [71, 75, 83] (by decide))⟩,⟨(up h 34 [38, 42, 2] (by decide)),(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨(up h 19 [27, 3, 51] (by decide)),(up h 81 [82, 85, 113] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 86 [82, 70, 22] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1fe3dc5b877)) (leaf 0x1021e430841)) (.fork (leaf 0x18220420831) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be2844f88f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x4e01c)) (leaf 0x1a62cc4a893)) (.fork (leaf 0xea15429845) (leaf 0x1d2344648c7))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0xfe1e43b857) (leaf 0x1f63b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3f43f87d8f21d43685d07a)) (leaf 0x113189)) (.fork (leaf 0xb613c2684b) (leaf 0x1fe3045f8af))) (.fork (.fork (leaf 0x760b41580b) (leaf 0x15a2a452825)) (.fork (leaf 0xde1ac3184b) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1a624c29813)) (leaf 0x1b22644a889)) (.fork (leaf 0xf617c2d853) (leaf 0x1b2354698c5))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1762d459893)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,(up h 64 [60, 48, 32] (by decide))⟩,⟨(up h 32 [24, 64, 96] (by decide)),(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 79 [80, 71, 111] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(filled h 13 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨(up h 42 [41, 34, 58] (by decide)),(up h 100 [99, 104, 116] (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,(bitC h 3 1 3 (by decide))⟩,⟨(up h 37 [38, 39, 45] (by decide)),(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 82 [84, 86, 18] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨(up h 45 [47, 41, 61] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x400788ee1d834058070)) (leaf 0x1fa1f43d85d)) (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x16e2cc51893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfe1dc1f837)) (leaf 0x3605c0a01322584a088)) (.fork (leaf 0xc21742d84d) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1fa3ec7a8ed)) (leaf 0x13a23445885)) (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1fe2fc5b89f))) (.fork (.fork (leaf 0x1560ec15823) (leaf 0x16a2b452885)) (.fork (leaf 0xfa1b43582d) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23dc7a879)) (leaf 0x18a23444885)) (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec5989b))) (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c22844f89d)) (.fork (leaf 0xd219431825) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xc3)) (leaf 0x2c84d09612824c41012)) (.fork (leaf 0xbe15c29817) (leaf 0x1d636c6584b))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1762b45588b)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,(up h 62 [61, 46, 126] (by decide))⟩,⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 89 [91, 81, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 82 [86, 90, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,(up h 66 [68, 70, 98] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 80 [79, 78, 112] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(forced h 32 1 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 85 [86, 93, 69] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1fe3e47b8e7)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (leaf 0x17e0fc1d837) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x13a25446885)) (leaf 0x1422744a88d)) (.fork (leaf 0xfe1842f857) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc778df)) (leaf 0x11218d)) (.fork (leaf 0x1a21842884d) (leaf 0x1ca35462885))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ce2a453827)) (.fork (leaf 0xfa1e43a835) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3f47d8bb)) (leaf 0x19226444885)) (.fork (leaf 0xce13c24847) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (leaf 0x1520c414825) (leaf 0x2c8550a614828c41022)) (.fork (leaf 0xf21a433849) (leaf 0x1c234450861)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x5a09406805)) (leaf 0x16e2644b817)) (.fork (leaf 0x1b21842c849) (leaf 0x1e2384688c9))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x3b05e0b015a2a85208c)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1fa3b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 31 [29, 27, 95] (by decide)),(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨(up h 47 [48, 43, 63] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,(bitC h 5 1 2 (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 83 [84, 115, 19] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨(up h 35 [36, 39, 51] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨(up h 20 [18, 24, 84] (by decide)),(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨(up h 44 [48, 36, 108] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1fa3e47a875)) (leaf 0x1fe1fc3d877)) (.fork (leaf 0x820fc1d82f) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ce38c33863)) (leaf 0x1b62744d88b)) (.fork (leaf 0xfa1842e81d) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x4007e8fa1e83b06e07c)) (leaf 0x13a2344280d)) (.fork (leaf 0xde17c2780f) (leaf 0x400608be1782e0580a0))) (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x15229c51827)) (.fork (leaf 0x1da1b42682d) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x4007c8f41d03605c078)) (leaf 0x12e23c44887)) (.fork (leaf 0xca12422805) (leaf 0x1f62ec5989b))) (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1c230450899)) (.fork (leaf 0xd219c31847) (leaf 0x1151df)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x670ae13c24045086)) (leaf 0x1aa2d44c895)) (.fork (leaf 0xf21642b819) (leaf 0x1de37c6788f))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1f21e43b859) (leaf 0x1e23b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,(up h 63 [61, 59, 127] (by decide))⟩,⟨(up h 31 [32, 29, 23] (by decide)),(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨(up h 46 [48, 62, 14] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨(up h 39 [47, 55, 7] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 83 [84, 81, 19] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨(up h 34 [36, 50, 2] (by decide)),(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 80 [76, 96, 112] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(bitC h 46 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe3dc738b7)) (leaf 0x1021f43c841)) (.fork (leaf 0x10210418821) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1e23a4688c9)) (leaf 0x3705009d1342504601c)) (.fork (leaf 0x1c22043085d) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x4007f8fa1ec3b86f07e)) (leaf 0x1a625c4a893)) (.fork (leaf 0xea1742a853) (leaf 0x1181c5))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3a05c0a914c29044028)) (.fork (leaf 0xfa1d42a835) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1fe3ec5d87b)) (leaf 0x3103204c09011221842008)) (.fork (leaf 0x3202c05009211822008) (leaf 0x1fe3045f8b7))) (.fork (.fork (leaf 0x760b415823) (leaf 0x15a2a452885)) (.fork (leaf 0xda1ac3182b) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x15e23c1780f)) (leaf 0x1b22844c895)) (.fork (leaf 0xba16c2981b) (leaf 0x1ae34c49853))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x16e2d459833)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,(up h 64 [62, 60, 32] (by decide))⟩,⟨(up h 32 [24, 16, 64] (by decide)),(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨(up h 48 [46, 64, 112] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨(up h 42 [41, 46, 58] (by decide)),(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,(low h 68 [67, 66, 72, 76, 100, 4] (by decide))⟩,⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 82 [84, 86, 66] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 89 [90, 91, 25] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x400788ee1d83a0680b0)) (leaf 0xfa1d43685d)) (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1aa34c2a853)) (leaf 0x13a26c4988b)) (.fork (leaf 0xfa1742d81d) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x4007e8f41d83705e07c)) (leaf 0x15a2744888d)) (.fork (leaf 0x3303605c0a013425044) (leaf 0x400608bc1702c050040))) (.fork (.fork (leaf 0x10712b) (leaf 0x1ca2d452885)) (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3bc738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23d4748d9)) (leaf 0x3105209411821441004)) (.fork (leaf 0x9a12422805) (leaf 0x17e2ec4d83b))) (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c22844e891)) (.fork (leaf 0xea19431825) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x73)) (leaf 0x16a25449885)) (.fork (leaf 0xc21642b819) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1762ac5182b)) (.fork (leaf 0x1021e43b869) (leaf 0x1fa3b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,(up h 62 [58, 54, 46] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,(up h 70 [72, 78, 86] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(bitC h 20 0 3 (by decide)),(up h 82 [90, 66, 114] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h 34 [36, 38, 2] (by decide)),(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 80 [78, 72, 112] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(forced h 56 0 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 85 [81, 93, 21] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x1f23dc738d7)) (leaf 0x1021fc3c861)) (.fork (leaf 0x1821041f831) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1da3345688d)) (leaf 0x3705e0a013a2504601c)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x4007f8f61dc3785f07e)) (leaf 0x12223c46889)) (.fork (leaf 0x1a615429813) (leaf 0x388350660c818a30842044))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d22a452889)) (.fork (leaf 0xf21d42a835) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1fa3ec6d8bb)) (leaf 0x1922a448889)) (.fork (leaf 0x320340580a012422008) (leaf 0x1fe3045f8bb))) (.fork (.fork (leaf 0x1520c414809) (leaf 0x16a2b4528a3)) (.fork (leaf 0xf21a432829) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xba1340e80d)) (leaf 0x1b22644b895)) (.fork (leaf 0x1b21e42c819) (leaf 0x1ae35469853))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1e23bc738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,(up h 64 [63, 60, 48] (by decide))⟩,⟨(up h 32 [31, 24, 96] (by decide)),(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨(up h 41 [42, 9, 105] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 84 [82, 68, 116] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 84] (by decide)),(up h 82 [81, 86, 90] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨(up h 44 [60, 12, 108] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1fa3d4728b5)) (leaf 0x3f84007f0f41b82f03e)) (.fork (leaf 0x17e1041f837) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1021fc3c877)) (leaf 0x1b62744d81b)) (.fork (leaf 0xfa1742681d) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe3ec7b8bf)) (leaf 0x15a2744680d)) (.fork (leaf 0xc214426849) (leaf 0x1aa32462885))) (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ce2dc548a7)) (.fork (leaf 0x1de1fc3782f) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x4007c8f61e83a06c078)) (leaf 0x15226444887)) (.fork (leaf 0xca13422805) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (leaf 0x620a413825) (leaf 0x1c62ac538a3)) (.fork (leaf 0xde19c31827) (leaf 0x1c237c688a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x790ea1cc390610a2)) (leaf 0x1aa2d44e895)) (.fork (leaf 0xb215424819) (leaf 0x1c2344668c9))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x3b05e0b015a2904602c)) (.fork (leaf 0x1021e434859) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨(up h 31 [32, 27, 95] (by decide)),(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,(up h 70 [78, 86, 6] (by decide))⟩,⟨(up h 40 [38, 36, 48] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 83 [84, 91, 115] (by decide))⟩,⟨(up h 55 [63, 23, 119] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,(up h 68 [67, 76, 84] (by decide))⟩,⟨(up h 34 [38, 50, 2] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 24] (by decide)),(up h 81 [83, 85, 113] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨(up h 44 [42, 36, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x112a23)) (leaf 0x14622c42883)) (.fork (leaf 0x300400410780e018020) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1be27c4d88f)) (.fork (leaf 0x1c61ac32863) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x5b036)) (leaf 0x1a62cc4b893)) (.fork (leaf 0xbe1642b853) (leaf 0x3a06c0d019231044048))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x3a05c0b015229852088)) (.fork (leaf 0xf21dc33837) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x10ea1b)) (leaf 0x13623c4688b)) (.fork (leaf 0xd61342580b) (leaf 0x17e2ec5b89f))) (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1ca2d4548a5)) (.fork (leaf 0xf61ac3184b) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x13a26c0e81b)) (leaf 0x1b22844c889)) (.fork (leaf 0xf616c2984b) (leaf 0x1b235469895))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x16a2cc51893)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1e23bc748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(conC h 8 (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 79 [77, 71, 111] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(filled h 26 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨(up h 43 [44, 41, 47] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(conC h 6 (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨(up h 37 [38, 53, 5] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 82 [84, 90, 114] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨(up h 45 [41, 37, 61] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 89 [90, 81, 73] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x400788ee1d034058070)) (leaf 0x1fa1f43d86d)) (.fork (leaf 0x760cc1581b) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x16a2cc1a833)) (leaf 0x1b226444819)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1181fb)) (leaf 0x1962ac4788b)) (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1fe2fc5b8af))) (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x15229442825)) (.fork (leaf 0xfa1b43584d) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23dc7a8d9)) (leaf 0x14a23444885)) (.fork (leaf 0x3004004107c0f01c030) (leaf 0x17e2ec598ab))) (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c4e899)) (.fork (leaf 0xea1a432863) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x43)) (leaf 0x1a62cc49883)) (.fork (leaf 0xbe15c29847) (leaf 0x3a06c0d019231862048))) (.fork (.fork (leaf 0x820c416829) (leaf 0x15a2ac5182b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1f63ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,(up h 62 [61, 54, 126] (by decide))⟩,⟨(up h 29 [25, 21, 13] (by decide)),(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(bitC h 60 1 5 (by decide))⟩,(up h 69 [71, 85, 101] (by decide))⟩,⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 82 [84, 66, 18] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,(up h 66 [68, 70, 82] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 80 [79, 78, 76] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(forced h 32 0 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨(up h 43 [41, 47, 35] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 85 [86, 81, 21] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ea3946a8b5)) (leaf 0x3f84007f0f41d83705e)) (.fork (leaf 0xfe0fc1d837) (leaf 0x17e2dc598a7))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x19231444885)) (leaf 0x13a26c4a88d)) (.fork (leaf 0xc217c2d81f) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fe3ec6f8bf)) (leaf 0x10f18d)) (.fork (leaf 0xc214426811) (leaf 0x19a31442845))) (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x15229c43827)) (.fork (leaf 0xfa1e43a855) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3f47d8db)) (leaf 0x15226444885)) (.fork (leaf 0xae13c24847) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (leaf 0x1520c414827) (leaf 0x1c62cc558a3)) (.fork (leaf 0xce18c23827) (leaf 0x1c236468861)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x9211404805)) (leaf 0x1ae2dc4c897)) (.fork (leaf 0xc216424819) (leaf 0x1e234466851))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x2f0580ad1542904602c)) (.fork (leaf 0x1f21e434859) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨(up h 31 [29, 27, 63] (by decide)),(up h 91 [89, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,(bitC h 5 1 1 (by decide))⟩,⟨(up h 40 [38, 48, 8] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 83 [84, 67, 19] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨(up h 35 [36, 39, 43] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨(up h 20 [19, 24, 84] (by decide)),(up h 81 [85, 89, 113] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨(up h 44 [48, 36, 12] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1fa3e47a8b5)) (leaf 0x2003e87a0e81b02e03c)) (.fork (leaf 0x820fc1d837) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ca38c32863)) (leaf 0x1762744d88b)) (.fork (leaf 0xc21742681d) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x4007e8fa1e83b05e07c)) (leaf 0x19a27446885)) (.fork (leaf 0xde13c2380f) (leaf 0x400608be1782e058040))) (.fork (.fork (leaf 0xda0c41682b) (leaf 0x15229c51887)) (.fork (leaf 0x1da1f43682d) (leaf 0x1ee39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1f23a46c879)) (leaf 0x2904a08c11021441004)) (.fork (leaf 0xaa12422805) (leaf 0x1f62ec598ab))) (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1c22844e821)) (.fork (leaf 0xee1a433863) (leaf 0x3bc3f86f8da1ac3384f05e)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x2702e03c04005006)) (leaf 0x16a2644a885)) (.fork (leaf 0x1b21642b849) (leaf 0x1de3446788f))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1da2b45588d)) (.fork (leaf 0x1f21e43b869) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,(low h 62 [61, 64, 58, 54, 46, 30] (by decide))⟩,⟨(up h 31 [32, 29, 27] (by decide)),(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨(up h 39 [35, 55, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 54] (by decide)),(up h 83 [84, 81, 67] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨(up h 34 [36, 42, 2] (by decide)),(up h 93 [89, 85, 125] (by decide))⟩⟩,⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 80 [78, 112, 16] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 86 [85, 70, 118] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1f23dc5b877)) (leaf 0x1021f43c861)) (.fork (leaf 0x1822042083f) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1c2364688c9)) (leaf 0x3705e0a013a2684a01c)) (.fork (leaf 0x1c21842f821) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x4007f8fa1ec3b85f07e)) (leaf 0x340580a012223044010)) (.fork (leaf 0xba1642a853) (leaf 0x1131c5))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3a05c0b015229844028)) (.fork (leaf 0xfa1d432835) (leaf 0x1e23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1fe3ec6d8bb)) (leaf 0x1922a444809)) (.fork (leaf 0x3203405009211822008) (leaf 0x1822fc5b89f))) (.fork (.fork (leaf 0x760bc1682b) (leaf 0x16a2b4548a5)) (.fork (leaf 0xda1ac3184b) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x13e23c0f80f)) (leaf 0x1422644a889)) (.fork (leaf 0xf61742d853) (leaf 0x1b635c69853))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x16e2d459893)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,(up h 64 [62, 60, 48] (by decide))⟩,⟨(up h 32 [31, 64, 96] (by decide)),(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨(up h 48 [47, 16, 112] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨(up h 42 [41, 44, 46] (by decide)),(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 82 [84, 86, 90] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨(up h 45 [46, 41, 61] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x400788ee1d83a068070)) (leaf 0x1fa2043e85d)) (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc21742884d)) (leaf 0x1b627c4e89b)) (.fork (leaf 0xba16c2681d) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d47687d)) (leaf 0x13a24446885)) (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1822fc50841))) (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x1ca2b452885)) (.fork (leaf 0xfa1b43284d) (leaf 0x1d239c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1f23dc6c879)) (leaf 0x3105209411822042804)) (.fork (leaf 0xca13424845) (leaf 0x1f62fc5d89b))) (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c22844e899)) (.fork (leaf 0xea19431845) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x78070)) (leaf 0x16a2744a893)) (.fork (leaf 0xee15c29817) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1d62b45582b)) (.fork (leaf 0x1f21e43b875) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,(up h 62 [64, 46, 126] (by decide))⟩,⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩⟩,⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(up h 82 [86, 66, 114] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨(up h 34 [36, 38, 50] (by decide)),(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 80 [78, 76, 112] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(filled h 55 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨(up h 43 [41, 59, 11] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 85 [86, 117, 21] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fe3e47b877)) (leaf 0x1021fc3e841)) (.fork (leaf 0x1021041f831) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1d232454889)) (leaf 0x13a2544681d)) (.fork (leaf 0x1be1fc2f85b) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fe3bc5f87f)) (leaf 0x11e22c4380f)) (.fork (leaf 0x1a616c2a853) (leaf 0x388390660c818a30842044))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x15229c44829)) (.fork (leaf 0xf21d432835) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1fa3ec758bb)) (leaf 0x15226448889)) (.fork (leaf 0xd212423845) (leaf 0x1822fc5d89f))) (.fork (.fork (leaf 0xd20c414809) (leaf 0x15229451885)) (.fork (leaf 0xf21a432849) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb21240c809)) (leaf 0x1422644b895)) (.fork (leaf 0x1b216424819) (leaf 0x1e238468851))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1de2bc5388f)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,(up h 64 [63, 62, 32] (by decide))⟩,⟨(up h 32 [31, 24, 64] (by decide)),(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨(up h 47 [45, 63, 111] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 127 [119, 95, 63] (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨(up h 41 [42, 45, 105] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 84 [83, 68, 20] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,(up h 68 [72, 76, 84] (by decide))⟩,⟨(up h 36 [35, 34, 52] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 82 [81, 84, 66] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨(up h 44 [36, 12, 108] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 87 [83, 71, 119] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1f23d45a875)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (leaf 0xfe1041f837) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1021f43c875)) (leaf 0x1762744d81b)) (.fork (leaf 0xfa1742a81d) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1fe3ec7b8df)) (leaf 0x19a2b44e88d)) (.fork (leaf 0x1a214427849) (leaf 0x19a32462845))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x16e2a453887)) (.fork (leaf 0x1de1fc3784f) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007c8f61e83a05c078)) (leaf 0x15222443885)) (.fork (leaf 0x18a15426845) (leaf 0x1f62ec5583b))) (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c62cc528a3)) (.fork (leaf 0xde19c31847) (leaf 0x1c237c6c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x3906a0cc19021022)) (leaf 0x13a25442815)) (.fork (leaf 0xf21642a849) (leaf 0x1e2384688cf))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1da2b44682d)) (.fork (leaf 0x1f21e43a859) (leaf 0x1fa3c47686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨(up h 31 [32, 27, 63] (by decide)),(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨(up h 40 [39, 36, 104] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 83 [84, 91, 67] (by decide))⟩,⟨(up h 55 [63, 39, 119] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨(up h 34 [38, 42, 98] (by decide)),(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 81 [82, 89, 113] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x3ec3f87b8f21cc3585b076)) (leaf 0x14621c42883)) (.fork (leaf 0x18220420821) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (leaf 0xca0b412805) (leaf 0x17e27c4d88f)) (.fork (leaf 0x1c619c32863) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x5602c)) (leaf 0x1a626c4b893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1b234464889))) (.fork (.fork (leaf 0xde0c41780f) (leaf 0x2e0580a914c29044028)) (.fork (leaf 0xfe1e43b837) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x10d1fb)) (leaf 0x117189)) (.fork (leaf 0xb61342580b) (leaf 0x1fe3045f89f))) (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x16a2a452885)) (.fork (leaf 0xde1ac3182b) (leaf 0x1ce38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x13225c0c817)) (leaf 0x13225444819)) (.fork (leaf 0xbe16c2981b) (leaf 0x1ea3646a8d3))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1762d459833)) (.fork (leaf 0x1021f43d875) (leaf 0x1e23bc768d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨(up h 32 [16, 64, 96] (by decide)),(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 79 [77, 71, 95] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(filled h 21 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨(up h 23 [24, 7, 55] (by decide)),(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(bitC h 60 1 0 (by decide))⟩,(bitC h 3 1 5 (by decide))⟩,⟨(up h 37 [38, 45, 5] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 82 [84, 90, 66] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 89 [90, 93, 25] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x3c4770ec1d034058070)) (leaf 0x1021f43a86d)) (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1021fc2083f)) (leaf 0x13e2744d893)) (.fork (leaf 0xfa1842e85b) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1fa3ec7a87d)) (leaf 0x15a2744688b)) (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe2fc5b83f))) (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1ca2d4568a5)) (.fork (leaf 0xda1ac2682d) (leaf 0x1de3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1f23dc748d9)) (leaf 0x18a25444885)) (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f62fc5d8b3))) (.fork (.fork (leaf 0x5209c11807) (leaf 0x1422744c891)) (.fork (leaf 0xea1b432863) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x64048)) (leaf 0x16a2644a893)) (.fork (leaf 0xee15c29847) (leaf 0x1a23346284d))) (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x1d62ec568ab)) (.fork (leaf 0xf21dc3a869) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,(up h 62 [64, 58, 54] (by decide))⟩,⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨(up h 46 [45, 48, 62] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,(up h 70 [69, 78, 86] (by decide))⟩,⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 82 [86, 90, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,(up h 66 [68, 74, 98] (by decide))⟩,⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 80 [78, 76, 72] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(filled h 35 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨(up h 43 [41, 35, 59] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(up h 85 [86, 93, 117] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1fe3e47b8d7)) (leaf 0x1021fc3e879)) (.fork (leaf 0x17e1fc1f837) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x15a29446885)) (leaf 0x1422744a81d)) (.fork (leaf 0xfe1842f84f) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fe3dc778bf)) (leaf 0x11318d)) (.fork (leaf 0x1a218428849) (leaf 0x1aa31442845))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x15229c52889)) (.fork (leaf 0x1ea1f43c875) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fe3f47d87b)) (leaf 0x1922a444885)) (.fork (leaf 0xae12423807) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (leaf 0xd20a412809) (leaf 0x15a2a4528a3)) (.fork (leaf 0xf21a433829) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x9a11406805)) (leaf 0x16e25c49817)) (.fork (leaf 0xf21842c819) (leaf 0x1e234464851))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17e2bc5588f)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,(up h 64 [63, 62, 60] (by decide))⟩,⟨(up h 31 [27, 63, 95] (by decide)),(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨(up h 47 [48, 39, 63] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,(bitC h 5 1 3 (by decide))⟩,⟨(up h 40 [36, 48, 104] (by decide)),(up h 98 [106, 66, 34] (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 84 [83, 82, 68] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨(up h 35 [36, 43, 3] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 82 [81, 84, 86] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨(up h 44 [48, 60, 12] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 87 [85, 95, 71] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1f23d4728b5)) (leaf 0xfe1dc2f83f)) (.fork (leaf 0xfe1041f83b) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1d638c35863)) (leaf 0x13a26c4581b)) (.fork (leaf 0xfa1742a84d) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x4007e8fa1e83b06e0bc)) (leaf 0x19a2b446885)) (.fork (leaf 0xa213c26849) (leaf 0x1ca334648c5))) (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x16e2bc548a7)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1ce38c638a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x4007c8f61d03605c078)) (leaf 0x14e23c44887)) (.fork (leaf 0x18a12422805) (leaf 0x1f62ec5983b))) (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1c629c528a3)) (.fork (leaf 0xd219c31827) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3905a0ac15021012)) (leaf 0x16a2744a885)) (.fork (leaf 0xf21842c855) (leaf 0x1e2344678cd))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da2b45288d)) (.fork (leaf 0x1f22043c875) (leaf 0x1fa3c4768cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,(up h 63 [59, 47, 31] (by decide))⟩,⟨(up h 31 [32, 29, 63] (by decide)),(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,(up h 77 [78, 69, 13] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,(up h 70 [66, 86, 102] (by decide))⟩,⟨(up h 40 [39, 38, 36] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 83 [84, 87, 91] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,(up h 67 [68, 71, 83] (by decide))⟩,⟨(up h 34 [36, 2, 98] (by decide)),(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 81 [82, 83, 113] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨(up h 44 [42, 48, 60] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 86 [82, 70, 118] (by decide))⟩,⟨(up h 60 [58, 64, 124] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3dc6b8b7)) (leaf 0x1021f430841)) (.fork (leaf 0x18210418821) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e23b4688cd)) (leaf 0x3705e0a013a2684a08c)) (.fork (leaf 0x1c220430851) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x42004)) (leaf 0x1a626c4a893)) (.fork (leaf 0xba15429815) (leaf 0x1ce35c648c7))) (.fork (.fork (leaf 0x620bc1380f) (leaf 0x3a0580a914c29044028)) (.fork (leaf 0xfe1e43b867) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f63ac6d8bb)) (leaf 0x110189)) (.fork (leaf 0x320340580a012423044) (leaf 0x1822fc5b83f))) (.fork (.fork (leaf 0x1560b415823) (leaf 0x1ca2b4548a5)) (.fork (leaf 0xf61bc35863) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x3205c0a813)) (leaf 0x1422644a819)) (.fork (leaf 0xbe16c2984b) (leaf 0x1b634c49853))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1762d4598a3)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,(up h 64 [62, 48, 32] (by decide))⟩,⟨(up h 32 [24, 16, 96] (by decide)),(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨(up h 48 [40, 64, 112] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(filled h 1 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨(up h 42 [41, 46, 10] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨(up h 23 [24, 19, 7] (by decide)),(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,(bitC h 3 1 1 (by decide))⟩,⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 82 [84, 86, 114] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨(up h 45 [47, 41, 37] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fa3e47a8e5)) (leaf 0x1fa1f43a86d)) (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x16a2944a835))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ae34c2b853)) (leaf 0x1762744d893)) (.fork (leaf 0xc21742a84d) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x4007e8fa1d83705e07c)) (leaf 0x19a2744888d)) (.fork (leaf 0xa213c2580f) (leaf 0x400608be1702c050040))) (.fork (.fork (leaf 0x620b415825) (leaf 0x15e2a4538a3)) (.fork (leaf 0xda1942682d) (leaf 0x1de39c718c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1f23d474879)) (leaf 0x3105209411021441004)) (.fork (leaf 0x18a13424845) (leaf 0x1f62fc5d83b))) (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23045089d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf3)) (leaf 0x13a2644a885)) (.fork (leaf 0xf21642b849) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1d62ec5588b)) (.fork (leaf 0x1021e43b859) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,(up h 62 [58, 54, 126] (by decide))⟩,⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 90 [82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨(up h 39 [40, 37, 7] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 83 [84, 81, 87] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨(up h 34 [36, 38, 98] (by decide)),(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 80 [78, 96, 112] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(forced h 56 1 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 85 [93, 69, 117] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x1f23dc738b7)) (leaf 0x1021fc3c841)) (.fork (leaf 0x1021041f821) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3dc5f8b7)) (leaf 0x3705e09d1342504601c)) (.fork (leaf 0x1be1fc2f857) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x4007f8fa1dc3785f07e)) (leaf 0x1a22444788d)) (.fork (leaf 0x1a616c2b853) (leaf 0x10f1c5))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1d22a452829)) (.fork (leaf 0x1ea1e43a835) (leaf 0x1f23c474869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1fa3ec5d87b)) (leaf 0x1922a44c889)) (.fork (leaf 0x320340580a012423008) (leaf 0x1822fc5d83f))) (.fork (.fork (leaf 0x1521a418829) (leaf 0x15a29451885)) (.fork (leaf 0xd219424829) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xda1341680d)) (leaf 0x1422644b889)) (.fork (leaf 0xbe1742d853) (leaf 0x1b635469853))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x1e23bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,(up h 64 [63, 60, 32] (by decide))⟩,⟨(up h 32 [31, 16, 64] (by decide)),(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨(up h 47 [43, 63, 111] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,(up h 72 [71, 70, 104] (by decide))⟩,⟨(up h 41 [43, 45, 105] (by decide)),(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 84 [82, 116, 20] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨(up h 20 [24, 52, 84] (by decide)),(up h 82 [81, 86, 66] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨(up h 45 [46, 47, 41] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1fa3d46a8b5)) (leaf 0x3f84007f0f41d82f03e)) (.fork (leaf 0xfe1041f82f) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fa3ec3e87b)) (leaf 0x1b62ec4d81b)) (.fork (leaf 0xc217c2d84f) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1fe3ec778df)) (leaf 0x3183305609011a2284200c)) (.fork (leaf 0xa213424811) (leaf 0x1ca32462885))) (.fork (.fork (leaf 0x15a0c416825) (leaf 0x16e2a453827)) (.fork (leaf 0x108a0f) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x4007c8f61e83a06c0b8)) (leaf 0x1922a444887)) (.fork (leaf 0x18a13422805) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (leaf 0x1520a413825) (leaf 0x1c62cc538a3)) (.fork (leaf 0xee19c31847) (leaf 0x1c237c68861)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x2a04c02803)) (leaf 0x1aa2d44a885)) (.fork (leaf 0xf21642a819) (leaf 0x1e2344668c9))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x3b05e0b015a2a84602c)) (.fork (leaf 0x1f22043c869) (leaf 0x1e23b45686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨(up h 31 [32, 23, 63] (by decide)),(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨(up h 40 [38, 36, 8] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩⟩,⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 83 [84, 91, 19] (by decide))⟩,⟨(conC h 3 (by decide)),(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨(up h 34 [38, 2, 98] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨(up h 20 [19, 18, 84] (by decide)),(up h 81 [83, 89, 113] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨(up h 60 [64, 52, 124] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1141f7)) (leaf 0x14624c42883)) (.fork (leaf 0x3004004107c0e018020) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (leaf 0xca0d412805) (leaf 0x1be2fc4f88f)) (.fork (leaf 0x1c619431823) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x5d03a)) (leaf 0x1a626c49883)) (.fork (leaf 0xee1642b853) (leaf 0x3a06c0d019231844048))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1762bc568ab)) (.fork (leaf 0xf21dc2b837) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x110a1f)) (leaf 0x15623c4688b)) (.fork (leaf 0x19616c2784b) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x16a2a452825)) (.fork (leaf 0xf61ac3182b) (leaf 0x1da3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c628c31823)) (leaf 0x14226444819)) (.fork (leaf 0xb614c2581b) (leaf 0x1ea35469895))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1762dc598a3)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1e23b4748d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(bitC h 58 1 3 (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 79 [71, 95, 111] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(filled h 28 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨(up h 43 [44, 41, 59] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 85 [86, 87, 93] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(conC h 7 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨(up h 37 [39, 45, 101] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 82 [84, 90, 18] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d9a5b7c9ed15612db6188888c96d700dc23488b696a71c545a94b6591a2204c45e882911961e8442f871516a615f445e85f316ca18f25b3c2190426085c5b387ad11952d9e46888bd10522c7c5b38ab310c222cc3f388ca96cf234440988bd1052217c2ce8b670c7e17cc5a9c8d10e3a2d4a5b4c80311952d9e46888bd14ca298431c8a9511592d9650d862096c729ac5b0ca1b155d2d7e5358aae96bb1d0c5574b5b959e2cbc0f3861496b32c7c5abc59d15652d5604488b896a72abc3a1886311612d463cf87a715652d3e109822516112d363a1876c969720cc41588bd078a23425a4c8cb0f661b944004b4788de16c25a2c315062222e424d88c89687161c2b68ab29683204c4494b3f80662cf604780ba967715dc2b38ab2967322ec09e81a8966f0fb443a88d0966b22ec0d78b3382ea2cc60bd8ab0965f04bc2c488ba965b22fc436851f0cc12cae396872b0e4a02ec01f88c6965301944644b2788422342592c5d102ee2acc5648ab096471e644044b21883e234258fc8bd0b2217c431f4b1d87261f7c45d4b1b8dca2b7c16788c6963315ec2698614962f2304080868c962b1a344604b1384ee231a588c8cf10f12c3e467883a961b23143564b0b918a1aaa584c69311812c1e31681fc960b008445b4b038bde2bf4580c3bb11792bfe45f83eb02ea077c1064afd8bde17ec57dc1fd11792be62b9861495ef086c10b88bd117e17bc30d4a45948a232c40487d10f8e2bb257ac21303f92bce409885a95e3232c372880295df1e9c42d4aed8b1e16645594aeb90262152574c82910ad2b9e052808905aa0302572c8c5116e232412f86a895c716542d28ab295c3231c126829d04d92b7e46386e10dd6232456ec24d04d92b6e46586e10fba200256cc865111d2b5e3ec87db11762b560948ad3838606a2568c0a7015222f455684e915822aba567c08d1172136c04988b6959b2b3445c8495093a22dc03188ba959b017c03388b7093222ea565c009122e002a564c009122a002a563c0091226002a562c0051222001a561c005121e001a560c005121a001a55fc00911fe002a55ec00511f2001a55dc00111ea000a55cc00111e6000a55bc00111e2000a55ac00111d2000a559c8cf118a2372558c8cd1186236a557c8c5119e2362556c8c3119a235a555c7c500152aa63e1800a954f1f040054aa58f7e002a551c7bd00152a863dd800a953f1ee40054a9d8f6e002a54dc79700152a663ca800a952f1e4c0054a958f22002a549c78f00152a463c6800a951f1e2c0054a8d8f12002a545c78700152a263c1800a950f1e040054a858efe002a541c00b0efa0022540c00b0ef6002253fc00b0ef2002253ec00b0eee002253dc00b0eea002253cc00b0ee6002253bc73d000d29d639d800694e71ce40034a718e6e001a537c735000d29b6387800694d71c340034a698e16001a533c709000d2996383800694c71c140034a618e06001a52fc6ff000d297637e800694b71bec0034a598df2001a52bc0070dee001252ac0070dea0012529c0070de60012528c0070de20012527c0070dde0012526c0070dda0012525c6d5000529263698002948f1b440014a458bd6000a521c5e9000529062f38002947f158c0054a3d8ac2002a51dc55f001528e62ae800a946f156c0054a358ab2002a519c557001528c629f8002945f14f40014a2d8a76000a515c539000528a62618006944f13040034a25897e001a511c4bd000d288625d8006943f12e40034a1d896e001a50dc4b5000d28662588002942f12bc0014a15895a000a509c00309560002508c4830005283e2408002941b11fc0014a0b88fa000a504c4590005281e22b8002940b11540014a0387020022500c37f001127fe1be800893fb0dec00449fb86f200224fcc377001127de1ba800893eb0dcc00449f386c600224f8c361001127be1af800893db0d7400449eb86b600224f4c3590011279e1ab800893cb0d5400449e386a600224f0c3510011277e1a6800893bb0d2c00449db869200224ecc3470011275e1a2800893ab0d0c00449d380120d0400549d180120cfc00549cf80120cf400549cd80120cec00549cb860200124e4c2ff0009271e17e8004938b0bec00249c385f200124e0c2f7000926fe17a8004937b0bcc00249bb85e200124dcc2ef000926de1658004936b0b2400249b3858e00124d8c2c5000926be1618004935b0b0400249ab857e00124d4c2bd0009269e15c8004934b0adc00249a3856a00124d0c2b30009267e00282b1000d267600282af000d266e00282ad000d266600282ab000d265e00282a9000d265614a800093270a4c0004991852200024c7c28f000126360de8000931706ec0004989837200024c3c1b7000126160da8000930704740044981823600224bfc119001125f608b800892f704540044979822600224bbc111001125d6087800892e70434004497181f600024b7c0f9000125b607b800092d703d4000496981e600024b3c0f10001259603d800492c701e4002496180ee00124afc07500092576039800492b701c4002495980de00124abc06d00092556035800092a701a4000495180aa00024a7c0530001253602880009297013c0004949809a00024a3c04b0001251602480009287011c0004941808a000249fc029000124f601380009277009400049398046) (q (ReplayFast.packedGroup 6 0x8dc63388d11072305c33a869511662d9c6458ab319121e744d5880318fa2022645c86111a1322645e8ab316ae1e742d9863910062024277893718e631e45684c678bde22fc11685f5041a05ec0c98175116e0ee41db8ab118ce19d434a8c8907522ab4066854f117132265e183d3069d319e11685ef0bea22fc106817502f60edc5588193032222dc11c8c6717860f4c1a74bc384aa097446388c90f622f0a633c3b90752277455689c5139226fc20e8bfb18ce1f5c643c2851191319e6338c7910092cc6598820c98f71eb463d4c7f91a219b443888b298f731ac0e186150af615f42bf861b146e08b463d8c1711a2268c45e8c610bde17d445f80c9041a22e40c88c7f0b66188c2a7869493472d2c1dd885a98f718542bd88b70afe186c4018809126e23240308c7b117a07745a5885b07762d2c49b88c9116e018437288c7049a268c6138c5c990b22dc4bd8981177a255c00c49a3916e25644b1801898d7070c30a857b116e15f42b9857f0c3628dc1168237047231dc3d68c6b11a2200c4048937119201841ca81ab18b2268c63d88bd013a2542632c0ed1171268e49b88c900c20e5463c89a3155931e64648c830dca231c126828313760a224d1c937119201841ca81ab11a224dc4648c83072a018437288c7049a0a0c1448a03134631e43e38c6d1565268e18e88b90a9e1a5433a8c6f014a22f263cc8c718f21f1c55988911592219445f817515622e4c48c88251626217c4da872b18e5316649b88c9190622dc12c8c590512268c4d28a0300321b943e38981118e2acc5648c6d17262ac2635c23903861eb411681c5037e08dc30d8615146e15fc2b9857d0af622dc6358c771006202449b88c900c20e5464186e5118e093414182891376319455689a5006a005a632c6150af622dc30d8c7b12a231944af801898f718542be857b18c231ec63f85b299071b9c15088c698fb24dc30a857b0afa318463d8c7d0b6532064d08c5898ff22dc4ac8963006e2c1263ec8c9116e1bac37288c7049a00ec1418017134a26fc4ac8aac98f71f1c5ab4951917a31c42fd81db117d31ae63b8c6b12a21eb44018c790dca231a63cc2cf05a621524a8cc770f5a25444014c77982e2fec593495198e61b8437586e50aaa2324463869500c209346378b21164e265419689af17f62edc404802d072a234c0d58951051131d637188c898e702f447080c098e307ec45e4c6f8cea19b445e88bf03b607ea635c9b1135a26d420f8425182e1eb440188090f5a1f1c3ed8ab318da1f5c4648061035627f46354c6d904a2bca635cac918d22ac412e882510be1c9446382a106d62c4a634c97b02ea2c0c45f4c678dc22012632c8bd12b6255c0fd4c638ae61772630c61b18bf17bc2fa8c5d841622fa62dc7d711952b4e45d812b15a5316646482590505315e566805d17e2232262ac315063a1d9c629c6e11191314609a8139116e313e23185b0989b19d44594c4b91920a74624c24d0505311e4bd8ab0988b2324142890b0511310e468821b07762c82620c71b0e262aba61fc8b90a6624942984c3d917606a40d8897b13ee2ac261dc7ab10a930e63728766986f038c45c4c35811601f45564c338ae230c62fb8620985f22f42f786810c7d30b656784f918572dac05d4c298436084c10e88d1117e21944594c2791a2219433688b2984b1f644654c2385d20bb446386e50d7d30861508802983f09b44634c1d8a6622e260dc4350479306610b8246982f1fac3f38ab2982b0e941d38614982707e445e4c118a12144c46a4c0f842e090a606c8b9177e2abc287853296af16445ab4c0b890e123446a4c099176126c3f285dc980f1a344604c058aa6153c1204c03959e023c30f4c01959e186c310808f0af622da5ffc42b17fb085c1204bfb8fe21fa45594bf582522fd25fcc221042e2f045fbc5ef117d2fd6095812f116e2fce26b861497e322ec3ee85dc96b322f45ac863e97df07a440d861497db204c42a4beb89ae15ec30f4be98e662f9e17588c697cb07dc45e4be38b2e16e25f0c8bb0f4e1e7c55985dd1546178a5efc8b711ce2f7600d88b697b722e42a7852c97b322e428c853097af22f410d81f697ab2efc55785f30c3d2df62e38b7c97a7086c45e821b042e088445f85ef0c792f46334866d0cde22f446883bb03ed2f3e45c852d0a62297c50e8aae979b154c2a580c497972b1c1a74bc9917214742984bc7918210a44688bc58cda1a4a5e1c8cb0dbe1f5c4004bc18cc222fa5dfc4cb09ba2aba5dec1ff11792eee56083a305752ee645d85dd0bc62a8c5be4bb78dd61b945dac275118d2ece28d80d5117d2ec646085490d192ebe460854f0d192eb613988c6975709c44634ba985ba0b445564a8d90b2215454687a115652e9e16c82cd15592e964608ba38cea1a4a5d0c5df11752e7e2cf815511792e762a4868c973705ec1c381aa9733118c5cbc56b0b752e56465879d10012c962e68b2497270dac1a74b918436091a5c7c8c1021208f24fcc41b13f2107a5c6c1cb03d92e2e465857d0ad22e26401880115222a745594b87916e023c09a8016970b1f944464b838e962aba5c0c8130c352dfe45888d096fb17045594b7b8bde22fc10b8afe96f317bc30e4b77959e134c2688b7581c62dce02d88b696e317bc30e4b6791a222b453888b296cb085c109821916ca) (ReplayFast.packedGroup 6 0x1cb438e88cb0802247c20283f307d623446cc87590dc235fc4648d9b0ff633246ae88bd039607ec04e80a5155a02546664d9b923e204c44b4c01959a12446a388b69b330fac468871511960ff4200891f10262d9444b8c050fa21f1c3ec88bb1b321eb446588031a7a300460b4d998fb222ec3eb88c903862b5c1238acd00ca04246c74c018b722d5c51d88bd180218845c684d71a752bd657a88bc9b2f232c3ec8897109a20026cac4911b2706b445d4d91944e2aba6c7c76b1b17362c2964d8d8e8623426c5c53114e62efa6c4c2130485361e3eb88969b0b204c0f6857b09ae240c3104d8381fa03044b782469b031c5438e852d0a5e1d6c6028d43117e0fac6bfc2130432234445e8829116135f651c8ab29af721342d84d798fae23226bbcb570c7535d62bd85730afe22dc45d805b035535ce5ab85ba9ae3207430a4d6f8a322f026b6c7430ed535ae30f8beb0ae62ce445b4d69982e34f46b3c5f10c3d35965538ab29ac71e9460b4d6191a2357e1f588be9abb2d2c20a88b49ab7287c5e04d599442288c5e04d57917615d42488d209aab34ac5ab8c4f0b6e11a46a9c0ff1aa3022405d4d4f8dc2232402e8d469a9b17bc30f4d4b919222ec45b8035049a0a144ff8d3f156135264af8aac9a8f1b845008d45849a23226a1c50f0a322aba6a0c4d10afa17bc3104d3f824a06ac4c0801c9a7b15f42b48c169a7704d445b4d39889e22da69bcacd0922126c62588b69a6b087434388bc9a6722f45598b570c0a18fa698c2791a5f09ec4694d2d937a272c0754d2b96f216e440e8b569a5304142a988b89a4f0fa420f4d25916e005c46f801c9a472d244634d218bba22ea68fc8bb0b82178268ec13503d9346e2a785530479346637088ca9a2f03445564d158396075445e882916ae18fa689c86f117d3446233857b0b61343e0a8814b11a525b64b688d29a1b028405188d29a1715cc2d84d09826a06aa683c07f012232d2682c63d1179340e2fc8bc09a03318c45d4cff986e021c45b4cfd8bea076c45e4cfb97f222f267cc20d117d337e0448cde99ef230421c823c99eb051c0a188d299e709a44694cf1917e088c0ed820c96eb186c30e8acf12522dd2677c14902a62ac263ac2a518e933b61c68ab099d7232c3d68cd899d306c447781ae99cf026c15d4ce58b36235265dc8bb197606ba671c8cb0f5e3362670c2e319bf00fc05d4cdd889622da66dc26f11c62c4a66cc8091195334645c805b19a1335e45988d099ab1a6445b4c5998b2232a669c4e109c62aba668c097186d333e45a88d0999b092415d4ccb91a222bc49788b49993234441488b4998f20144654cc58d9a2322661c2170432327645788d09943328464e4cc1875e0e944484cbf8dca1d9a65ec8c9050e239c1464cbb917623940d64cb98cda19d445f81cb117932de4098af8996b0c841928aac97e715ec5f94cb3821232645d38cb198c2029405e4caf8e9a1daa656c0c9019a2ab2655c7dd0dc22012654c8bf041225941064ca7829a05145584ca58bbe17745538b4298c331cc05d88f718c1328e0e581db0c3d3286112866f117d29be4648a6f0d9d327e11082271182327633b88bc993701940714c99813a01fc0624c9790ca2d0264ac7d91119324e0698bb3155932463b58a610ecd25164648283128a0a32647c66d0d21251e45b845312461132646c8b900ba039261ac8bd03b607f263dc7cb1565280637086eb189b0a0c464497d916e00745d6897d13e62ac262cc809126a2012635c22d046e08e40df81c30c36185451b857f0af615cc2be88b718d631643d68c4d11a2305c4338809100624dc4648061072a320c0d58a0118f623243e38ab315922ac412e8283080a224263dc97b02ea2bf445f4c4d989a17bc45f8c8507d6224249dc8b712e2234c017893b00393136626889110de0fe445f4c4d98b2254445e83e707d20fac45f8afd189a216c42a8b890ec222fc34a86450c8631ec45b805b014a028404e8c35155a0c6c0778c8d128e25f406b80db002a06340c58c530355323645b8019160a098401b85b302aa31f60ad8ab098f714cc45c4c4d95fa254445e8c4d116e029404e80a7155a0e8c04883e518f602ec2aa8c7d118e11bc398850498fb279c45b825306d62f744be8ab098f700d401b88c70b66169455986e516922a744014c4d935a027416f8aac98a72c741c88c5310012f6e566805b17b531a65fb88bc98b3316445e85ef117e321463488d11072305c6264c698bde22fc6428c67116e0ee41db83f707d60fd44498c8b0fb61f5c5598b5711921e742d98061035631a45588bc318f6231c239801718ff01fc630c091155931ee45b803b1726005c00e83a911be2ab2642c86707f2234262ccc67116e0efc5a583bb077a234460b87ad1006202462c893703ba2324030839503562804433893711920e544688c1718ce22cc33a86e5118e224445b8061049a06ac6428ab107422e4a635c6150af622dc2be85730afe186c51b822d18d631ec6338c61077e2d2c1dd83bd11a2305c62c879d0f622acc4638acb18fe22fc0ed820d032605d4558825517260e84644c86119171f1c4494c59982e22dc4018809126e2324030839518f206ac62c8aac98cf1eb45a5885a98c3070c30d88bd0bde22fc11685f5041a064c0c885f318c231ac63d86150af622dc2be857f146e))) (q (q (ReplayFast.packedGroup 6 0x3abe465879919b22a4442b4ead982e2342755cacd0bb2396a754c3e707e2234433688be9d4f17647134ea5807222da751c6df1bf53a86041809915593a7e24788d49d3b16046274b7596ea22e26c7cc911b1d36266c488c09d371a244414e998d121ad274bc7570ea93a563fc86b29d271fe423c4e918ff2129a747c83d0d613a3643f86ae9d1721fc2514e89873e0722743c87d10f5344e6428d129d0b0b9439488c69d0711bc2398e81959e02ea4b8c9711b59311e1b28c469b1f363c45c4b97807e2e5a73fc8011195337e66f88ca97872f0c4654ca5994a22ea5c4cb8911952f862d68be0978f10dc5e34b8b8b5a2e2a6f8cdf11175339e5608ce69b5f13446d74d7f842e35fa6e0c7d91b8136766ce88ca9b4f11bc6d34c518252314262bc05b18ad323e64788c0995732ac4654c6f994231ba60dcc1b1181303e60788c097272b1c5c94b9b973622ea73ecacd093d2b7e3728ade9a5b34b445c4d5d90ce357273dc803119539e634988c097ff2ffc4604bdf97be2c124fcc9f911a139de5628302956b2ad40154e75841e22fa739c209117d39c610288be9cdf106c4684e6d8cca22fa735c69111812aee55d85ec9cd3178445d4e678bbe22ea732c80b1195398e34788c095732ae42a04e618cba22fa72fc65f117d397614488c89cb706ac45d4e5984de231a72bc8ad11a1395629988b89ca7007445b4e518c7222f2727c663117d393632088bc9c9718fc45e4e498c7622f2723c52f11713916562873e9c872afc2b24e41957a1312568c09f15a138fe56187109c7b1b044634e3b883a234271cc207117d38de20c88d09c6b108c4684e338d9e2322718c6c3118d38be5638784961f2d2c5874e2d835e22ea715c23f118138a60d888ba9c4f06a445d4e25848a2302711c2431181388611e88c09c3f09044604e1d8bc622ea70dc5311171386629688b89c2f14d445c4e1588a622da709c451116d384607388b89c1f03a445c4e0d850e2322705cac10575382614688c89c0f0a2c4644e0581ca22e2701c01f116d380600b88b69bff201c4654ab7956e12ca6fec6bf118d37ee35e88c69ba32a9c6e84df9917237de2a78532964b05fc5924df583a2180c45e4df3917e28e451d86629be304d40d44def9176364c0d4817b02ea275c5584da1838636826f6c6cb119137ae0478de9806a02ea6f3c6e510193796215843511a2209442b4b37990a2cdc45f4de3902622326f0c8cb1ac6200c3ea8c169bbf02740528aac9ac7232c4008d631009377656087009bb7084c10d88bf10ca2342623c8bd06d60f3462381fc9bb333f40e586169baf084c10d88bf15b223426eac7f30fea23526e9c8cb0dca1ec44004dd1952a35f26e7cb570b7137362688af89b9717bc4a84dc98b96170c55949ab936e26ac0604b97806a010c5cb88b69b8f0e5c1cc8ab09b8b26e41978aac9b872b34032805b119222dc34c86ca965322ec3ed87d7165206aa6e0c8bb0fb61f5c59481a89b7f10f421d88d49b7b00fc02086bc9b7722ec0328391035136e6656820a9b6f206c1d288549b6b22e418680cd01d136ce46587d9100136c646581c319be22ea6d7cacf09ae02ec01988b69b5b15ec2b988b71176016c59c4dab8af622da530c8d114c2298c4584da98f5e232a6d3c46708e622dc49cc087017525c62bd8d75116e0644639808712e202ec0778939129a234a6d2c5b3146616c266fc7d9100136763d688009b331cac6cc4d8591961eb44004d999b3222e46c28d9d080a0bac07f808919be334405d88b7008615ec4658da38f5a16c26d0c8cb0f5a16c267fc82910b5367e465824718d609026cecd99117236144098403080a0bac07f8d9d0386232c3d68d9f1aea15ec0c88cfe9b3f185461685b09b3b36146cc88b91026101407f8403123e367430a8acf186e01944648d87119536762bf85730af62dcc0d44d85923e204c6c2889695db20044654d818c3a287c30a4d8591761f644654cc99532216a6cbcc1719d534a66a58ad69aab118c45b4d4f88d6117446a49ff905223426ccc72b0e5a1c74465891f1b32204c44b87d70fa21f1c3ec8bf313fd352e56680650a5927fe45d88c91026232c2018401080a22dc01a824d00c20a146a389ff0f5a352c56786150afe15a40d5801d156626045648b8915622e4c5794d4b919222ec45b8061049a0a144e38035017e0aec00b801f027604f44af8d4b0c3a2ab456480a5156617c445e4d998e561cb438a871d1196247c6cc88bf1a86353c6aa88b7006a023c05d8d2901fe14c45668d97026a22ec3ec87ad1001365e45b8813002e225c1268d789aab353c38a871d1b3222fc6a1872d0e56232c1fe8401123e35546948d1b180a15142a68d971176070c3d6880110061f443e38cc91b0a2b3c6c0848515da110c2b585b3199b2a545594aed8b6216e422d8aed16ae235445e87f3043623426c2c0bb1b0a11a42c185b0999314a404485270176361401a84690b0616dc2298a95147a2aca6aacc3f01fe022466f80bb08d21eb46c285830b61353e38a871d1b3222fc6a1872b0e5a232c2018401123e10143b08d9b01fe02246a78cdf018202ec45b84691b0a35542c18d7b112d355620284031a9e22dc04480ff0dc223243e887c70ffe1f6445d806501de28044e5895d049204e45568d55014a22f26cdcc3f0a6222dc5668d469b33) (ReplayFast.packedGroup 6 0x279c4f18afa9e730a6c14b8767192235b4464871d09263ce27bcc5110a3a324c5608aaf1eef1c5477f4f7583a2072c7304ab789162ada7b9c5930b6d34c605180a11a62377a7b8c46108b637527b7c38715613c8e45d88c11e46070c4098f6d1c4238944838b6511a222fc43288909edb204c45d81c301fe22e44468bf511963dae45d87d70fb6232471380611ed3352c7b3c4d7116d3d963d688ca9ec7376c4484cf581fe04243d6885510b63d4c38e882919ea3d864688f37842e22fa67ac8b91a86223470d8acd15ad3d3646388bb1e9a015c4778e2d02f605cc76581711e1e33d459a82971e6d3d3645d8e271c522e6c1c7817902e63d345584f5b8e4a32fa7a6c8c71d9633cc72c828117553c8e45d88c11e463d347ad88131a5e3d646ed88909ebb021c6d586149eb322e44098e25143e3d6461b4a1f959e021c45b857b0c293d6645d8f59119534be4098bf3116e2304448888d1bb638940e281bf18b6232c3d687db10aa2fa46978725118d34be63980a1014623240308eed006a093414b8cb11a5e321a7adcf4d1e4622ec7ad88d1143e22e40448c3700ca3d744644f5f818223ac0624f5d98b6232c67588130f5a216c44c8894943f230450f8ddb1026224250fc8d1143e232c3d6881310aa216c44888990ec62da27adcf4d11823c8c45d821b1c4a387c4658431143e22e40448c371eb301940ce819111922ca47abc6e11b09287e46587ad1ea6204c633885510b62fa4392871d118e37ac45b8f45153218dc4468a1f0fa22acc6d2859516d62bec05d81cb011222fc6a18c3e9ea71c5442b8f5594d21db27a6cf23118203fc08488131e9a23447aa889110c63d4c7a7c8b90e3a1c547a74f559e561eb44654f5390b23d4644d876c9e57234446080ff117222446ed886310aa1c7438a8bbf1e92395279cc8b9155e3d2479c4f4d9026230408480ff1172232c3d688550e4a1c7438a88c71e9a378c44887db1e563d3e5578bbf0c36289c72a4f4d9182042445d8f231026086c46587ad10aa1c9446387150e3a03fc45c888d11221f5c3ed88c91e562e1c7a48c3e9e97124c70b4f499a8622fc55781cb0a2231727a3c51d0a222aba7a2c5b9124216ca5c3c8b7006a09340308b869e8722fc0e98f4182ea33e279fc8cb0db61dac5258e649e7b1f1c3e88b569e7722dc45c84c91c2e289470a4f318a0e3cc2511ce511446392a79cc4c91c2d3cde6798e589e6b022464d4f338a16145446a4f2788b62352798c50d11a934ce46586e915d93c8e791881310aa1eb44654f239e46204c69988bc944322f44468891153e218c5ab8ab314422aba699c725118e232c3d6885b143e20bc31988bb111a1f443eb8ab311923c945cb85b90afe15ac45b808f16a709340308e009e5b22dc5668df09e53230464f84311c3d288645e86051c92286c5108e549e473c8c7948813117a22344488a9f1e5a2344414885b16a61e9c3cf8d329e5b223438a871d118204245f488bd08623cb44178f310fa2232a798c8c11c3e085c7984f299e4622f44098f2911a220a442d8b530f4e1e7c7934f299e46204c39288c70e2a1c745f488bd1e5a211c41788cb11823ca410b8f310fa22232798c8bf143e22f44608b5715663c942ff8e4d1e5f22444368aaf1436139c5108e5501fe02240604f2d90b61eb44654f2991963ca43e8888c9e53287c45e8f291e4a2aca50fc8cb0f8e2232792c5f10ad21872794c8cb117a3ca4792888d11221f1c3ed8b571e562abc50d8a1f1c993cae45c8a7114ee366c3b54f299196230404480ff0176010c2d98b570f8e2232792c8bd117222344488e550f8e3c9453b8b57155e28847264f279a6621844484f259a8622fc0ea8a2718ba14745574f1d943e3c72791c8cb0f5a204c42a4f21811e22da78fca73155d33962cb8ce49e3b286c6824a6b917a20c45358e509e37165c2cd8c109e33232c55385cf1cca1b5c46a4c3595fa30d445f4f17844a30d278ac8b9195a383a5bbcb7709a222e2789caaf0c023932788c66d197222fc1128afa9e1f092c5e54f0d95ea31c449f896b11a53c2e2e885cd15653c261248e0a9e0f1cac62a4cdb99b6231a544c5b11b4a2a22782cb5d0ed93c0e45c8491099e3862780c6db0ecd3bfe5ae876c9dfb00e45704efb91a2327c7374c6f92a231bc77ccc9f11a13bde4ab89b715593bd611b8b1496e713442698b7311713586335867b1ac13bce094812f0256185426988b69d8b0ec47624cf384ca33ca5aec74916b931f636d8769149620325cfcb9f18f93bc62b58581182d3bbe70c860f1a413bb6464806118913aee7348d1f1d753bae40b87a710a93ba663889f11779312662488c895132a2460b4ee78ade162c60b4d978aee159c6cb4ec99d9233625afca2116bd3b964f28bb49dc720a46824ee196ae16ca753cacd1d4d3b7e5a58c129dbb305c7324edb8f622d1a76cc7c915653b465598c171da13b5e3f288969dab1cc461d4ed3959e025c30a4ed1904a335a767c4631b453b3609481ec9d970dbc1b48ab09d9324dc5b44ec784ba2f2a762c2511c153b0e5c488569d8310a421b88d10cda2c2275fcc1719393a8e46387311d45343e4178ab29d47231c34c87ab08ca3a8a67accf51a1e2ac275ecb8910b53aee2e38ab29d73070c1234eb783c62bea75ac82510b53ace3cc882510bd3ac633486751ac1)) (q (ReplayFast.packedGroup 6 0x23f40774ff598ca23b47074ff39fda3fc62b585811fdf2acc60b879d19b13fb62dd85b10f4a2d5a7f5cc1719b13f8e17488c69d6f230407f8fd51d6e204c7f18e1f085e0f8446588d10f5a3fa405d8acf010e22dc2bd86149fd33fa44654fe3902622347f188c09d6f230407f8fd501123adc70f842f07c2232c46880bb0f5a3fa65b58dab0b62231c69e86e516d13ade4098eb711193f9e6e988c69fcb02ec3728dab118d3ade4608fe396ca22fc40988cb0f5a3f8c45e8ae51e7a17bc3408eb69fc7376c4484fe1902623047128e2116ca10bc45f88d110ca22427efc46716d6231c577c2e901752696185831915593db643588611ec13a5e10b88d09e4737cc6664fdd8fae232a7eac8c11faa3f744098f231d2e389440980ff1172223444881090216287c7b688590eda2be45388a69177d3a5e7ec888c9e473f744098fd511823c8c08580ff021222e4448888d153e287c5f688590eda2d445388a690ad22efc30a4a1f902622e45f988b717d23d3c392886d14e229dc46388bf0ed6386c72a8035159a1b2456788c9049a0a847008e03176a307c2bf897913ae279430e8ab119fa0e2467c8a031cb93c8e7ee88131e46287c45c8bf31122223445b8a9f11961f643ed87d70fa222ec46480611026232c3d6885517d2232457988b718e63a5c5598b8915222a646418af10b7216cc463857f16d6093405d8bb71cba26944dd8d25144326d45564e978ad236946168614943f3f744098a1f1d2d3cae2be856915652b963e387d11f932acc2b48dce9d2f204c46587ad10aa2fa405d8dab0e4a231a6d5cb6b006a36ac2d84fdd90263f744608e97021603fc45c888d1f923f6445d81291ed6232a74bcfdd11823f547128fd9111937166ef80c49fbb204c7ee4b0f9bbe03027caca39147a3e527eec88d1fba1f644654f2f8caa18827eecfdd11823f5479188bb11961f5c4648f2f161e042c0848f5b118e2e1c6e28f9311793a5645c8f39187d371645d87d7119204240858f5b118e2e1c3d688b917da224461f8f530e3a29dc7a44fdb9bbe2f5a587cfd51fba232c3d687d10f8e3f5c45e8b0f117e072c4d18fda961f3c8c7ea88c11fba22ec79788b91c4a3f5c4488e1f086222f40e281bf11961f5c3e887c70fb621b458788cb0f5a2bcc5f689a31f36298c3b08ae3177e2e2457e85690c4128ae45e8ddf14552c3e45e88b911921eb47ad88c7170e30fc79c88590ece1db45a582a114d23e3c6a18e191a962b046ee86a70892111472e85b71a622b8c5eb4a2b98e20f0c5564f2f9182232c3eb88c90f5a1f443e380ff01123cbc189830b06323f5c45e8ddf01823d7c0628be9118e2dac42c8af118721b945a58a9117121dbc6fd8c7117ae28ac5348a4b039e2b8c5878dc50b6e20fc420856b1d2a3a5c5728a4f0ea53f7646088d11fba042c7918f2f1e5622f4510882915dd3cae460810b1e561eb44654fc38a3a3f0a7eecfd513c622fc7eb88cb117a1f1c3e887ad0396319c7edcf9b15c62bea797c8c101fe02244658c5b1fae1eb446488bd06260c2c18c8ddf01823d7c5f488c710b21b943b788a516d13f564608fd50436327c10b88bd117e3cbc40985ef16f222344488a87153e343e45e8b591e4a343a67acc1f13ca2ac2797cfd510263cbc4608907111a3f64710810b043622f467a88ca9fb3070c45d87d911953cbe4608217117e086c64f88bd111a23047eb810b0212232c3d68f3d1e5d3f5e46587ad1e7a3e6a7eac8c111a2204c5b288bf1fa721944484f8591921b747c24d1590ca218468a88be9fa320a442d4fcf98b623227e6c8bb00b637c27e5cae315962e7a7e4c7d911953f1e7c784d91eed3f162c288b69f87324c2888fc195862aba7d3c13302623e9c6904fbf8a9a23527dec7991f7720bc42d4fb98d3a37727dbc03f175202ea7dac86511253c8e4098f229f6727d47034f2391963c8c3ec888c9f632b340d08d209f5f16e46e88e689f5b2cec2dc4fab987e22da7d2cfa51c353ea645c8acf011e38647d3c491116d3e962e98e60944322f44148a209f47372470e4f1399263172797c89110da22f442a8f5317d21c747978f129f432df472f4eb7905e392a697c82510b93cd63da88c69f3f218c7c14a2190b621643cf87150e3a28827cecd3511a13c8e46088bb1e46042c7ce81c31c423894483881316ca234445f886511213e764608f230216232c3d6881315e621545f48f9d117a20bc7cf87611b093e7e79e8b3d1f3d3e7646587ad102621547918f9d0ec236127cec8c111763c8c46587ad102621545798f9d17d2319c0858c5b0f8e1f444648f351a5e2cf431b8ae315323adc7accab301762dac6d24f35917622e479a8f589f3f1f1c3e88f2515653e764098ddb11213e6e4098b3d17d221527ccc2dd1e113e5e3508dfa9f2b3984721859318213e4e3d68f3d1e893e4656680651c8d3e3e26484d9155d39de1948e769f1b23246988f7d1212321a7c5cc8318993e264688bc11cbe28fc7684b3d9e8a16cc45b8b6b16793dfe468850f1efe350a7c3cf7f155d2d7e5398b5e9f0b1a646f64f83899613747bb8bbe9f0330fc70d88b7159a2b4a7bfcb5d104e2dfa7bec8c91c1a31341248d30929f321c626894f131e234a7bdcaad1bbe073c63849e390ca224279cc7150e3a350a774c8c7117a3ba467980a3015e02c44698f391cb2) (ReplayFast.packedGroup 6 0x2b7a7a0c8bf03ae3d027b7c8bb06ca0dac7b78dee941b1e9c5064f239bb6084c7914fe19fc2390c409888c9c8722ec3ec88ca941b20a4407885e9fc33f846f14b31917e40c40e58b30947b05ec67c501f84aa2e4a818c38f20613f867ea88cb0fa21f1c7f087b1203e3cf480385b30dca35ce46588c116d22e2c69e88d1085e311c70f8f37985e3cda80fcfd5118222f480f84391ae6387a80fcfd5118222f462388d11d6e22e44658fe10f621f1c3e886e516d234f460b87f50fe63efc80f82ed0ede1d9c454889f0e921d0c2a68891177e207c6819025042617f470f83cf147a16dc22f8dd51e6211047238a0d1c8528f645e8ae30b2628f45f28f311ff9407e7ea88cb0fa222f462388d11fc21ec43728b69182e407c69e90391d0640dc51d861ea0733f5446588bd188e23447f087b10dca2da469e85b0956f153455b50379a7a1ec42dc501782f2234a80fcfd511963f843d88fdd1192407c79e8b3d1e8a0ba417688b7011e0184372901716d1407e7ea88cb1fc21ec445e8c4711a2407c69e86e516d1407e7ea88c1117a407c21c8d731c3d3c363728b68a03f3f5446088bd188e234475b88b911963f843d887c70fa21b945b4901f05da1dbc454889f0e921d0c4488bbf1a06328c2dc821315c6387c1e78afaa03f232c7f087b11e4216c2610cd431c8d3c865b584671e4202ea623c8c1085e403610d8e1e9857084c70f4fe19faa230446587d91fba23243e387db0fa23f840df81c51d6e22e446382e91856387c21788d1201a311c80080bb159e35a461088bf203e15ec2b4857f116e406c559806116d22b2456f836b2069308646887c70fa2219433f85ef19ae15a430f4c4785d222f46238acf1842204c30a4c21919215ec2b48d3d116e406c6108c73012201841268d311cb9311e17480bb006a22dc568c81317e540364658fdd1192231c5c38f931faa230446587db1fba232446390311856387c21782e90fb23f840df81c5117a40340f381e315a222fc67c8c5d032205ec0bc9035188e0ef47864ad191a2204c4f1500d91a20ba43ed80c1201a2b445c681cb031e33e440989e295a3234445f881313c5403641083ad13c6377c45f81cb19f231740c889bf1f1930ae46388c11fba30ac567900d04362b444098af695a322f446488cb1f262e1a806cfd511823f7446488c705d230ac56788cb0fa2234469a8d73117a40346b48f93116e31cc03087ad117a232c79e88d10fb62b945b4883518f239445b38ad0a01b230446588c71fba23246b988bd1f262e1a81ace5b173605d45584d7390263d8a615cfd5118e0ba446088cb0f8e1f4405d8b6b006a22dc615821b117a15ec6b94c29865e0cac5564c2b918e3f5417488c1017600d445b8b6b11961f1c3e888d11a6a15ec6158d73117a084c3d685b71e473c8c6f98c2920672a64559503186d60eac09b8f0e9e1b231c57a8c711e1a27cc05682971cb13f867ea8fe105d2231c6e98fd51182388421788d108723adc45c8fe105da232c17488c70dca1dbc3a487431c4a3f743ec87db119240c445e9033159e40d445b808f00c22ce48065035918e1f6c3ec9035206e389a819c8c70dca1dbc81888bd1e7a1f6c3ec88d10e921d0c3d88bbf206622dc0308df11672403630a881f17a940ce7ef9032a063234469a8ddb04263d8c681c8bf11a2207c5308d0316b93f867ea88c11c4210bc4688fe115b222fc5b28e249f7f1d3c2a2876a998710f421d843f16ba330c3b587f50fe615147df502f96ba1daa7f0c8c11faa3894710842f11a234d475b843911963f743ec87d10fb61f1c4648fe1205e40c410988bd206a364c713817502f615fc81b88b702762ac46018ac9201940de2bf87b108ce16c281acf3d0f62018445b8467206715ec2da5031959e3c2a817c8c11fc23884217902f0175335e4688ab3182e335a817c8cb0f623fa44684fe191823f7446488cb0f8e1f6c3e887d91c4a388421788d11a6a10e445c8fe1159e3c2c10988bd205e35a480c8e271ad615fc2f886151566221466bc83519ad406646880611f2222dc5f98beb110a207c5139018a05f38947ee88c9118e2e1c46588c104263e4c45e4f0b9192232c3ed87d10fb222e446888bf13c621947854fe191823f7446488c711961f1c3e88e21085e234421c8e251a6a02ec5b58035116e3f8410988bd0af635ca816c17900ae364a7f0c8b70fb61f443ec88d1117e278c43284d71e17207c5308f911782364c2fc8f0b20312986468850f1a862d745308c9d0ff61dba75bceb71fc222ea815cad911a13f86612881311193e1646484971f093ade75b8fe11fa940a63d1869f1c5d409e72c890917553f8646080ff03863f82812cb5d18821dba811c36715612bbe01f8aeea04332745488b7ea03f373c30f85f1203540761df8c70a0371e743d28ab2a0332d7464e4f0b917e1fac60b8f0b0bee393a80bc8c70f621f1c3e88f3d200e2b947a285b30afe2a4c45b8b6b1c02097c7185015843622f2809ca91185d404637586e51efa231a800cb6b119640047f6500f934a32b4708500d8be22aca615cddb1eda22f48038b57118e16ec1748c2aa017184444650099bd6231a803cdcf16ae401649585baa007376c44850018ad23fa43ce8ab29fff3cf42d94ad189ce2b42730cdd11cc13ff60538e409ff732b47fa4ff993c227f45584ff7986e)))) (q (q (q (ReplayFast.packedGroup 6 0x40d445f86111fa5376646587d911761f5c4648065199231446d2903d88de231c7a6c4631e9934d63fd8d349edf2574638502d8fb222ea7a6c8b7012e25be23884631c2722dc69cc24d1c0136fe57185b8a003321c4848e0c9f9b3e347af4ab7861a0c6c5564cc99ad2232c3ed82390fb21f5c3e887c71fb222ec46481bf00ca07146648435087210bc78588d111960f5c1f087ad156d332666488cb0f5a204c42a4cc99ad23f640448cc905da3f3405d4ab7811202ec5b580c1156e400445e4ab7919202244658ae7013a269461b80ef2022272c5b48fbf1bbe1fd43f98c171c16096412d88b7156e15ac6df8d39124a384a7e6c42f11a2214c7f44cc99ad2232c7ec87c70fa202245f487ad01762dac59e8da51566204c6644d699ad23f344654cc38aaa1d9a7e6c7db0fb2370470a8fcd0afe3b3c45b4a2990ba229473d4ed19da22342512ca2514522f026f2c8cb0f32379270ac7d9117604a46e04d699ad21f644654d0397d202ea6b4cd69117604a46e088ca963b2c7446549e993d22bea6e2c5b90b622d5c5b58dc51179406618e88c899af3e743e38f229ad3022446587ad0fb21f6c6e08fcd0afe22dc6d18fdf16d602ec5f4881310a93e7664f8f9c9dcf1fac7738bb894c3093c4634c9b863a326a69ac8a50edd251e1de8afa99ef22ec7348e670af22b347004fdd892216146904fd594d22f4a785cf0b1bc5408e1b690229d6f22ec1c3817b1b253c2e61288c11e163adc08581091eb6232a75bc8c120723f6475b88b91faa3f747128e2119ee232421788cb128e234469a8a61042622f43e387d111760e547ec8d691c4e2b4c5fa88b7110a2fac2f88cd69ad31f444688061116e135c6b4901894c31f4446888bf10ca278c5308d03178232742fb8c16928f230481c8fd91faa3894710842f1176232c3e88f0b19ee3adc45c8fdd11920e5456b8a1f159a22dc26b89471f2133761b6836716692986468886513c6207c5304947916e135c4688d350dca119c2bd894719ba289434e8b5d204a1dbc53b851905da327445f8c17116e1b94790856b19ba385434e8cc29e1740e475b8f0b12dd2d6e67990269e173c2c46088b9021622ec7ec88cb1ed604ac56888b69e1722e4460810b11763f640948f6b119525be7ea88c7207223047ec8eb71fba38947108cf7085e25bc4688d3511961f1c3e888bb11920e545778acf1fb222e47858213117a35a480c8d6b1c4e17c45ad888519ad25be4608fd91c4a388421788d11a6a22ec7ee88c9072a231c01f82e9017a25bc5778acf119633dc0948ad71c5a0164785817503d63d3250dca1b14be3bfa7bdc42f11a127ee45d8175024638a2695c76b12661db2802d0050b712cc670c8a1d1c353f8645c8491187e38645398f8ea07340e44608fe10212042c7ad88ca943f22ec0308df0a07340e450f8de29f2722e424884d71c31287e3ec88caa07340e46f1503b94162352607cdc7164d40de5c388c89dd3227c3b5503991763f5446382e91d6e22e44608fe10212041c07e810b11961f5c3e887db0f8e232481c88d1085e3ba481b88bf042e303c0df8ad1116e018401a824d207634fc50f87ad1f260eec1db88bd206a15fc6e74a1f806a0ba44108a1f112140de7ea88c111a210bc75b8fe111961f5c46487c70fb622ec1748109021622e481b8b310f5a2b4445b8061006a093469f8f9307760ee41db88bd1a5615fc7008b931a4a396c04889fb15622ab471d8a031372321a7c9c8d107ca2c9c1b2836b13f52cc6174882111222cc445b8035143d34fe45b8d3f117527ee6e38ab116d227ec3758e5c966322e42bd84d7187e195430b50378f8e042c114821b1ed622f42bf87ad1a553ba67ea88c12072234421788c711961f5c46488bb05d22e1c77488bf042e40dc5988f9311792cc67a18b3107760d941f2503791761f5c4648b87075a3e4c81b4ee991823f840858eb7117204244638fd511961f5c46488bb170e30fc81c8ee91f26234421788bd18860eec79c876d0e963dec5608d429ef722f4197832b1ef53ba646388cb0fae232446088bb170e40e4468821b1f2622f281bc8d1117e085c21788bd1886072c1dd8c5d18e227146ef50399faa3adc7f088c711961f5c46487c70fb61f4445d82e911722304084810701fa042c81c90371dd222fc8168e23037e2b4445b8061006a40ec3d68f6f207a22f27b7c8bb037e204c7b7503d9b9e40f45724f6f91763d04464824d006a018445f82e911223dbc3758adf176e39741b28991206a2ac42bf818f04fa33e44698dd901462b3c05f503d959215fc81a503b918e22dc12688bb00c20dac09d8c1f1756396c729829702f224f44694f6f8ed6227c3d68b68943f0f6450f8adf0ecd40b63eb88c90fb622ec46382e91182041c07e810b046a3dac8168ad1116e018401a824d197604ec092817302f62ac47b78cf317553ba640989e29ffb17bc5ac50379faa230475b8fe12072232c81b8e231ffa22ec7a188bf037e042c45c8109118e1f5c4648b870f8e1f4408380fd0af61eb46e788bd03962cc467c81791dd13ff640989e2a06f23047f0810b1d6e22e408488c71faa232c3eb88c911762e1c81890390fb6041c07e8235206e22fc7a1902d1ed6078467c817302f62ac47fe88b8a06f204c4f15039918240e45b288bea073204c4f14ffd9f263ba2721c0351ede) (ReplayFast.packedGroup 6 0x1f646e988c706d60d9408188cb0fb22bb46e988c7116e00d44658c75116e4164464831300ba093462583391c0e27d44e08ab1116e1b84464805d0dca231c1268bb7135e3a84700906792f2380a832c3e307be41948338dbb06e2231c0818da920c63bcc56789290176059c409861d1196204c08182471b822d9481488bf0dca17bc2fb8e65117a305c5c888d09de7232c40981031de615c42c68b2f048e37045b2861b117e17bc45e86e517223ab47324ef3902618526ddd0670af641940818da9102618545678fdf0b6141264098614a0cf419c4654f239f3a2d5c79188bca0cf4194044810307c602ec6d4906702ce0dc4463816b16561b946de8699119241246dd87d915d9412670a8de2a0cf15ec081808901762dac2d84ea3862a2232827c57b1b45419683284631b5215ec2d85065a0ca413c45d8371038604a446588c71d46232403290671c4d413e6d4904f06e2231c46587d91691419683284d30b0a4122832cda9117641941b881c31196231c75188c900ca419c71388131de5419e1ca8b48a0cb118c2bd85b0a0c73f645a45061917232b47fa88c90fca3e1282fc7d90fb6389a82ecb4b07a2215a82dc76719221dac38e8f1ea0b3232c3d68adaa0af327c46886750cda22f45a788be95eb003c4694ae396ae2b8c57a4b1d963a0e447345055917a20a458f50539b3a2a1c75e505196d600cc2d94f8b87263362617cf9d185e39345e08a6d1a853f96268861a9bb322e46a18e54953722ec0308ad2a093204c30a4c278dc2232a594c5c50b7e235281ec05d063a30da641cacd092e406680c8c369eb3204c7e94d1d9f3a1a526e2cddf017d3e5e46384671f2d2dbe4fe8b6e9e1b15cc59c4ab789ae15ec3104ae799ca39227cdcacd0936389a611cf85116d33466698aaf10622f4a61cc2570d36231a4a4c94911a5410608f812d156140e6436888e9faf39547a6cb5f0ed937d60ea8df5117d413e23185750b6133266d285b32066216a4a7c66d0d29269e05180a11bbe269c4a74d6991961f6446587d711921eb46b488bb0386332445e88cb209e3cf44448d1300ca3d347eb9039011241047a285b3167a22dc5b58c3905aa33440628b0512be2692827c8cb0f5a35a445d81c3199222f4465904f1e9a22f404487d70fa21f1c79e88c91b9e15ec2d98611170e22444638c9b0dca30e46b950418afe04d482085b0a09f22ec66488bd1ad2070c4658f4d199222f46b481c31fad332646587d911961eb466488cb209e2a7c45d8d6903861f6c61187d1110a1f5c4648f9b15ce34ec55b4ae7919201946ed8e1f03862b9c0448f0d011226941858319039e37142bf81ec9e1b23240e181c5037e3c344cc82df1c16347412c857b116d3e6e3d6885510b61cac7cd808917d22a647ac4c2391961eb46b488bb0386413c54f88cb0fb6332461183ab0fae1f446898ddb1192387c0328c831a7640f46288da516522acc5648a99152a40d445f8865184e0eec593904913fa07345584c8391961f5c46480651992413c6ed8e1f0fa20eac1d68d69038607140df8a9f0fb62b9c0448f0d190626945b581cf013a16cc82483c901813c364648fcd186e231c61c85b31b4a2acc54a8f0ca08b073c8224c239176308c6b488cb01122a6c6ec504f91961f6446587ad1176413c7f28097116e35a40e184630af616c27bac7c9199a3b227f2c8cb0fb2232c3d68fe51ad222ec0e1904f11961f5c464831d1a76224430885b09fcb232c3d688bb11963f943ed87d7119201947fb8d690386413c69d87c70fa2314481e8da50b622e340f68b29156615ec45f8f75152a22dc5928b6917863e2a7f2d04f1982308a55bc7ad0e5640f46d2903310bd308e46588150f5a1cac42a504f91961f6404488cb1ad222ec0e1904f19062dac6118ae719821eb42d8857f03da18440e78ab71121308e6b488bb038602248278c8316d6232c3d68da11b4a2a1c30888911d7a0c7449b88c89907320c0624a9b902a21545f480c11907029404e89a518b62322827ccc9209e387c6b488bb038602244658c830fae1f443e388c900ca30dc61c87ad0b6636945598a9b152a308c7f28b6898732dac7ef80bb170e0b9c17688c70a9e30e268ec1c31b4237145b582df0175320e6b488bb0386022446587ad0fa21f1c7cd8c8314662acc54c8af2990736845b580bb17d2204c42a4dd983861eb40e281bf0fb620546ec885517d2030405d8b6b1b422a1c75e89370dca2324463806519063df2827c21b1f3a22ec465904f150e1f1c2b48ed0a09f35a44658089209e36845b58fdf0176031445b83db03de3472827c21b1f3a070c3d6904f16d636846d28a870f8e3b42827c0bb17d2204c42a504d95162aca5cccb571731412e12a813f179541265ab9046a07b16e42d98f450afe40f26dccdb9117d40f645b805d2079411e7e58afaa08b02746385043830a22fa820cfdf116d40fe33486949bb320546d28b6b01762fa41ed8854999335a47ec88cb0f5a332269dc06508c634ec81e4cc99992376421a872b111621526ecccc911961f643eb87d10f8e22ec46480651bb2314481e8da50b662acc54c872b10ad37662178dd911a13d363ec88bb0fae23240328f3d0b66314481e4dd991961f6445d87d7119201943e387d119921f6c3958dd91566305c5648b690dca231c6288f4d0b6216cc54c88572062)) (q (ReplayFast.packedGroup 6 0xc545c288c8a29f03fc58b4c8f846243cc647914b117e1a1c11288bca0af08b482b8b08a29b135c01988b6a29743cc1188e6a9ecf2b34032806111723d9c85351498f9a225a4f4cb6f13d141262bd9048a28f020455689c71e1541ae566806520d6386271ece3d118d308e019803f1845451624d8e189847308c46351438a921a528a0c03f017d44fe3ec8892a00323244fb8a0320013a7e2448e9ea15342a4460499f933e266c5b590faa27b22ec3ea8e68a277208430a5139886a301a5f8c8bb09362fc283ac1d3039a41d289bccb903d944d60e18b14a26733e44e58e74a2631ec4463512f9e7a22f2896cd13111d44ae5458cc6a253218c4475127a23622da892c8cb0dca2bb2891cd5b186d268679185b8a20b43cc3458f9d1c3d3b6e2d88edb220935be45f886d1add446e4df8f952236268405d51219a26317288fc1cb18b9447635188b6a11f026c847511b9f2a43ea88cc8c1021642a288bc82f16b1440e87c9102a22b1fb436c8b68a227444404a80811bbe2e9c05e51118176031404e8ba69b7b119c6d14c4b9d9e312a771caad1bbe02a47714cd599aa36f2887c9c71c19256e45e8ddf214a3d7c4ad8c70a21b0b7404a83171e11442e7998f31155d44267e182131ce9320e2488c82a01b10ac8065107984e3612882c96f118d440e46586e11b3944063d58aeca1ff0e4446450fd813e3b8a87dc0c5135a29b279ac0351e6a3e5287cc7db119543de64c8ba89f2b00cc5b585b0946728cc7ca50118dc2404278ccaa31e31366e6cd88b8a1eb076c0e58616a1e7040445c8551021623027e3c4c91f8d3b9e77388ba9ed71f647b54f758fa63dd2807d00f117140d681a88ba9fe33fc446550e5a1ca232a641cc8311713e9e0948fa69e2319d47884ebb9d7622ea85ed0bd11a1435686a88b8a19f433c45c4fc581123f125fecbfd11812e462178b90a07b40f445c4f2188de3c827d4c0891f5136ae01f8daa9fbf118c7ef4fdd9fba22ea78bc6271e2d42062be9080a17f025485f4ff59fea22e2755c57f1d553a9e2bf8ea69d933b244654f5798b63d5c46550f190323772877c3ef082543b667e8cf8a1d720a442f50e9917e085c1f58cf895c72b8c2dc50e78f5a232a76cc7d31db143963708d630fa61f2460b901b1d91438e3eb888ca1c321945e050df85ce3a1442a50dd904e217a86dca6310b53ff67fe88bca17b088c85e4e359c76241471a50d99296234a86bc3f5156142063f0869721012e0e3a38b82a1ab135c869c4931c31434609588b6a19f15242688e18a19b153c3b349d9959e02248534c3d987a276471350cb9172152c70c50c98f6a2152862cb4b2189431e6898890a18b344c44e90c0a18723042aa8b14a183234464f8b209ff73fec45c49ad817626b40625099917a072c84c50bf85be0eb47054b619c962d847264fc5959e021c7e28614a17b0eec5934f6f96960f5442c4e3d9c7a24c46fe496592ca3dba85dc3c31641356e56680651a41287650e8d5a9a2f032c68b50b9826205042dc4a39946628e473450b799a6393285ac8270e322162859cd2112021792771cee3117942c64318aaea15f22dc098805d0072093404b8e009dfb3bf44634f039172152478150ad91961b945764a6d92ba2ab2725ce4b14da3932855c10b01fe042482d50a9838638824f6c9f113da2c9a853c8b90a9e3862852cddf175202f2851c8b9186e319418d8caca1432dac05e509f8fb2232a673c3ad05ae0c3c12c8ce6a13b27044e38c42a13703fc0858e1aa133377c6384f9796d602ea6fdcdfb1f2e425e12f88b6a12b17dc30f50938e2a1c745574f519ea22242610c8b91f1e3082848c58509ae1852847c085155942362a78e2a927300cc49c508b905a217a844c54f0ecd421e2e48189117d42162fb861ca10722f4726892f1c9135968108d65193942063d4881d1c5d41fe45e85ef1c9941f6447888d1eda2074791507b917e17bc5965079862630da83bc815074a223283ac8bd0cd222fa839c6e5119541c637588caa0df22fc836c6690cda22f41dd88d099db0e14676506b899e22e2834c061116d2dbe4bd8b6e9d5b2f6445c8f8f1c31416e70d8b3120b52cbe01a8ddf018d2d0601a8cb098eb023c0634ea3959e36bc26880bb16d616c2779c8d1104e1d444328b7e93eb1f6460b880f1f69418e71490631c4d41961ec83e30206419445b89f51176016c4658ef310263a8c6bc8c75012e07b46fa8b410c4131d640981031af225c602d8ed30c2a2d0661b8b771b5e312e05d8b6b1b453a8e08189f51176419445b88131de6232c1f18da913ae04d409581251da6185430e8da31b4e30b42dc88c710be28ec1b2803515322ac405d8acb16ee2acc3e88ea29ae72d9470f4ef3a0ca22dc4fa88bb1026016c465810307be36a47798e1f1c42070c6b986e5118e312c6bcc3131af23a8a625c6e118961f6c6298de29ae715f457687c71e4635cc2d94ef3a0ca22dc4fa88bb1026232c1e983e307be36a4779822d168225c47648b69119231d437283131dda231a4b8c57d0ad222ec0e281bf045a040c69e8bfb18ee23447378d13064e225c3eb8d69119231ac1898b7712e12d062b487db19d61f6c2be8c771a26100c5a04ef3919615fc08183df1b52091c6e08f9d15da1d9434a506393ee25fc5584dbb8c3a194c73449f5a0ca0f8c1ef8da91196) (ReplayFast.packedGroup 6 0x232419a8337011e22dc56788bf0426072c61f8d4b176638344e38c5c9baf022421b843111a2023c45b8ad91bae22fc0e588b9187e223c5d9912093b322ec46590f9071e0e1c4778ad9117e27640e181290f5a27ec5748ab11d9622f40a6817093b343e456c88bf1196023c45b87ad15d222f410981cb2266064c71289d91512110c82e8952937b267404480950eca2dac05a89bd141a10dc19b8431119623447d486e50dc21eb445d88c7007e3bcc8a390f91513232c4468a8919d5451e5668e0d228e08e47538da29de72b3c70c49bd811226f445c50ff892643fc45d4a0d941a231c37288ca941b1d9404488b91f5222ec059808f116e020404a875f0ec604241538339196a27044e289c311a228341238e1f13b22b342498e0d119243e40c9839115b239ca4dec08f116e0c144de830711923c2c24989d8941b00f40188f9d1f5222ec04788b701122b3c084833906460c7c4e089c51386283445e8213117e38647798acd0926376470388110d4e3772506cf9d11a220a45068b7f1a2a219445f8e39042a405a535ca6b14462aba5efc6e5118d3ece7d98c4c9e130b7418c8f08a0ff223454f8890a2b315ec2669158a2bb03fc5954be99182070c5c74c8fa0460e845e5510d876a44325aacacd09222d5461b4c2b985623025f3c72917cd3cde10d8f369def02ec77b80bca28b451445c50d991923134643829721b1452e8a588b9191e230407f8be899a3086c66888bca22f22f453f9116a03322fc46890e907d62dbc5934bb991722ee475d8acd125a40625f4c3a503d6206c4658be90f5a21525f4c8cb0e561c9446387ad17d236ac05d514b83d6452c8ae872b17d202ec4658725118e1eb46d54a2994521dba8aec3a522b9452e8a583a522bb206c42a87ad1195452e8a590f322ba232464788c1074a07940f483b503d60ecc40d80ff0e4a1c54463907f1f2622dc126872b02122fa401a8bdf1c2602fc566895f1c32416c5df8ac5155a26d45db88caa0ff232445d839111821c94463871501fe43cc5c384d70af61c746a58ab71bb2396c71388bf119605ec11487ad20fe16e4315885a943f2b342488ea59d4a384a67dc21b19f5452e879915d1192323c46083a503d20ed40f5881b2296287c8a088ca943f22ec0e18391143e3da4713514b91961eb442a5141a1e603fc3928f93118e22dc01c824d1c262f7c5668e1909a204245f491410e2a257c82d8bbf21572edc5628a20a2bb206c1d28c8f22ba232c85587ad10a942ae46087ad0e562fa46a98dab0e4a231a664c6e10ecd30763d68ec8a0ff1eb46338952a2bb0e948ae907f191e07941da81eb1036307430784d109ba132c26b88b7199242ac5f487150e4a2efc4638ac51bd6452c6ef88bd179223445ae876b0dc2232a5e4d0ab0e2a2efc4608bc90f5a232a5e4cbc90912123c46586e10ed61d143a08ce50b712f2670d8bc917b23c646af8c5ca15721543d688ca999322dc4608109156a231c79a87b501762fa442a4c1da0fe307486a88b71992206c1d288cb0f5a323c460810914de2ad442a8725118d33261d288cb0f5a206c3708c910ed6215442d8a730e3a2abc51386210ad215f45c4515da2ba41fc64781e903d633248558c1d1c32323c46083a510362b3424d8493117622dc0e18ad321f2101c71181091cc927fe109821713fe22f2537c72b10a93996613876b10aa216c7328f39114a3d82855c8c1229a135c45b810921562b3424d8e0111762b4c4658c2721f20e447ad8c910ed6231c5df825714dd42ae46088cb0dc242aa78cc109215621547a987591e722efc45f8a771afd33263d688caa2bb0e940f5881b11961eb45958854a0ff0e940f5881b20fe232c8798b2b0f5a215283fcc8f074a07ac40d907f11a2232c3d688551a06232c2d88d3d1d91340e87984fd16d6340a83fd0f3118240345ff842b220a232c45e88bf0bde2adc45b90f30f5a21547dd907f17d202ec6f58f95118e1b7c8ae507f90aa216c53188bd117e17bc2a185471a8213c427e872320fe33246a1859b0b2e3c64736515d8ad215f476c8ab31bfe2a9e5538aa51c9d456e4ae8c5c956b0b8c6f54953917a2bec6538b9f0b71452e05f8f5f006a43cc86a88b6954734845518e1c991f0e9440d8c8f10aa1eb44654ee3916e35147004c8f991e22f420083a503ca0ed40f5881b11961cac39287150e3a231c771914b18ce453c63888b91bbe2b145df8f491bf13e2e87981091629259e7cd88c89deb0c244644c8f9196323c46383a510361c9461d4ee397d23b8a7ddc79f1f7526363d6885a991f323c0f5898d0e561cb477a498d874a206c46587ad10a93bd677188ca991f323c46383a5080207940f483b503d60ecc40d8ef510aa1eb44654ef5a1e63bd433486949deb43cc77a86750d293bd68a58cf918ba253445f90f31dea2c5411d88cb18ce1eb434a8b272182216c5b7898d132a189431989670b723d142b985690afa22dc45d8bfb1f163b244b1ca1f1191259e53689c512ce0b4c395914092cf259c6568aad1172258c55b88b7007205c45ee8b0504d6254c55a88d294db27144d88a6c9df3216c31985b8991f0e9440d872521913bd68798ef4a297452c6478ef8a2b317e43104ee3817637ac01f8b6b209e22da4d5c9ab213143f66ef90fd1dc5455e45e8ddf18e145562b98f34a2a700cc05d51518626))) (q (q (ReplayFast.packedGroup 6 0x387c7ce8ce121be1852670c8bb119623442bf857b1a7a22dc66c8c9d00c243e44329035117d31ae6d5810915d222ec7b38c6b159e437c2bf89291c2534767108d1d048d2fa67ce869495d32be42b98dab21bd419637288ca9dc71d8c771906515d13b8e77188c70dca232a771d12102123b8c3b282e3007e2fa445d8af919c222dc56f88ca97d3070c0848be9048e3e7434a4ee38ec610dc21c888d11961ffc5f650659b520dc442a4ce1959e134c6704ff1902e38ba86fcacf0b62437c27d80ba9b3f0dc4574503ba076231c37288caa07740ec17381091b3e3fc483288b709a624a457780bb16d6232c3d685b0a0cb4484409903b1b3e3fc483282e7006a2b7c465506585ce042483288b917e613446f488b69fe3367c81d82e72242204c3b286150afe15ec45b80351fe241944658e190dc22b347714d9fa242204c2188109159e18542b988bb15ee367a7f8cadf119540ee409876311961eb442a5121a242232a4cec6b71565448689087630f5a204c42a4e9da29607b2890d1211d3a267408482e72076232c37286e1118e23247f88ce717fa22fc5d3833106260c445b688b9111e2b644228d13188622f46ab88b7156a093401a8b2e974f3fc445d810922423a7467382e711961bac37088c920762e9c37288c7133a1d9419c8f9916aa32d2597c0c719ee139432986491a092d561738109171e387c20b83e51b5241947c98573116e3ec47ca824d1c06257c0634ce791963fc437088c92076339c45b8b551fe2339c45b903b1aad2d5645d810911720c4c5aa85731a41339e81d88cb1fe2042474e912105ce1bac37088c91d461b9446386db133a1d9455a824d006a339c5da80c715be2cbc4da8da906e222f434a903f0ce222fc8278ffa9d470c141908338a09f22ec34a86730ae634842d8845d18153fc646586e111921b944638e9d133a1d940848b871fe23f7c8274ba790420e94446503b82123a743b2903b1fb238841238f9d0d2940ee4ce810911961b9437088c711921f6445d8b871fbe413a890c75f224240ec64e8ba70ff6232a5d3c75f224240ec5bf8ba7108a225a691c3711a4540ee46888652075455e1c18ab0a07722fc74e91210eca04245b286951c3d44de81b88c6a2433a740848f9d048e3e745d388d11d3a04248909137207620841d28e1f0cda22fc6608c8519f2063c45d8c95119540ee4688f9d1d3a042470f866d117e19d489091370afe2e9c173875f2076455c75190f918b62324188841307e238fc6678d5d10920f944eb89529c7f1fec4654ea39026225a8abc8891142232c3d68cd8a07723447ce8e9d0212387c33688bf0cf219ec89091370afe40ec6428cf9031e22ec4098c95119540ee5d3875f0eca0424448888f109e21143098d691fb216e42d88ccf1c32395450c8a07149240ea89bccb91c3d44867ce88d11d3a042489088bf0cda387a890c1090eca1d8c4ce8e9d11a22e9c89088b71f3a0b9c3af8e1f226e19d43368cb910420e941d68cc1117a22346428863113a35a462e88b922ae39542688bbf0c1e2ad40608ea3118e029c35c8e3ea2af22f46498bb3077e455a890cf9d1c3e44dc33a866d197220841d283ad198222f445f888d190a35a462e9121117230fc5d983bf22ad44de89b8e1ea04322fc8108f7f1f412e9e3b188131eca2152574cbdf11953a763b1843911961eb44098854933b1d8c3b28acf01120254040899d155a2b0c74e8437087210c446588d115d222fc4f188111bb12ba63d68ae9117a084c82e90989d3b020404a899d155a2b0c04488b9011e22dc56787630eca3ea445d8e9d117e38646ec8acd0926232446586e5118e2e9c45e88111bba093c6eb89e31ec622444688d13196a42ea6ebc391062228025d3c765011222e47d48acf1d3a22fc70c808f116e232c36d8a17187e22ec78d8ff10f5a3d1274ec76501122b3c70c8081133a0254556876311963a7445e821321321eb45a583bf10ad3a763b2808911723ea404788b70926232446586db090a285c45d81091fe23a747108bfd174e0c443d688d10eca3ea445d81091fe2023c45b8dd71a26218478589c708c63ffa74ec6950ce633943d68f449fe304245f481c3048e3e7434a4ba7812a02044ce8ba702121bac19c8cb511a22ab44d887651f5222ec04788b703861eb47a285911e7a33643f38c171fe23a7485085b0933b022445c808f116e020404a8acf0eca04244ce89bd13b222f47d488bb1c322b3424988c911960c1437286eb1382231c89082e313860ce24e0c8c90dca1bac46382e3067232d44e088d11c1a43e41c88ad8a24322e445f8213039631746498c3e93b3276418389bd0ec61d940848fa91176232c37286eb0dc2231c46482e307220ce44e1841310420e943d6885493b3232c3b2808911723ea445d89bd01020254567875f02121b9437586e1118e23241718305067232d44e089c311a227646eb8861224227ec87c8d4b1c1927ee468808f116e04244fd90a91e16118c7f949fb91a2223433a88451cad44864308fa91176023c45b87fd0ff6228434a89c7a1523c2c7f88c4e9baf1d7c66587fb111d26f621c8431119626f445e89d991a21d8c3d68ae8937b04243b189bd086e10e421888d10eca02247d488cb0dca231c37088c913b22b3c3af8dd70ff6271c43289e3199e20444138dd8938f022445c8fa91176) (ReplayFast.packedGroup 6 0x2c4c465872b0f5a2baa757d0f91d5e3aea4fdc81716e12c4e58989fb09a6134451a88c9159e22dc07f903c962727ec07f84d309a228d44fd8b1311a22b3c46488b700ba41e461b8aa11fe942de01c8ade962727ec589821b117a085c56784d1146a232426988b700ba41e47ce84d5098e42dc81e89d921e641ec5578b730e2e1db285bc9fb01fe2b3c26a84d1146a232458989fb1196085c45f821b117a17bc7ce8ff520f642dc79e8b60954328d44648319162627ec7ce84d5098e2a8445f88651fa618245e08b2d1f812a8651a88c90632131c26a8b5d13f62c4c10980cf195a2b0c557912910c639144488aa10c122074791908309d613b450d50b7a16e223a7e0cfc11a2d27ee58988c119422c22673c25917752c4e56784d1146a232426988b700ba232c58990790e56204c673831d086a40f44fd90f30fb23c64463824d194a1eb42b9885f1db600d46468b4b0ece380c45f8d4712f23c141c58403215d329656784d3116e339c51a88c9063a131c40988cb09a2017426a8b1320f21cac81e90f31e32231c65289d9086a2f24511837100723a9471188d1137a05745818b1a99cf2b3c2688a351192134c45b805d098e13544658b1320f21cac4098ce70f5a217c446907f1ed21f442798da5206616ca857cc0f19d5339e4658b131026339c3ec888c97932b3c2688a351192134c45b805d11962c4c83c872b102615545e4831d13b227ec3ec86951e32231c65290af0f5a15cc6858c7d1db632343b3846b08ba22fc6a3896f0cd62ca40d2913ca15f22dc02e8acf207242bc01c8ea50afe04ac6558b1b917e32b458d87669e331b943b34bc9959e134451a88c909a622dc02e8555098e13544658b1320f21cac40987ad10be3da64488b6d0ed943b687688be9b671eac3728db2962723042aa8b14a0f3040c83c4c8b90d6322a4fdca35119222ec56784d101fe326a4d7ce050c39339e51a88c91176339c26988b71196017426a84c7159e04ac75288c70dca26bc21789fb11a126be45d81c301fe091a702c5b10b7628ec80d4f0591921354263839116ee13e4782496f872225bc5648eba92df22dc126838b07060e445588b770076419c4b74c8d959e134c45b8a3511920c744638ca5049a134402e8c37020643cc646843509aa131c7028cad15860b3c55789af19c22d7477f886313f613e444b8e4520e2351c2d885bb103a381c1c8879d14721b145594ce191a20fac67049af970626bc3b6876b09f241c42d88da9162545064318890944743cc78250399b3e40e280bc7f70849345668a88c0929f15544a74e39993622ea68ac555180d451e54e8ccc9b732f144604a35946a232a682c8bf1a0a36e2779d14b0c3927764ee8e00941b204c30e4d0583b22ab278fce7312fe3172842c5692109272e4e289cb218131a66ed821718d1334602d8e26a07336a45764cab9cd2190c30e4b779176342c2b987a50f3a3aea85ac6470c39327e5ab85bc946b13445678a35193e040c85a831516ee30dc45d8acd0fba318a85acc9f216a32ac4688217117e1f5c26a84c720723342655c7d71956325c45f4cab993e2d9485a4c9fa16a23046508b089513086c45e8a7315112dce10d88bd155e334c7ea4a35946a2b345b988bb0fba318e63188ba946b1b8485a84d109aa131c5678a3511a2327c6558217043622fc45e85ef1e3e43cc27a84eb18ca34143b78a69155e147c544ca7117f13c7e37084d5098e086c45e90b10ed6324478f8bf8995723042aa8e6aa09b1eb45374aab90420e9430e4a358dc227ea652c2db19492e865768da51eea16ca4e1cd130fae223a5e5c3a106d609541c6813b17953fce21588d096db29c45b64ca584a62eea545ccc715162bb2895d12b19bd2a2e5458ca4a16b1b8426988b709a22b3c85a8ff31386040c18a8b77207a1f5c61b88bb159a315c6628ba1146a161c5558adb209a32aa4e1c9c30dc21cac6614ff38fae378a858c76b192229c455750b59386155458a4e0da0da2ccc45f49c39386230426a84c71c1a10dc21c843111a21f5c4098895216a42c2706c6e109aa131c70687d71bc527ee5ae902f09ea1dba706c42b11a22d74395876e9387230407f8e1e938325d44bb8cf893b30c7464649bd8afe04c430e4ad990262b6259ac8bb02522cd27ffc3bb15f5432639290c89cc732847314c7b8faa31ea4e3c725187542ee2a786949baf1f644475027a04e231a7d0c5871abb205c30a4e3f8afe40d27fdc2990546234a59cc8bb00c22ce2827c57316e13f962f78fe496ab34fc5584b5396a622da679c8c7049a0d946798cdb17560a5c01688d29f331eb44654b2f8e4a215255ac4d10c292b662f9861aa1c322fc33f90e096db29a455750b7917a3e7483e8f61216d359e2b48d66974f22fc2f78d4317812dde081831516ed339e081831316ed38160678e0499c30ee45904c6b9e7a16ca574ce9909513d8643688631ec12d1e3d88573168d40a640e858d2051347646586df20cb1f5c5764c0f981e234284bc6a1212d437e8389088946b348451a8e66a2433aa40c48cf8a077204c81d4ee38b7228ec30f4be99c422fa4123503b919640ec77191210dca1b8446487ad118e0b8c0848dab15c222dc2bd90df0c2940ee771903b22421d7c3b18765021236a45f6843920ca231c1b2836b11961b844648d1d1b5604244658ae918d6)) (q (ReplayFast.packedGroup 6 0x1f64409888c9ccf22ec73389271cd140f61748dea9e2f3c5c40988cb177622ec82a87d9207a3b1a857cda9215d41562c28ad99026185281ec8bb162e022464185851a413c5e46588bb116e3c5c3ec903d1bc53b1e64a88baa07b025c45d8b17175e40f482c88c89e2f230445d8b0919422c5c45b88d12186021c8aa88cb177622ec409861b0c2a1f644e3915f118e3c5c45f8cfd18ba033476388bd15b2189442c885b21261e6444b886916853c5e323889694bb153c24885369bcf379c4634f9f901e3742804cbe70e4a402289fc56d21292eee5898bba9f6b10d46128fb49aab04d46aa4edb85d22a8468b88c6a2bf344c1fe8892932f265c8af4eb595662d4475a4c4b989622da5ddcbbb1db6204c89f8527099622447cf8863162a10e446587ad14b944fe5dd913f1e16344c5dd8f16a27f3b6c89f88bd10522eec33a90551e3a38e289fcbbb227e03fc76d89f510262b3c73083e1119602ec3d6888d1e323fa2730d13f01fe204c5678e610f5a232a89fcedb227e2e9445e4e399026224483f886316a2424c42f513f962e44fc4654a5d95d62bcc52e8a63155d44fe5dd88c110263b6c56787ad161239841f080c1017602740528dab118e204c4de87251192217c4d2889d186e44fc7b388ba97773b6c5dd88cb0f5a10d471c88bd10522bca71ccbbb086e03fc76d8e390a4e135c4bc8fd31f0622dc5f388c7158a2d0271ccbbb01fe27d446587ad086a2b3c6da8e39118e204c4e34e399b563d7c05d82dd1bbd39868648855118e2f9c7304bbb9db62eec71c8ba511792eee2938b149c732c5c71c88cb0f5a0f8476d89f5159e36d405d8b0f16d63fa46d5831b1776335459588c711921b946fd4e399c72149c58a4e39962e3b6c567881311961eb4584885b114e3b2466c88c90fb238e24fac9f5117e3b6c4328db9086a3c5a6dccdb9117d27d645f8edb10ca3c5c4658edb117e36e407f843713ea149c7ad8f05118d27d676d89f5178e22fc6dc84371af52f1e45f8edb10ca3c5c45f8edb0cda23044fa8437178d3c1656784d712f222dc5f38035017535ee4658acf01fe326c46486e10f5a22fc8728ec915da35a469e908514be35ec7828ee9143935ee5678d7b22c6215a5e3c8cb0f5a230407f8acf1f3a19fc45e8e25038a06fc6298bc72246232418e806501de3d6c4638f5f134e3f32891c8cb0f5a03fc76488a710ae34f45f38c2d1b412f1e46587ad159e149c64d88c91d92229c42b8d3d1a0636826bdcb2b1a0635ea8b1c8431a6927d645f8edb13ea3b6c8b184351b71458e46587ad1db6458c45d8acf229e2f1c82c88c92246230457888c71b5637945f380ba9bcb22ec2b98acf1dd625e46f28bb895e322ec2b988cb159e2bc46e990830fd61f545dc5123863a22ec2b98acf0cda2c2485d9123186e40f43ea8acd116e2ee477384cd1bca20945b39092a2c722ec8b188ca93eb232c45d87d91b2e33ac68f89f4a2c7458c3ec8c96a2c710ac460866d161138de66c8f450b6236945528a950b022aca696c8b702762f0c70050afa15e030a78bc813112136ce5998ab107ea33e2668c8bb026a3342502ca051c9139962dc8f450b6615fc45b8b6b00ba384a76dcedb0e4a231c5f38acf11961eb46d5914f01753b6e4688edb159e232c3d6881317da453c2178e6507c22c2457780bb118e05b46e98db31e2d3b1e05d82d105ba341276dcedb1195454e43688909cc336ac05d4d5f89be13345b64d39806a34e2707c9b9138a383a76dcedb1abd299e5768b691b4a16cc54e87d119993b6e39288c70f5a453c5f38acf1b5602ea6afcd5f1cca3b6a55fcccd16d1411682288bc9ccb2b3c1f087ad229e02ec5b58da31b4a1eb44098dab0afa217c46386e517113b6e3d68aea9abf357c87980ff1629357e6af8acf1655357e45f88d1159e357c2178aef085a247446088c70f6234746e986e5119243e43ec87d10f8e42245b488bb00ca3b6c5848ca10cd222f47328a9315662afc84285690bee208452f88850ede299c73088b722a600cc0958c9905aa0b7c1ee8aad18523b1c6968e369cc32b3c2668fdf155e16f45398e60a2c322f47fa8c3712ca269418c830b22bf0b545874e65918e37f45b5846721a23daa76dc7d91176019470a816d1fea30dc4d68edb0189357e3d68aea9453232c01f87ad118e1b94514513d90ca225a661c6e1198525be3938cbe98fb1e6c5b44de78dca379c5498e319c62248c6fe50339b66232a58dca03156126f63eb888c9447232c3d58d1c979332e44684f8591921f947c250af936a409a71bcdc71c6d3c16370902e99ab2bbc46386e507c22cac3d58cd492f3149c5a68f82991b20a45bf4a3d87e228f2784c82710ad269e4cc89a71e113dae4638dfd1ed638c278bc8bb0fae232403287c70fa23adc6e08e150afe04b4820861d15922acc2f888bd194e0ef478b4edb92ba2692652cacf0afe24a45a94f6b9246425c7004f198fae23243ec88bb00ca2c4c5678f190a4e2fd489a8f6a9e3330dc18c830b18ca2a845874d178dca3fd463288c90fae370a7e0cb5d1f81286e0c28ab0a107149c7e94fc191a2327472b8863165b20dc5574fd3899613745b9cb5d1a5541ee46883f72179448e18e912293b332e467e861c95430b5416f8caca0f3454c01982df21f528d68a08aae9a0b22fc1118d0499ab454c66a80ba9627) (ReplayFast.packedGroup 6 0x330c464824d133601746928ea1134a42744e58e0721be38424b8c6210c8639a26e1c8130fb222fc6e1872d12e20b9c16f82e905aa3f1455088c70dca288c78a8c651fea418456688c9184632546908ded018a0c342bf869b155a257c5ee49718aaa0b9c174896f118d41e662b808718ca30dc4df90789b8722fc3ec82e705be0ba45f382d51542370c463500f8fb20ba4463872905ce0b7c16a8aa11b87288c68b86e500fa021c6e1900f1f0a22da71ec57b2275420601a8ade9aeb166c22d85ba9c6338c4463499d933a2aba803c57b08ce2bc2635c7b121f21f5c3e387d11e7a31ac57288c9200e3d145b58ac90afe35d445b8e0104ba2cca6bcc8c70f621b944068d79111a225c511830d06360c745528d1721f623245b590811c7a36945498ab294471b948444c4b98962b3c0448087209222da625c7ad18962f9c5118dab0175288e3d68c4b0e4a231a625d16918960ba46d580ba989745a462588c71446440445d8dc10fae232403288130afe185442f89711af21b9418e876f211222446328d5f223622da511cc4b1176288c4648065215a43e482f8e1519a215fc6de88b6989745a46258be710a61c944638dab0175312e40991691896341430a861b146e415c46382e90f5a36ac05d505790261eac42f87ab20ae1f446da50578dca2e22682d1691a0a415c4634d0585d22ee46a850578f5642b445d88130f56217c8b48c4b20ae1f1c3e88d69161234145a586211bea189457d8dbf02c23b341ed80ba989745a445d8c4b224a231c17487ad1b5602ea892c7ab224a27d43e890ac93eb204c3d5885f0dca15a45c44d058dca15a45c451259446232403288130f56217c82b861d12e244943e88d0492e3204c61b84d70a4e32fc45b82e712e134165a58d790dca0c64185831d11221dbc5b48b891a2622642f885f71642234445e832f1a09312e8b4860f189627d44634e0f98ca446c61b4c4b85d22bbc6f58c4a93eb45a440988bb0f56288c42f88c913ea35a485649f580ca2d2c4098b09162a149c4fa8ff5186e326c45f80c90632224470790c4a2d733f445f5169a2d22b3c4098089010e18542bd88b6a2931b848a48aa5198d45a64099169209a232a8b4c8cb22d2231c40987ad10aa2f9c3d68dab017545a640987b5165d45964469165112d314e409888d112e2cdc46584130f5a314a8b3c7470e862c8411188d0a2cb2cdc2094c97a12621525b3cdab01753b9e01f80baa10717bc30d4bb98f5a36aa6f2c391111d2e665cc8ee095e31ec42d84fcd8b522d824d3d0e311912e460e18b909b6f1eb46db5123a0e239fa514c29d119241c451488ca9353371c77d4ecf8afe04a409a8ecf116d383e7078a6d13522ab27f3c2e91bd52e966d490f9174a0d947f34ba5974a2ac28b1c8cb0fb2374a5d2c38317493ba662988caa1df0e0c8774d7b9a7223224dbc86b112d26c64d889b721812f1e67285b89e0b14ac6904db991961b846b48aec990722ec6418d209bf7319c7e94cd5901e3aea6f3c8c70f36379a7c1cc290ed93f4e6078cea92f343cc2a78edb01753a6e74d84a89dc3406c7704e638426398a7d6cb571f593c666148abd1705267e81d87709a7334e445b4c8f82b62bea4d4c9a901813abe1c88eae985f30bc45f4a33947628ca68bcd17117133de65f88ca94cf299c4654db39b6622fa5d0cba11195399e7338cf693a327446474cd78fa2335a7bacf751195398673088caa0131cac804503da1e640f24f4c9cd13d1445e53c9116a22b1e6c88a500da01a23025f7c57f17dd40a63e890289c6b38d4468495992b2267a64dcc9b117139863d087d315d945866898d8693eb2c248a789f51942458251ac71d146927d63348b089c731c5c38f8aae9f6b1e942c085b09a3b232c3d88d1c94531f5c6ce4e49a202231a6c8c54f16293afe5ae8ebe96bf2d7c5398d911c91365e3958cc2a0c7389c1c69062a203232c37291009a5f1c9c2a58cbe928f22f46538947156132b601d8adea187430c6568435102622ec612888c995b32b440988cb0f5a1cac42a515d8cea1a524d5c7ad189d32b66568089218626ac07f88bb22ba2bbc81988c6a2bb32b4861881301fe45746b4888ca2bb32b486188bb0856232c468915d1a5e365a8aed0c301fe204c4d58cad086e02248ae842b11a228a469090c301fe35a4656515d9026430c45d88bf22ba10bc7da88d0a2bb32b4861881301fe45746b4888c9a5f430c07f8d68a2bb22ec2b98813195a26ac861808922ba10ac46888bf119634bc86180ff195a02244658d691d761e8471c501d814a4072656c81311762eec763499b916e01747524a299656232c5668a29135a428c2948c55197e03bc463899b195938e68618813086a26ac07f8b2b10a934be3cc8d2e9357204c86180ff11762eec76389ab1ad222324d5d0c310262eec45d8ec7086a10ac46888cb0f5a21547f48be71aa53b1e2b986149f6f1c6c7dc499b9332266c0458fb6a187430c7634db591961b943d18aec974b2b6c4644fef9cd2232c45d8d1f0b8e3fba65bc8a30ed53c5e56f88b69d8f3b1c78b881311193c5e78b8cb71d8e022446088bb16122c5458b8ba5194219b445f85731a422b342948c371b6a428c18d89aa996f22ec5dd8cb69e3b23042aa8c069d8f22ec3ec88ca97472e8c4604c7d91961b9463e4f1791a23c5c21388bb1196))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19d43368f411179409681288d09c8317e47204edb8dca232a4bccb9f18692c5e5b584ff017524e640c885ea057118c01d88b6a2a719a434a5149902618828a8c8212296185258cd14b0c3536b6231846f116e231c01d8ae09c1b0ef470651659042452c57c4e63917a398c4a94bc9a29e232a50dd087143538568a788ca9b2f204c5f68a6f1b561cb405d4db98afe15ec69c4c4b99f243b40f0861c9bd30ba46f44b4f9a263ac44484f5d959e02247ae4bbd9a263ac44474bd197a22ef465188be9a2f41b45934e859d0a0b9c5754c7d8fd631f2663c8a9198d45a62f988bca29f453c8b48d17169e22ec6258db90112365c5a788bb1b72345c62591351c2a41dc094881303da223421a8427179239aa6dccb4f1176345c6259135102636e45dd86150afe37048b284351119459668b8b149b73312c5a788bb1a2e365e58a8d970d29312e68b8813162a312c6dc8d69086a22326dccb4f1ad222ec44690771b72232418e839122c936e63d68db89897345c58a881318962eec11c84350c2a36b487c888c98972d3c45d881318962c4c58c861b0c2a22dc8a88a370afe15f402d8087118e34e446487d70dc245245ca8ab29a2f204c68b89c7118e454c2aa87ad17722fb439687611aa21eb45dd861b0c2a28dc8294d17969e22ec2aa854f1a2e22fc8158939116e454c5dd88130af6185458b8129011241dc6e0816d12f124e649c80871db540ae5a788bb1a2e22fc8a98bbb0a9e204c81589a5116e15ec30a8621011233f47ef8e050f8e41fc83b915f22b2065c0f649a5969e22ec68b88bf22a615542a7881300b6021c8ac8c3718ca3b6c4de888d019a032446489a5132e22f463588c7006a42bc5b34d17a2a62eec4098d17137e3b9c45b8c332092022459589b715193b9e68b8555102626fc4e388c7007e454c5dd854f169e22ec02d812b010e45644de8c8b1192384c6198a8d0e5a3b9a8acc40b186d26fe68b91530aaa204c5a788bb137e22dc5dd8c330af6456430a8b170112246c5779028937f345c8a9855507c224e268bd153177615544098d17138e1eb44638bed1b561cb46a880bb010e412445b4d17a2a62eec4098d17116e15ec30a862101123f7c70289b78f8e26da68bc555010e345c05d8b6b006a231c37287b114cd345e2aa8087169e22ec02d91532056153c409872d05d20f3c16f82d5118e1eb468b8c37137e102c6bc911b155a322c3e8856912ca256477051538aaa2d3c62550299916231c372902922a63edc559899d0f3638c27dbc4df1f6d454e8a98c40933b224483f886d1339422e3cc908aa1f717c42b8861e9aa7049409d8ab09b2f328475c4ebf91a217dc2fc8ebe9f4f15a477151518dca428a7f9cb39116d428e3d8846f14cd3f162d78d3d19b1444e5b59112a05732841198b08962f18543108089025237d40f64b4f8ae6453c3ec8b4f10262c5c8158fc5138e231c8518ff322a23e9c6f1889711920c6c186886b1b2e2ee46a985e5159a43ec6324d538b82194c546861d0e5a354a7f9d0a310263f147f98c36a14740ac40987d92176428c5e285e49fe71f6458b902b10263fcc5668d5b1e3a17944648b851dae45943298ef29fe7204c89e8ff31bc540ae8a7902b162e22fc5b288130fb2378c44b8d13168e45845d190a3216639cc0708c52a1472d3c409852b0922185445b90090f5a2baa629c8131a4242cc8768cf90c3a07946294ba3917e430c5dd840b22be102430a80ef0332080c0f64b47969e204c3ec88bf2056225c6898de3162e2d944e388c7168e2e8c61b90a322a20c744648d97177226b25d1c8971a262e8a815c8131f892f1632488969e3b2b340d38d20a2c32c5c45f8b6510261f645668d5b01be42cc46491611ce5457e5dd915f21da188258bcb4f10262c5c4e38f1d118e2ee47e280bb0e5a1eb45754ba3959a34845d180dd033639ca5d1c8971a2630dc0cd81a721da33e48b281e50c392d1e8618bbb0816188461b819b21d92d3e2b98b4f168e10d44098c94969f2d3c45e8b470fb22e8c46884271bc52d3e5a387d9169e2f14217843520552f165a78b47178a2344213881319292d3e5a387d9169e10d46f14b4f917e2d3c5a38bbb1946415486187d91e3a2c5458b854f201e44b40608cf9014a066c8518de2a25b0ff48965055810e22dc0448b47177641527e0cc171f81407680e88bc968f453c4098b471f8a253c2b98dc301762dac6d14b47929e15cc6e188130fb22c4c5a38d150aaa185431088c717d237d47d88f071da630dc7fb888d0a6e30548b284910f5a07b44ed88b71a16049c5768ba519593b4e76988b70f5a313a783c5551e0d253e6e188130fb2253c49c8fc5116e2bbc2c288c71f0a356c7d38c371fee36bc52e4fa7863a32524a7cdc310261f6481c894f0b0a22dc44b8fa7118e42dc8958cc69f4f1f643728c59225744ac5528b429e0f3c1c64a494f9a2a155434a8ca1048e1f6458988130c2a18847d88df5129e3f1461b90771f4e07b24a7c555192a1cac62a4dc39026370c2b982e70e5a253c1748fc5118e401c51187b1116e315c707494f9b862d1c17488c69b87204c6e1894f05ce0ba45f38fc5118e288c2b988c70fb241e445b90291f0a379c75d8c9b1929253e6e188130fb22c4c3978d150aaa253c34a903f11a241b445e8b9112e215fc2c288b70066440446382e1059e) (ReplayFast.packedGroup 6 0x2e66414898c995f1b6c6574f3b9e7640ba7dac4631f6a2e62857c80f0fa2224a8acc8bd039628aa86bc8c907223bb2737c8d11b8e23447378e3b076e435a647c8bd077a323a8adc8c10436388a4b0c96122b5445e88b8f2a9b232d345df4fab94ee424a4e4cbc920b52e5e38a8a34a29f208442f8855104e20a41ed83a3155e22f45628b0e996f29cc53b8b7e98f336bc30a4f8d9172302c70c4c218e2a1c746104ef5959a43fc2498ef51f1930a687f89429f0f3e1c4684fe18e921d747f050ff892243fa4a1cacd0922389a800c8c9140640044a18e09052e0a7c46949b18bf2187a7dcc7211f712f5e12c80911c01327e12c8b358122382a66ecc911bb144d6753861695af21cc5e04c5991523162832c8cb0dc24192720c309082542265e490891171442688488bea2af0e2c8ab4d59997e232a512c8bf144a356472049e9899636bc26e8109205d39066a18e40996b43447cd5045806604ac0b85111959e134488850d18936124c86888ba9acf161430f4d278642349a4aec8c10386388a863c8210802431a881d1031191433637090cc9ff7215442d85030c6616ca788c8c9053a3c424b5cd9d149233aa622cc45117128f651e88be9e2323241888eec988b350c70d4b1b9a7e2c6c6224d7d90a22232542c98116092a8e3d685b0951f2a3c6908e1d15462a146be4ce9966633a2869d0d311713d0604a8dde998322f46ed8ffe9d73232c5e488b90a9e3ae434a4f139e2622fa51cc4390212091a75cceb920ed2cee45d879d20362cec51c85ba9d733ae46898cc09d733ae433688bf0cea22f465c8f41074a1f6445d90f91942208487188c917920eb41d58c5d19f225347068b3302e63c44638815912d63fec052895c9d733ae46b38f4108720e943e38ca1075a234470a88bd077633046898c43208a32d275ccd671e8210e43ec88bb1942042475c4f41874a1f6445d87d10f8e43e46b38ca11042438c4648bc911720eac6608d131e82234421789e90cd2385445f8a9b15ae44d409488b7159a352c66e8b351662136456489ed21622acc0b887ff0ad6010464f49e99ace3d04468842f074a2f246608d130fb222ec87c8ca11042438c46483ad075622f41dd8c43164e27a445f864b187e386c45b8acd1a122dbc5eb8fff1362073c5568c2918f21daa4f4c8bd0c9e072c67c8f4313d236ca7a0c3a51982344c3ec88bb0fa21f1c650882121c623241d58675197219b47a08cb7114622f445f8cf90dca1db4599817b1c1a231c3968ac9229e2bec5598b9f13e62e5c813495d919222e4649895d155a0c144e48cbd1f55359e6b38b14996f32dc6604d679792153c45c4ce999d222ea684c8bb00c2342268bcca11a2d27f64fe89e91561453e55889e715f619d434a50438b92410a7ffcfff117938563d68e150fb222342b985b9101e2d5a70ace15229e359c45c8d911ef6153c8ac88c705d22dac8578e19159e02ec11b8f3f21f21f5c79e88c90b723d147f94f3f9ef6385445c914f1ace2dac2a790bb0cd23cfc8ac88c7215e38644de8b311c3622344478bbd14be29dc8588b110dd2220474984d708e926f6567845b0b3616e42bf8b53119218344de50af9c2a22e48a78f7b0a9e42ec3348f3f22b2231c5b58a15215e284c22d859b0b7215fc743888d111e2ef47488b1114ae293c53b90b11caa1b845678b5311913a464408e911cfa21446644e87916e2b3470a88b9217619a445f90f90fae232473e824d16a612845678e8715ca37e45649035172620844488b4f14ee2c42857cf7b142a38548a78d671e7e45644638b6b215e1f5c79e88c90b723d142bf847516a611dc5678e8b1c7e39f2857cf7b1c2a453c6b388b90a9e42ec3349159111a2ef485788510ed942be447888d142a2dac5388b1111023a4c23a8f45101e2d5a8acc8b90a9e3d6a79fc8bb0fb222343d685730b72203c5ab4d67917242ec33986710a9e3dec235845d1ace1cbc78088d509a238fe8538a0b1bf1359e7bd846f118e118c45b845d08d622e485d8669117e19cc33887ad1ace0d941b58e3f1e7e16e440e8b569e7f22e42a7857f134e3cfc46a88b909a2265c50590a6934f43e43ec87d71176232459980611cb538fe85d8669117e438c4468c95119243e479e88bb00c238fc2dc4d6788c622dc23788c7007622e456f872b2111453e7bd82e7229e359c6d4884f1b5a269a4b1d0f90fb21f5c4b14d679c2a22e48a791430cd222fc7bd82e71ace11bc4638463116e00ec339867122b242bc2dc900b21f21f643eb88bb119241ac6d68b9b049a40c45aac36516a942be79e8b57103a22328acc463116e11742bf8135217222ec8ac8f3d18161b6c5764d6791723dec8a186730ce2152426890cf1caa359c6b88a0b1566353c3f686db16d1453e7bd82e711a2385445c8d91229e2dac7c580bb159e1eb48578d671ae2373c49088b71a0e02445b390710a9e42ec8a98ca1117e2da45fd8efb1c760fdc77b4b679f16234485d903b1cfe2da43eb8bfb11923bec7518ef6a15f0b9c7c58b3d1e7a40ec5764d918a9e2c526b8c57d1ae1453e8a78c6b11a210bc6c84c6b8cea42ea8a7d14f11713dee7708fec973b15245ce915d1ef53b862b4857d1dc141ae03088b70a9241aa4cbc54909a239528acc7d91a41457e336854f0d2926965408a7914fe3b42581c5ef117a086c5814f419942)) (q (ReplayFast.packedGroup 6 0x3d6446883eb119615fc87c87d70f8e1f444648e651f12231c3d88b6914ce24845b588b700c22f5c2b48f2b18ee2b241dc89a71a5a0e8403f8e4115593e263e3857f1f1139963e3857f0dca231c7c4c57b1e5622dc5648bcb134d3d667ac88cb0dca231c2bf857b0ad222dc5e58f8914be2b244d34f89919634f46754f59919634f43d68b68985b1eb47744f5d91961eb47d78cea99972dac0b685b0953f232c3d688d10fce33ac5b48a9f0eb2332a5dec821177935a63d68ee89fbf3f7c2d84f058f5a217a7feca130c4126864d08bc911812a9e45e88bf0bde2a9c7fe5013917a22fc2f78aa720262d0a4e8c1c318353fb637288c696b703f45ad4a33946622fa512c4cb14493f167e288ca98fb31f446550019a2622427cbc4f90e5a2b3c7cb4df7979237dc45c4b1196d611d2642c8bf190a2c42586c8c9116e097c5864b0b919222dc12f8b0a96b702e45ad4a338b1e28ca80fc18f203d27de4fb9000944b294451250a3a146232a770cee11fd933a667488ba9c7b3ae471e5063a0c622ea693cd2711a1345e3368d1697af2f5c45b50ef861243ba4e7c9cf13a1445688a88ca9edf1cb47b74e3f979238fa853cbc9214d400e86b88b6a22f1b8486b4ffd8afa3cac5488ffca0272a548094ae1821236ba772c8c10a9e301a4edc7ad10a934de56688c9053a34dc24889db116e09340938fb3156200d47728ae09ae72d9471149a19792204c5dd80ff1c4226840e188bb10262eec07f8d73117e445c5e48b75112e44f470f886b11a2376c63488bd20062d0c7828620a22f26844098bbb17923f6407f8e209343204c5dd8bc916ea1eb44d0872d01fe445c3e387d11ad22b4439588b71c3e3c8c7ae90510175445e4098bbb134203fc6b988bf0e5a1eb45e488971c3e21944358ddb1f3a234463491170b6230b431049a18f5a204c5dd8bc916ea217c4d090f30a4e35cc45f8e1f1eb2225c432886b19d623445488c691e5618827acc81317762dd488290f31792387c6b988bf0a42149c3e387d11ad23d6457b88891f1126863d6881310aa217c5dd89a11192399446380ff197e35cc45f8da70dca37f454b8d851ad2421452f4da785ce369a4d0c7ad0fae1b8473f4e658f5a204c5dd8e650fb21f1c3e888bb00ca2f2407f8f5d1c3e36e44d04e658f5a204c42a8bbb17922dd407f8f5d05d235cc44b88bf1c3e21ac6ed8dab1cca22f405d8d411e452dd645c80ff1172204c5dd8bc91ae622fc7108e1f1f3a2dd444688971eda21946ed88d1117a31a480a8c650f5a445c3108dcf0b622b3c5898e2f088e2dac45b8d511a0e402c3968c55186d319645c881317762f2470f8b75112e376c45e8d73117e21944688c691eda223471090a91176400c5a186211f623aec5678b1318ca30dc3d38c83224d400e3cc882f19b22a5479b50159172204c5dd8bc91c3e2dd444b8ddb117a35cc45f886511a231a47b68f9d222e2de25bac8b910262eec5e48e1f1f3a35cc45f87d91ad21f5c3e387d1117623248428f59063a22245ba8ed10bde40527accf9d102622447ac900311a231a46874d73979235ca5ddcbbb11723a1c217842b086222344488d1315c621543ff87672112152c7854ae39d0e1cac396842b177622e444687d91176224468987d120fe438c4648907085e3c2c11c823b1ece417c2bf8bf51b461eb46338c2d1b7e373c61a86209b0f072c30d4e878f5a3a1c468888d086a225c66c889915e528de30a8a370c353a1e3d68e871b0e22fc3e887c70fae2d944688ae317323ad4579885518ce15a453186210bfa185442a88c9146a2cbc84988c7158a443484c4ae38f5a3a1c6c388bf11a22eec45c8439086a0f444488d1315c63c2c395854b1ea2217a571c7d911761f5c46487d10f8e43e445c823918d6429c7b3905f117a3a9c5fa8ca315c53a1e6c388bf0fb21f5c46490f911a22eec45c8acf09ae284c45b8a9b0f5a3a1c11a8e931fd202ea743c7d711921f6487c88bb1536018475b89631d0e417c30e8d531592297c51d85b89b0f23444328d87205a225a6c3cbbb117221946c388c913c6225c21a87c70fa2271c5cd8c31118e135c5c34c319d6a15a46184bbb9776365c46890c31f3a08bc1158b65117e219444b8d690f8e1f446e08ed10afe42526cbcbc9085e10ac8268f0b1a262242861d0c317762f243d680ff1b2e0f8421a8e251912070c7ab88c917021cac7598f2b0c2a34ec6d04b819eba3fa405d4d978f5a271c4638f5d1b2d2e6e8428eb49a0f341c3d68b9b1e7a204c42a8b8105d244044634b818f5a2e6c4098d0710be20a4468862b1e7a43cc05d84f7170239fc8798b171a0e2154217906b042e22fc3728adf0dc2231c69188c9112e2ddc71b8b869a0f43cc396850101752e6e87987ad10262e6c27f85b30b7a070c2b988ba97371eb405d872d10aa217c6f4882f118e1b946e98db115c941ae8798e1f1792301445c4b2d9b32104a6f2cde51191394645e8f9d20fa085c7b08e51165a2342805cacd00b6318a6f2c8bb00c23adc6a98e2720be3792745c5731b9d407e5998193203d284e2688a129bf3018487188c89d230d941b58b329d0f43e43eb8b3911912ad655a861514272c4c45c4a5f8f8e297a749c3e10e5a215252fc7d115653fce7f98766977b452c30c49bd968222f27f9c71f205d3cfe3928cf696b7231c08380b716b5) (ReplayFast.packedGroup 6 0xb8c81d90a1017639fc56790f91e7a352c45e8f7d060a444a525cf7b1176070c4658e650b62119c4638c4f08c216e45038a451b6e2f2445c8239046e3f7c5fd893b159e153c85d90651c7e37dc4648a2d11aa1b6c73f8b690fa23cf454a87f3149622f455988d10ed63b8c5148ea32225448e891829d1f9d36de7bd88bb0386232c73287ad0b7236dc45b8bc911723dec45d81c3119606fc0e28e65046e16c45228c4f140e119c23088c719963cd44ab872d05c6276c84488110a9e1b6c7a9910b187d255e5e488b915a2119c4638461140e428405d8957159e3bd279ace651ef622ec0e18237119636dc45b8c4f199616c423388c708c2281c5228bc9117206fc0e28fdf17f62b3c850895715a23bd604a8d7d179222e4465868b1caa38645168a0b11aa25ac79e88bd1dea42926dbcf7b1176070c7328237119636dc79a87ad10263f0c3968fbb15d53f0e05d808f15b936de3d68da30a0613ec6db88131f12314404781ed22d618826dbc8211b6e3e22649c5911ee945ae2fd916a99f322fc45e81cb195328f47314f7b9ef6232a83bc2d507720f9285fc259062e42fa547c5b1151e16ea4bcc97911792aa6525876a95bb3e2430a8acf199602ea7bdc7d91ef61eb481d8e7ea00b40142dc88c71b5200ec56e4f7b90263dea507ca2d11a93c065e488b90a9e1f64844876d1e021ba45188c0b11aa17945078e1a9ef72f2445c854f1ef6399411b8aa90f5a368c42a8a6f0e5a3e5c30a8fa9199602ea554cbc911722aa445b849109ae429a554cc950fb2225c59b8bc9117242ec2a78e65047208b411b8aa91cd217940ca81a31ba6126c46388c9227641dc63c8413132e0c5c32588bf1ce632a467c8c931f8632e4670871f1f06234289dc615156a2b3c6f44aa98fb2225c5e488b91ef6399411b8aa9227626bc30a8ab51f2e2b3c5118de9118d44ee7bd8e65046e44ea578cf2115e144ee3ec8bc9117242ec2a78dd3118e31e489d896b1482284c71f4a4195522f2445c90bb14821f6450990cb0baa353c59d85b0a27722e451684d11ca931e65fd8dea9ef7399411b81c311962f247ec88b91a4239a47d88c090922232445b8813112e3dec63c813122762f2445c854f1b5e18846fa8fa903d931e66d786149ef72aa45e488b9138e231c7bd8c790c3a1cb451f8a8c9ef72f2445c854f116e04c47d48ea4a2773ae46d7913a9f13284c30a506f92c22ab277dc6e5118d3fb61748fec9c77234471d8efb07d641ba732ce650ae622ea5fdc72d1f7536be5e488b91b5e1cb47dd4e65847208b411b81c3119639945fd87ad1f1236942d9857d15e63dec54c8a5e9f1308dc1168239038639945fd88cb0f5a22fc5758b7517923e5c6be868b1e7239525fdc8bf17f63e2468ec8cb118e34744648eb50afe428c5768b6914ce1f1c4908b6b08be11b445b80611e5644545498acf1f2e3daa88ac8cb179222e479591150fde30446fb50a38dca232a7c4ceb505d23e245678a131b5602ea7c4cbc91afa1a2c72a88130c9622425fdc8cb17f61cb47dd4bfb917e3ad44658bfb118e1b947c490a316d2299c3e8888b12423c847418b6b116e421430d9083017634f42fd88bd00fe02444688a2b07760fa463b4bfb917e2f2445c88cb0afe2fec49088b7007626f43eb888b11922d4c56790bb1bee1914047861a937b3ad44658cd91afa204c44b886b166e345c3f88f2a9afb2f2485d88b897f73ad45338da50b6641c4465857b0afa22dc7bd90f90fae222c52f8f3d11923bb454c88bd06122d04395885e9ef722fc66c8a95156621ac40988969d6b1eb44654e658386232c1168e651d6a414c2b48f7b17f635f44de901a9afb24ec7958ac91afa231c2bf857b116e232c3eb89a7172623248188061218d2fee7bd81c31d6a08dc11c8e6520a6232c3d8872d0af622dc2b4857d117a24cc8518b6914ce428469e8bfb16d6029483d8c609ef73ad47328f7b137a24ea7bdc1c30afe3ad411b8e6520a622f42bd88b70ad2232c0df81c5045a406c7958f7b1966231c7ac88211bf2431e41090e31192231c2bd88b7179222e46dc8acf0122431c448861b19fa195c80e8f131bed32ce45e8bc91172232c68e8a231192018465986e514cd32ce4648ac911962dac2378cb31d0a266418290a10dca34c45ca90f9134e2f0c6434f598afe3ad47328f2b159215ec45b8b93102622325c9c8cb21f2269c5e18b929ef715fc2bd88b71d72023c5c650539196414c2d68f7b137b213c83f5053979222e4465893b1c2a19d485d493b91961f1c66c8aa5111d3eee5e488b905d20b9c51188c69d6b08dc1168239038607140df8e651d6a204c7dd907f1e553ad646587ad1d6a2d2c5794eb5917a232c3d6857f0af615f42b4857310262bcc57588b71bf22234800907f21f2297c75a8e5b15922a645908b2702f2269c2d9899517863e5c49d8c7112a2361a732c8cb047208b411b8e650f5a15ec2be856910262bac45b905318ce1cb483886e5118e366463b8ec919d6232486b8a5f0e560c247de89bc9ccb08e40e188cb045a39947c488c70af622dc7ac84110f5a2bb483891169eb308dc11c81c3119608b47328f89118e3d643d6857b116e15a42be88d107d6232c66c8bfb18ee38ec1dc83b7203e15ec45b8bc905d236ac4dc90cf1dd23aaa4dccc6113723ba42094f8991961ec43728aec9ccb))) (q (q (ReplayFast.packedGroup 6 0x2b647878137026a2ccc6ca88b69e1f264c5668f9b036623247878b3297df10d46db8a4b17dd3de621a8db7149635a47bc8bef87ca2fbc8b28e3d1c4e2f6c45b4f799342264c86790bb0cea22f46b4915f117e3e7485e8a4b077e3cfc70c8e55118e3a9c7bc8d6b197239d47069031026e259a6b5c9a1132638645668e551ad61854513885110323bfa867c109086e42f434a8f9d1cc92d3e0848e649b6f36dc465872d0f5a2baa6dbc72d217a232c34a8f9d1b6d42f62a7899293d71eb446550e7a1ce216a6a2c54f1325277675c81ec97ab264c52a8a5717a927464e888c095eb3ae41f24993934222e249ec93d13262bd25b7cb6f1b25355647d81ef0a0a35540f64a3b8ad228ea4efc9df13b9422601a80be9d9f200446551038722440a6aec57d1ab92a361098e64947728ec2dc4a7b94fa29ec40b8a8c9a3f22ec2b68d1e9f5f2d743528fae9dab2b3c50980c09603085c1f58c5e946f1f246e74f1191920e4478849839a260fac4474fc19f82234276ecedd11952ad623185b09473209c6674b9d96960eec42b4fd78eda2d8c7eb51439182085c2158e22976310dc5c74bc99792153c45c5091a12222da60ccc191762292c8a18ca10a922f245dd8b9d117e284c70c8acd14722ad44c18a370afe3a9c2ec916b20be38a4446838d080633ac5808d71182d28e62a48bc9183222f48a18bb114722e7445f8a131c322b3472a8ed5118e292c65081cb1d9e276c82f87230e3222347a38d9918b92e762a491431762292c5098bc91c323954566864b0c8a225c30d8ecf20bd28e65d88a4b228615245e48a131c3239545668a39117e192c32288970c362e7482f4a39942628e42bf8ecf0c2928e68a1854917922ec460c88bd142628e46978e19159a292c650905f111a225c21a8c291cca22dc8448d69036542264638bcb1a2610d42a48e9116661cac844876d016e228c6a289eb217928e65d88a4b2286328451c4c199762292c5e48c19156a15fc5a7905f219e22346168ea6969f2f2456690ce983315245e48c19159a284c70c4c199832450c5a787ad1ff52d3e5d891430cd232845a78f43173a3dec8ae4b9d8f5a31428aecd2f118e15245e48bb12286284c70c915d14962e745a78ca120be223461488b717961cac3d68fd31696217a60ccbb1228619a445f854922ba23445258ca117922fd460c8d2f118e2d3c7a1904b20be22342158dfb1e0627341db8fd2a0972b3450990a698332ec48a18669117e15248ae88d1149610c47c58c189bf73b544638a4b1792417c78189cd1bf53c0e6768e2703663c0c0bd8b33116e3b2c1d9904aa24739945dd88ca9d33319c84c4b0191a222f40ba8b3313fa0f045934f4b9e9622e279dc8b709261b8479d4dcb9b9617bc5804b0d8bf2186a6a2c8c720e234646a28bac9f5f208c6ee4fdb9fb622f24c1ca130c35275e3958cc89c0b070410f8e22a00b1b844f48e1893432684465496d92da39925bacb7509ba135c2658bbb14262b3c6d4888d112e344c802885521b6216c702872d177e3d84436886310d229dc4eb89af1ccb399412349d791a227845a5872d09ae22dc56788bb1ce2041c392909b19c645544638acd09362a441ce88c91686093469c8e691c06275c4c15005912e2dd426b88b709ba132c5098da907c63a3445d8e7121e604247ad90b10dd21b846cf9071119215cc6718d0b200a3ebc5038ff116232c445868e9908f539c626b88b714262b3c8aa80ba9d1b225c4468b7509ae22dc26e84cb14262b3c4d78de9118e1b946c249af916e43cc0848f5b21621b8446390711192435c01a824d06120c5c03080bf1a932edc70189b51a91381668990db10b62efc5a58f6110c62c9a666cda91196338c66688b71776225c552888d16ea268457680611a3638145678a1309ba44044638dab1a722e1c6528bf5135e18742dc8a1914762a545038ab316223fc423b86c71d1a2c32702c3911c323a9c310861522a245ac09a808f03d933365dd8897154a22345ba89a109ae3f741c88d1b1c32250c7538bf50c4233342228e04999b15ec7f886210b7228ec666496d9bb6225a4c1c8d1117e085c50d8c0f164e2c84006801113060e6c4b68e709c7f23040e18e22a1b7436c42a4b1990422c626dbcf7b1fda1d9a7bdc43914720424732ca4b1c3d3eee5678a13199602ea525c8cb0f5a232c525872d1f762baa525ca4b116e08dc7328f7b1176070c6db8e3f2246231c56e8deb026a232c2d8803b1afa1a2c5e488b9127616e4522822d09a2265c70c8a2d14162b346a7896b21f21f4479e8c5b1dda36fc464824d16a62ed472e89bb211e26d44d98be495bb08dc732881315b9448e2dc88cb0b62448c49d8af11d061b946b88ee3157d448e3968fbb15d538fe7bd88bb038639942dc88cb0b62281c522823720e239fc5b487c70fa22a545598a3b1c7e448c4638e8515e23a0c30f4e3f979222e4844854f21763e5c72a8aa9214e38fc5168a1511a9292e7bd88bb038639942dc85b1140e29145e488b9046e119c23088c7149641c451490891f2e153c85d8e3f1bee2aa45074a4b94963dec45d81c31cca16c423085b9140e29145e488b90a9e42ec61f8a2d189e3d4c5548f3311aa3e3c71f4aa991961b6c5548b68989f3dec45d82370386232c73285b120ca23245e488b90a9e2b446278ccb08ce231c2dc81bf038a) (ReplayFast.packedGroup 6 0xe448674b1f91920e947a984351c7e084c0e1812b2286234441089d121e6433c41088cb21f23d4c21a8e3f1f3a0d9c0e183db006605c458f87ad1f8a27cc42f87251756336c61c90711fe23b72714c993159a126c7144e2d932606cc716806121212cde59b8f53086a2d9471f4b3793423d4c4e890f3038622fc70c8e550caa2cdc85e8887226942f64d08f5313a243cc45f90bd1bb229541c888c91ea62744879843503862e3c61390b0966f26844c988bf1ea627448798e550caa42f46ec8e19086a38fc7ce81c3025230a445b8b37119232d424d838d070a408c04781eca04704a4714897f2046423c45e8ca7006605c2847c97f204607c4725859f20892cde4c989a11c3204a461488b71bb22b0c59b83911c82104c84783111d4a337476d88c695a7268470c50bd9342264c59b8f5313a243cc38e90bd1112221c70c8ddd17ea2b4c4c981c3185222dc5668f5313a243cc21a849b11920e4412f81b30826273c18887671ab240e483888c71cba00e4501897d02e12b4e4c981c3185222dc8798a9b1192232c0848cc8a17b208485e8ad321fe22da569d0bd15a617648a84ad3a17a2b342078ad2a17b26847a989d121e6386254dc391153543fe4c990ff1287264c0e18bf512853c067a98e229dfb264c45d87dd09363482704d0711c11362e4d08d8b132535ee4c98acd093635ea5e8c8c1171e29be5dd88ca97e32e1c45d499f933e1db260cc813183222ec5f88c95119530664c98c1911952fc64658bf10f5a204c5375121a24222fa5f8c9931196152458a8f530d2a22ec7ce857317e21eb44648bd108ba11bc231850316d6231c45b82e91dfa16e45218f7b1e013bf6463824d06e23bf460f90710ecd2f464c98a131ea622ec2b98f9d0a92342c2de8bd10e5614125e8ca1311f618c445e814f17a132d665a8992995326846544ae193260b9c57050cf9342386475386149ea7264c7a9854f0d29275621b81091cc93d4e4098f5308562344336823b13aa232c86788c9217a1a2c7ce915f220636a4525885518ce271c4ec88c706de16c47cb89e69ea7264c8af90bd219e232446589d51f3a3994084868b220636a47a98f5b118e37bc56784d7177e22dc5c38ac501fa041c6d58061049a384c70181690b72204c633861d1df230d463788bd127e055c7cdcddf062e43626f7c9d51196457c85e90cf11923e7473281090d163d6c46391031496204c4f3c9931342352c72a8da910b6215463386150c423ce45c38625186a22fc7c989e71bdd27567ce8f7b1326457c4ea88bf1f3622f446590bd0d163e748818da914960f4c7ad88c706d63a4467c8cf111a235ac4ec84cb09ba214477f4cf1917e0fac6788a0c93ab1a2c4658f9b117a10d47ce8e65219e232485e915f220636a4525906d0cda275475489e11ef63d6c463836b12a62ac48b5897693c310d43458f9d13c20d9471d88c706663d6a4bbc993039a25dc4bf8beb20d206ca4eac66d11a2275434588cb1f3641b421a90cf1192457c8818a4b0826390468b8813199a0c4418b87d91eb6231c7b38fdb06d62dba4eac3d922053e6e21a90bd1f3a440c75886690cea23447cd89d5078e2aac593916b15fe27846d94f9b8cd222fc7588435219e232485e868b1f3a457c8818a4b08260c447b38f9b118e3a440d9881318953e6e7ad88caa19f440c6d49064935326844d450bd93421a2c7ce915f220636a4525857f0af615cc2b4857d1d4e22dc71380611192232c7648c1711a210ac5a789a98dc2363a8afd1031b523ba2881d103119626844c9915f135242f486787ad1f3623246db8a4b20b622dc4a184d71c31416e4d08f5b118e1eb454d90b720b6176c767515f932626a485e90cf22be1eb47cd88c9217636dc5258f79116e01847138f0d1a1616e45038a43132626845258f9b119222dc0308e2721763d6c6b088c7006a2d4c5678aa91f193de62bd8993219e42ec7bc87ad1e8a290c52589a9128642f46d1846108b626844c98f53187e386482d8f8f0db63cca4d4c9a11326433c85d8f9d1ef21eb48af90bd1ea626a40948bf50256057c45b8819187e2fac7a38c351d62317a4d4c993134242f46db90cf1ef2457c85d87ad1f3623246b08f530afe292c6d185b91486281c4d48b3120b6386c36d86e91e66424c5e7885493531eb450a89a89ac326847ad88c70cf635845188a2d11a21dac3b68c3f0856366c38e88b7062e43024d4c9a113262aa45668f5b118e235460584851416364c45b8e5512ea00d409d8adf0ed61d9c5b4871d1152132c4688b83085626a27cdc9a1132642ec52586e120b61dac7538f9b146243446d185b91486281c5548e9ea2bf3de4465881318cd3de64658993219e36dc85e8f791e7e231c8af88d10996137426b8bb91e2e40ba8afc993217636dc21a915f07ca41b445f8f7914263e747328a4b076e264c56788130996137426b8e8d135e22dc3eb87d91bc9457e4c987ad1ad23de45098acf219e42ec21a8db7217a208475c83a107460f2c5f988b709ba457c46890c107ce0fa47588fdb117a2e7c6ef9051017d430646890c11e7e3c644638b39a1021daa8afc99313421eb486790bb1f3a42f4525915f13b215cc7538b39119232a6370905a93b322fc33a89d919513de66b489a113263de446890cf217642f45258bef20da0edc1e588bf1e7e38644638acd1d4e)) (q (ReplayFast.packedGroup 6 0x268470c4ad195a2264a86ac9a121a93ab64d08eac9a37346c4c94fcd934237625dec9a11c312ade55b89929f8f3f1c4c94fbf9f7e264a7d2c9a11f492cc64d08b309fbb3f744c94a339466264a74ac9a11d293e4e4d08f929e673ccc4c94f499e92264a7c0c9a11f013dfe7bf89929f1f3e3c4c94f1b9e36264a798cf3113253ce679c89929e9f26847a74eef93423bba6e6cdcd13252fd65fa89929aaf355c4c94d8f9342363a5f9cbf31325350e6a189929a97352c4c94ded9a36264a61fc9a1187d385e5f98992980b30144c94c0d93423032608cc111325302e6058992981330244c94bd993422f625e6cbcd132540165d7899297672ecc4c94bbf977e264a716c485132527a62468992966f122c4c94d29891e264a6c9c48913253ade4d08e549c8f26847234fc18936264a87dc49313252f562488992928f13744c94e4d8a8a264a728c54b132541f62a7899298d714944c94de38996264a669c4d71325250e4d080d8a1a3146c4c9505f8a26264a6a2c5091325270e2918992935314744c9514d8a2e264a570c5191325386e4d08e1a9e7f268470c4c6998d23cfc4c9812b09ae22da79fc99318d23cfc50984d7116e2b848a68acd00c2232446589a913863514785514d932631a45098ae109ae22dc8a684dd09963cfc0e188cb1326417c4478d131e16153c5fd90b11b3e2b7a634cf3f0386232c63488bf21a2250c66988bd042638948538acd20be378a669c99321a2070c6698e251cca10bc63588d099a7250c4658f3f0386334c8538acd20be204c4464cd39342264c63488bf042e23444a188cb1e7e070c714854b21963954566905f111a223c894881f19a6084c7ce907d1ca2289c7264e299e16204c8004943a1a231a445f88cb038615fc0958129116e250c40f881d1c52251c7ce821717aa43ec7e049479c4a39942178bd521f6234433a8fc09c53264c08f812d0afe434463488bf038622f41098e250a9e429c6518e29128d250e094857f0c2943464d08f3f21e63864868812b116e204c44690f9128543464d08f3f21e6070c70c8acd1196417c409888c9c53264c566817b1c5204ac86888b71192273475b4e29959a06cc7148d9298d3204c4c988cb1e7e070c44690e313c62324468842f18d2346c6944c6983863cfc44889e311a210bc30d89a118d219548468e549b270e1c46449d38c361954448508d932643cc8464f3f9326268479f83a5074220847a9843503862e3c4e889d321e6364c0958b3722862ccc46889f10ece1cb44f481b31c5a2b344649005119527a64d089931ea6274487981c3166e450c4688435171e364c4f887670e5a274c79f83a1166604ac87c8391119227a47148e171bda29648178a271f8a2ef259bcd930066232c59b8e059b3e2c7a59bc9931e7e0e9445f8d93025620847a9843503862e3c71f8f9d13a243cc59b84cb09ba40bc468821b117a17bc7028391153638b42e48e4f1cda29dc7e64e059326268445f8f3f166e0e8c26e8f53086a38fc4e890f303862e3c265902f11a238145678d93025635b4019810713a625a44648ced196a363a7e6c99309ba3f345554ced9342264c46490f9081a0ffc6768a851c3631146628ded0a362b0c61c8bdd1c022504009800d155a234c13f8e76966f268479f83a51b2604ac6b6803310423d4c0e189d313a243cc70c8acd166e232465a91451c5233b48318c3d1302186c8228b050bde0f1c0558c12966f26847a989d121e63cfc1d28e191b26208421a81c31c7e0e4454d8ea70bb6185c2fb85ef117a086c6b188d09b27264c79f88b709ae35b42bf91509adb264c4d08f5313a243cc26b81c31852386279fc9a113263cfc1c884351ea6070c4e98e3f1f3a27448798d6d116e135c4e68e191a9630a46c98b37025a41045998acb02fe22fc4658e4f0bee17bc45e821b134a2acc52f881d112d35b64c98f3f072210d47a981c3171e38fc7ce89d121e604ac0308a9b13e206cc6b688d12286086c45f88bd0b9217bc6b78e4f166e32445df4d6d9342264c7a989d121e635b46488d8f177e176c59b8813112d27c60198d9f163e232a79fc9a1086a3d4c0e18b8f13a243cc4648c2721aa363c4d088b7006604ac7a9843503862e3c61389d313a243cc5668cb51c5233b4465817512f6260445f9045160a33246488371159e231c38d8dd8950b2b345428e2893a7264c7a9843503862e3c4e9836713a243cc79f89f113de411426b88b69e7f0f9479f8fe293df3d4c21a81c3171e0d9c71f8f9d13a243cc5a583b7077a27c44f788d111962dfc4f98cf70e3a409c5354cf78ece33dc8388fed1cb2231a813c9a1132641143968725118e00fc0b890270afe23242d58f3a93e71db4695876b0e5a231c8388e59807e39625bfc9a1076e23447a984351696274c71f8f9d13a243cc3a18cb716fe385c5668b3693a7264c7a981c313a243cc41089d3116e135c4d089931c322fd461449cd93423e4a4e9c36713a627340e189f3117e33bc58c88bd194e411258cc5ef163133be4c989f3117e04ac1b389d3139a2b247a984351c7e3e740e184dd229a05c46778ca7117a17bc5b08aab185e21dc79549f393260d9c7a989d121e610d40e1914311a227cc26e84cb229a2e3c465902f163f3fb456f49f39ea610d471f8213117a070c8a188d1074a20844e890f313e620a458f49f38386) (ReplayFast.packedGroup 6 0x368c83f90011122223470b861b15ee45ac7858c5b1ca21c5c38f8eb71f9a3d1c62e4c5b9e16429c7288eb70ece316c53b86551416285c6428e9b1cf945066d1888d20fe400444891411e16429c7288eb7141638bc7c48e170c3635c47958c5b144e232c63e8ff31c723bfc3748ddd1cfa2ba45854e2fa14e394475b8a0b0e562b347288865117e22ec63490f90ece1db4364874f113e228c3a688c9119634bc3ff88c718a240c472d903502fa2b2452f8da51a9e2aee5228aba93432eec46550a7a14e26847854da3911a1f644654a7b9e72308484d9009116d3cbe7978eb69b3b251c6f18b8321261db2530d0011e15425e84b8a6098771eb4465511d8eda1d246c886150c3e3adc40c8a271dfd30e661c911c9e8302ec7a080bca23f193488f50218f5a232a6bfcf9d1afe4082731c7ad11953d76460907d162944868798a8c9ffb17bc4098ffc995722dc04882591c05432683e8f5316293fe62188e6497932f2434a497f92fe3fe286ad0d5119136ee45d8dbb0fb2232a4f4c9cd116d36ee4098dbaa0731b94463803520722c7a680cfdd116e22ec8808a8b15da3f046d488c9118e093401a829d05c6307a6ddcdbb1a0227a445d8af918d6432434a8ca1111a15cc6558e690c3a45ac45f912111963d7463387ad158e3be47314dbba19236ec4658725187536ee6dd90c997f622326ddc8bb13d236ec5678ec69b77231c6dd8ca1111a3f7445b803913d2232c864857f024239a4655861d22d644847658d9d0f5a2b7c3968854a19322ec7ee8d7b1a0127a66638813117634047e088c913d22ca486488c693d322ec7ee8d011f8227a42b98cc71026232c7ae8d9d0f5a29ec6d18e2f0b72306435d8a0714b22c42614ce21185243cc79f4dbba0fa1a5289cc8310e2a215a604c7ad119527760b18dbe99cf02946ef8c7f05be0c5c673508985d2422265cccd3116d2fee83e8bfb1ea62c525fdcbfb102632e25fdc573117532e666388bb1972232c60c8bfb0fb222dc4ee861d181218546c08d211cd22324567894718d6225c89c8b150d2a344c6dd8ca1117e39944ea8d8321da041c8588183030e1b944638cf321020dac50d4cb99176334c7ee8585111618524eed07d13b925a64368890998f41f466388bb12d23d4c58a4969998e22ec4b4907d162a31a44ee869511961eb465c8aed14ce258c45b8c3f12422c8c4e44cb992d2331c45d907d162a31a446587ad20ca232455489dd0d2a1b9437488c7170e40c461f8f45148a32e44688a2d146622fc0e588bd1c2a3cf44478aa519b128ce326864b1822223c51985a114bd28b65168ca119d219a460885a31ffd33a645f8ce919ca3cf48a6898318b933a645f88bb191e3ffc67489731b6532e65168ca1117619b433a8cb9117e323c6748b330afe39d42d8914d1e4d331e4658cc7219641f489c4cc7998e25a475c8b4911a2232c83e8c951b52433437288c706d60d9456d88c9221a316434a8675117a30647d490751b562ac405f90ef1bbd433683e90cd0d29331e62c896920fa232c34a8b4911a2331c4298725118e3f84866cb6911521daa7f0d081139a22da663c8d1119641f466386e5118e420445b8fe10ed9331e83e88cb0d2a1da43ec8cc698b325a4465907d1692234434a872d05d23fb446387690fb231625a4cb49219a232464a896920fa232c34a8eb91f5241dc75883e51eb63f8a758d07d1d720edc1dd88bd1d6241d48ab8412a0ef2d2486688c91d7241dc64a907d11961a546508c1906120c5c5568bfb080a2bd4819906d118e25845dc80bea19b25a446590cd10a62b6a5a4c8cb1b522b6c4648c9520fa1a546508c190fb22fec5a48fa919c6231c455910d06ca0dac6038f531aae41d42b988b71b8e2ac47348f951c763aa484380bf14da345c7394c959196204c64a496992d222ec4c982e711962d0c60c8f8b116e31e446387b11d1525a64b490f302122c524b4c96905ce306405d89931a3a22fc4b482e7167e232c60c80bb16d6264c75c8aa30afe414c5c688bc9a3b2dac46587ad154636ac68e4b4391761f646ab496992d2232c4098b3f13261eb42dc8b43111a41fc7bd87d11e4525a6047857b116d2cfe59f8ca113aa25a458a4b3f967e22ec7a98e78967f2cfc3ec88ca967f2cfc6ab903d116d2cfe7a98b08a07b232c6ce86e50d2a306481e88c69327232c1738c19132622ec7c58b3f116e1f647ee499398d22d0e83e8b1493bb292c58a5075939a22dc093907513b93a2e6858f8b1e412a7e54f8e8a96532f5445b808f0262287a56bc8bf15c22b5a521c8bf0b6216e45038a431652393a591ca0b155216c42dc8a15140e290e5168a4311a9404e7a38e7492db204c7b6c7d91776399444b8f611eda25b48094f0597aa22da809c7d9117a2d9445f85ef202618847388bbf0e5a20c478250139f3a404c5918b4292db204c3ec8bbb12d9432e3ec8813111926864d090ca9ce339c44c94fd793423f5a7a5c9a11e9530a661489929a6f34dc4c94c019802264a772cee5132536466c889929fc326847f04c21934230825d7cbaf13253d1e7a38992a1a726848694e5593423952512ca251325444688889929bb326846ec5109a212264a4b4c54f1325433686689929adb2ebc4c94d2f9a5e264a7f2cfe513252e9e5d38992943f287c4c9514593424512810d02113253a7e74f89929c33)))) (q (q (q (ReplayFast.packedGroup 6 0x2acc5be8c8919a622dc8aa8a7119a622dc87b8da30e5a1db26d1ca77117e29c466988b721ee386c5668acf1a26084c7ab88c9158a02fc6ef831704b2382c5eb89df138234ac67acfb320e21daa7d9cbb51f6633d287bcac521e641cc87b4c8994ee2acc5be8a71158a3adc72390f317aa41cc45b90f79196231c5dc90f696fb284c7288eb6956722fc7258213086e2d3a725c8132281309621a8c24a27b43cc3928b4ca25344a446587d9227944a645f8f5711922b1453b8a712252392c21a8a8d21e6273475b88b7159e284c5e48ce7211234ac4634e4b97f62302894c81322813c1678290e0984b10bc612912911a12d5e39286e50edd2f4e3958e511699375641287eb199d323664688d09b8b293c52b8b5d15c22b145298b4d1bb230fc695872d0e562b3c45b88c7006a3712646c67f191938a67288e28a0e71c94839876e9ee7305c7b88f731ba9298e5ea90e094cb3d4c1098e2295d7232c4098bbaa1c32b84723513d9026225a736c03521ef43dc5a04e97902645027b0ce65118143ee87d8cd31c8d2fe621b842b11a22d6652b8a4f0dc240ba702ce05205d2d8e2f78fd51f3a2d8c5ac821b042623444328bc096c7171c5b14b5996b217bc7ea8f9d17f23d844328e971cd92fe67ea8bf911a220743f1913c9ec315cc89785ef1faa196c7b0881d21c22bac5c788d11c422a24879876d14ca298c5e94f61a25e3f547b08bbe96b317bc7ea8f9d16b22d5c7258ab3105e2df2897c5ef225d2ace2f78f9d0cce39b410b88d1106a21cc5598bbf19112d8e7ce86671cda21c474b4fd59faa2d8c58a88131b453f565b18e231b763c0458a4b63a0fa388a7a9cf531b752a264a38a8916c63f545df4d6799a6359a4f5c9eb102629bc5b28a6094df04244098a6f1cc927ae4098da31e5227ac8648437102604244ea90a91196439c81d8aed14ce335c5c585b89e5327ac7948ec9183a22f45d888cb219234f44688109188d3ca660e88bd176215ec45b88cb13d6204c78888c71e5234f480088d09e53232c3728b68983b2ec4634857b116e232c4f58fb5219230740848c4717fe3ca45538ec91e22231c3728f2114cd30764688829176215ec45b89eb102634f442f8725118e30747884bb19f6a43244098109176227544658fbb1ffa2d9445f4fbba19227545d8810918d227ac7da914b117a3eec55a8b3d119640ec66b8aec98e704d40478c7303de3a7255acab5199616c445b8c750a0613fc0478d54956b15ec55a4ffd8bde2adc45b8ffd0c423f9c8988fba94c322fc53088cb11761f642b98fdd116e34845668b451dfa23247da8d01118e34dc01a808f1c25340646588bb0fb2232c3728d0095d736ec7a98a60968b22ec1888b4511921f746314ec391961b847614fb59f6a0b9c3968aea9f6b1ed417188c6991315cc2fb912f9026188266bccd7225d306640988549d032b3c50980ba9b9b15cc30a8dcd1d012f2667382e7021231ca800d14117f6403408488c0a283368c460907d1629368e6d1914120023c2a8a0d141021229bc7328f9d1791368e4658da321f222326d1d1411b4622ec53088bf183223045378b8f0386042461588bd1c3e085c4688c891f6a22dc5cc90e3119237e4047902b1dc135ce46081c31ae537e66d188bb1bf23e242bf8a61117e438c46491411cb641fc7958ee1159211bc1738b33118e0dac6d6502b88c611bc45b88c7026a40ac5a949ab8af626aa530ca6113c62342530ca61228230645258bd094c329848a08bc91f1632847fc8f5c9497232c6d188bb175e292c0e18fe50f5a2154396904d11961eb44b48c8b22823c2c0848d1322462cf48578f229fcb3f94465888d1e7a43e46d188bb175e070c4b48a4b21c62324645914120023c2c7da88b71bf234243d685b305ce11bc6d688c706d609341b2902b16353f965d78a4b13c623448a088bd0212311a4b4c9691fca40047854fe59fca22f44b488c1142629bc4488f6316a243cc70f4969a0fa25a25a8cb511d6d25a644889691bee2d4632a861a92d325a47a7907f1122251c6f18bbf210a2d4442f8b6d105a267c79590b51cd545065d7914120fa268466390cf117e278c4e989471bc6316a867d1411342331c6d188bb1c2e22dc83e8a4b111a43e444890cf1976251c6f181752162232c87186e51bf23fb44648e43118d26868a0907d149622444d089db0e2a1c7479688bf1be22cc47d58e1a9be3368c45d907d1496223487c9001159a3a9c7138df117ea22dc61f86951e8e3e647ce8ef9223e22f2796c88d21f2368c4b48f2c93b7276c4654f2d9d2a3cb453d49a1a28241f452589a1111a43e480088911b4622ec7eb88bf16ca433c6698de31ed222dc7a78b97197629dc0bd8e1b1f022b347538e270c3a354c7cc916b11962b244f68c6715ca2bea7ebd14120fa25a47a78f6913a7274c6fb5141a00245047854f69928e378c7b48858a283450482688caa28345048008a131e15316e4b489a120fe40044468c5b0eda3f5c7b48b83188622f45bc85ef150e35da62dc9691e9d45068a08da3117631a44d0888d21f240044488c5b1e16429c7288acd1d6e282c39587670eda1b2450b8a2f148e232446587d11a5e1fec3ff88c718a240c47138e5b037e2ff4592864b1576353c46a8505141216ca5fec8bb1192231c81888d1117e2ff45998e9102f22d6a62dd14111a2) (ReplayFast.packedGroup 6 0x3d5c464824d1f6a22ec0308e97149e294c52b8b5d1b2244f46e2872d062e33d2723cae11d2e3ed445d8f531eae23241c88ac5149e294c52b8fcd1f22391c8798e511c4e3a9c7109149085623444658e2516ba21cc3d68f9d20e63afc46388171aba3a4c0f3910d161d3e465708f9099133a5c7da88bb1eae204c64488b71e22231c3da8b2e991327ac5684cb9959a018465c8f3e9adb2304217821b1ec13ed67da8d6c96e7293c52b8b729f6b3ed40848fb51912231c39290f30ece1b944654c899d2e32247da90f315c2293c5298dd916fa298c56788b7006a25e4409914b1cc6327c39682e910a93e6e7ab88c9158a028c7cd4fb599122b845628b7d14c622dc73688c719123ed44368dd711953ed66448a63116e2b845be8f5711922b1439287b512f2204c047885519ce45540624a6399a6298a4bccd6d19122b145278a5712f223444398fb517a62d7476290e1184a41cc46588c70f5a32345dc8b410e5a0b74775905d1afe256a5a0cc89158a3a045a08f049d8b293c52b8b5d1ada32245708f571192294c879909b227a376461f876d1b8a2b344638acf116e1cb418b82591d8a00d4709906719e943865278a5712f223447da8b5d191221cc6b68f5321c22d347d08d7f1c3d2d365278a5711a22d743968b4d17a6334c87b88b6a1c325e44688fb517a63d5c4648ac5149e295c8708acf19a63a0476a88b7006a377c60488c7062e0964392914f1c1543866448ac521c22f5445b915519613ed66448fb5116e334c5ea90e09f6b35b421b8b4f1f6a293c4bc88d114ae35b40848b5d191221cc57082131f3a2b5c72f85f71aca205c8aa8dcc92f335b4215821b169e25e487a8bd5116e00cc5668a771ada086c215857319122b847ab88c9158a293c5298b7d2166187c6ec916b21e6423464c816517ae28aa859cc8915c22df44bc90f517aa22dc0198acd1ada086c2b98f5711922b1456790b31812327c05f88211bbe18744d18bd702be2bf2859cf57119225e487a8bd5159a2b3c6358d6d043610ac39690b302ca232c69c8cbf118d25e66b6821b08563d4c6448ae121363d8287acc8915c22df45ea88b7159a29dc6b6821b0ae63d5c4648ac522aa43d456388170f4e18742dc89a322d625e46388c351ede0e0c6738ddf014602840ab8cb110aa0c5c12c8cab020e1c9486c88c6a1eb2f5445b915519122b845be8acd14ee35b410d842b0ae63d5c4648ac5149e294c87a8dd9229243cc846916b193232c45d48a2b0e5a231c18b809104b20b7c65587b5179a3abc5ce8c81190e30d44aa898f1296261c68650f597aa22dc8aa8c8915c22df45668a771ada086c2b98acf21ea45ac3048f6f1812327c2dc89a313be3f2c61a4f6f94ee35b410d8f5711922b143968f6f18e230ec6738854a1eb204c30e50b39ea6388a53bcc891026413a64fcf5711922b1405f8ddf062e327a644cd6d117e293c5298213191222dc2c28cd317aa232c7238f4714ee1f5440b90b321ea39d253bca77117e084c64488b719a62f5479f8e4b21e63d4c80688cb149e295c4ea88d116ba37547129073118e2ee45298e471e8e2acc2c28ac522523d046b381db1cea06547d14dd59baa2342894c8bf0426392c4ea8f53191222dc6698bd51e7e43cc5278a57201a23445ae9073118e391c4658e250b0a44a4562872d05ba2ea43b781d9221242cc0ca87ff1c3a215c4128dc8991332246698bd51e7e43cc45f8e4b1ea6084c5278a57201a27544688ab316ba43da644c8bf1c963d4c10989d51566322487990f71b1b40346c64c89917e084c72589d5156645547a98f5711922b145278a5719121cb43928cb1118e041c1268e3511a22d743b59071183e2ed46d489e512920fc459a8acf012231fc0558eb7136625ec5588ecb158e15cc6018a9f12a125ee45f821303ae44244bd8200966b22fc1f88f57119209345628a4f14a602fc6ef83171d8a2cd455883fb07fe075c7118cbd189225144c88acd1a1a386c4c29012929322fc1098e4b13aa3224392872d1eae2324463824d22aa293c52b8e3511a22d743b59071183e2ed44f28ac5156632c407e8949017e377c05183171d8a3c7c4d4909b159a35ec4e08fb29e3f22fc78f8e73156206044fb4949917e084c5278a53159e3ea475b8f4718ba076c2b9861e9c6b3d5c46488bf0426392c4ea8c890e4a231c1268ac5156645543968cb101fa041c7a98a4f14a60fac8a18e35159e3ea463f8f3f1d6e2b347a38a7318ba39cc3b581db130a41c430f8bb50afe099c13189491ca538d645f8e4b1ea6450c1f580fd118e084c4ea8ab31eae23245628a4f14ae02fc6ef80a3062e3b1471a8b5d0ed641c460f8bb513ca363c4d4909b159a35ec4e08cf49b1f3c7c7398ab1130a27da71ac8c71eae23247258ac5117e084c4ea8ab3017e377c18b8ec508560fac5278a531c6a363c70d90711e8e307c62e8e7312fe07cc5934e35918e3d5c4648e4b158a22fc10989d5156602fc6ef83171d8a10ac1f58a4f14ae2b346bd89c119ea2e0c8b38e3503e607d44fe90e8991322fc1098e4b13aa45547a991291eae23245628a4f14a6295c5a688d107d610ac8069143020e03f46448acf0eda1d9c5c18d8b22ce41c471a8acd1696262c42b8da90f6a231c1268c1f1c062eb449e8ba899133adc539876c956739443958b7d14e61db253bce4b14ee)) (q (ReplayFast.packedGroup 6 0x15cc7f688130c2a217c82788bd200a1dbc5348bbe952b2bb45b48a9518f5274674b8bfb1182274421a8f6111961eb479b8d110ad215f47f68d8516d2451c4448a9d171616ca688d0dd1d2e2fec460843513a23d844658f3716ca22fc3d68d11116e3f8c30e86151f1236042f78acf128e22f46f48fed200a311c81288c69fc73a5c5fd89d11182232c3d685b9086a3d8479b8b651f3a205c4438df31fda451a688cd111fc53cde56888b71eae3cdc81d88cb0dca231c409913aa0773a5c46586e5118e41c44648d690afe15cc2bd88b700c209345e58e5b1cba280c81d8b6b16aa2b7a81dce97116e2f2c5fd89d1119635a43d6903b1b562d5279bce9717f6274446587ad1e6e16c46d285b30afa451a79bce9717f6230421a8d851112232c4e887ad16d22a747b08b8b19ae16e25c5cf9d119615a42be85a717163cdc768503b91961eb42d88da50b6615f42bd88b7228e1b9484088c6a28f36148a38b689ce33e745538ec8a1bb43745fd88c1021243745fd88c11ce222ec2198f611f3a31a446587ad05ce204c81d85b30b722dac7948b650afa3a042b488bf15ee234460b886519d61f1c768503b99ae40ec6c250dd90264502524c8cb0f5a33ac5248ece9ce3204c7384deda00a22f27eacc171cad411e45e83d306d6411a738ce9717f623040848e709dcb2a4479b4e719d2e2fec46089eb05ce39c47635017a02e2c82526c4371ea6070c5c74baf975e232a626c8c9212e352c6264a5394a6293452a88d110ca3e1a5d7cbaf1dca23047ea8ded139a3b944608baf1faa37b486e8b8f1eb5437677288c121ba2ebc7ea8ded118e2e3c5c38ebf11913f5686e8baf1faa1c9438a88c714c63b0486d903694c743747ea87ad21e61d848048aed116e176c5318c209fab3b9446088131d2e10d43d688549d7f3f0465450dda1ba3b944608baf1d7e3f5251cc8d1155e2d7451c4ebf9dca2bac4604f099bc62efc8498f089d833f047608ca8a1bb22f4409904e9fab15cc3d68fd51f3a3a5c802821b14ca23447bf8af91b022efc84990dc9eff3a5c40b8819110e3dfc75f8bc09dcb3a5c7a98ee49d833a5c7608d3921e63f547108f5319422c22760c4371d82230269cce971a7210dc58a4d399faa2e3c6508694975f2ebc69c896d1195436e5ea8eac9a7343cc69c8baf11961eb42b9881315f2385c842904f1b0222dc45e810922aa40145df909321b6422c3b38b1f18f62dd269ccd3915b62eba69ccacf1a72204c7634d39a1e63ea256dc9eb11961eb456d88c921e6067c0d08f5b118e273469c49d79ca2275a594cfc116522322693c3e91a4e3e0c59049a39662424a832c8cb0dca1eac3928b8910ad2d3e7a9900d169e231c2b988bb0af622dc10d8035119641944648e4d170e329405587ad13462e74409885f0c3618bc4a849a38ae622ec10d88cb0af622dc5a788c7006a41944648e4d0f5a02ac6528b87200a424c40989a30c3617cc4a8506591961eb48324b4f9196086c2158b4f0dca30143928766969f086c2158b4e949f34f45b45005a00a3a5c5fd88c1149e43cc52b88c7119630ac45f8435220a35b44688ad70bee374c63e8a5e949f30ac45f8ae114ae231c8028e9717f623047ab88c9158a293c5298c19187e22dc5e48f5b119530ae52b88c7200a3a5c5fd88c1086a084c61590f313aa2dcc4688d2b07760fac8b34a57a00a0ba452b8fb511763a5c7ab88c90722293c5298cb91cda15fc2bd8db91cb6232c45b8acf1e22376475b88bf14e63a4459c4e6d94ae401474b8bfb118210d47da88bb149e294c7368b6b006a22dc6698dd9117e36845324e6d94ae401474b8bfb11822b145278a531cda3dec08482132222376445f4e6da00a0ba452b8fb511763a5c5fd88c118d2293c5298e6d193a3cfc6ec8eb7117e3d1c539821319461db462e884b10a60fac5918cb6993b401474b8f5711922b145678cd3017e339c45b4e6d94ae284c75b8a730e561db2726c57f0af62d4a52bd0051f6a22ec74b8bfb118231a421a8ac5149e295c87991051ada30ac4688e511c9a232c45f8b5d1cda2b844398c9d116e391472f8d3d0f5a28447b885b0a00b401474b8a4f14a63d4c64488cb1b0e306472388c71eb62d5c8798d8c9833284c7288fcc9c8f32247238f5711923ed445d88cb0f5a36ac6c38ae1037e07140e18e971ea60e445628c191d3231b46ef910d04920c5c7cd90f3201a3a044688f911f4e357460b8a0116d13e6e7ab88c9158a377c1248fb511763a5c1c88cb9187e3e6c6554c6d949e294c05f80bd159e43cc7e64c1991961eb43968c189b0f22fc6c38aeb2241361e45f82131f6a22ec7ab8c891c8e232c3d681c31d2e295c5278f5b118e30646c3902f20e231b274cc0a101fa02f25ccc813221a2e6474c4c6d8f5a23241c88ac51026218c6368d9920062eec5cc8c67112e297c2098a3b0ad20c5c84c861c9b0f32247ab88c91f6a22ec46587ad117e3064395872d1eb6231c6d582131d2e0e445628a4f14a6234421583eb1026319c8b3876b20e2400c20983171bbe02fc5678eb71e8e31740ed8d86a007452c2088ad12005391e72388bf1d2e2bac5324e479d2e3ed445d8f5711920e445278a571c8e334c45b80611976389c4ba813b1e0223445ae8d9120e6231a780ce971f6a22ec215821b1e0136465628a1319a622dc73690f3006a) (ReplayFast.packedGroup 6 0x2fec46090eb119632bc38e885310a231a4669857b1aea351430c85f316ba40bc84986e91e8a165c31486231e662ae470d8e2d19c935166698e971c922fec46090eb0e3a1c544298851105231a44e890f31a8a3adc55b88bf1e8e17cc5809093196e188c7a250eb9c92232c3d6881321d5392674b8e491176385c87c8391220e2322538c8bf174e29c46064ca9970e22ea70bce4911763a5c86e89d121e6385c5678a1319a622dc65488cb1eb6231c174803521122b7c4288f4f158a3d543b590711a32435c464831700c209346a44f55a1ba392445d8e171196274474b88d1084e2fec4608c691eaa1eb456f885121e632a47a790051e4a1c544258cd3116e3d6c4638bcb006a251c6f18acf0eb22a245c18d8b0e8a1d045668d8516d22a747708e4d1192398476c8f751b9e1fbc3038a051d3d393645b88bb049a393469f861d1cde2fda56fccd3116e43744e890f31eb6231c01a82e9128e378c5678e9717f62304468842719921db43b388c915122e0c8408adf16a60d944fc8d529953385c7aa8e491176232c3078de31d2e43745fd88c118d2274487987ad1eb6231c8b488c91a3232a4664876b1a52364c84987450e822f1a70bcf551c9222ec74b90dd17f6230463488d113a243cc7ab88c91c2e352c6a288bf07d6085c7a188cb1eb6231c8188ac91b66078481a4ac98f5a3a5c468842715920edc5728fd29a8b2744879881321ba17bc55b88cb1eb62e1c4634e179eaa3a5c86e8bfb118223444e890f31e7e3adc5058e171e72420c6a285ef1a9a1db43b388451e9a2d3c5238a1715cd385e7aa8e4911763a5c86e8bfb118231a4468842713a243cc45f82171026232c30d8e170f5a3d6c8b58b7b116e231c51e8bcb15622b241db8ae5227d3d5672488bb1d2e43745fd88c118d223444e890f3117a40145a788cb0f5a16e47aa88c91a32441c6648c911eea21445df8a3b0c413d5674b90dd1c9222ec5fd88c118d2234445e8b4f084e086c7118da111961eb42dc8a07077627448798f5510262aa47ad88c7148a40c48b4862115a63adc8b58b07142a304480c516999a62e1a7aace9721ba2fec46088d1117a232c3d68b4f200a27448798ad910263d3c5df8f5510bd36066c0861b169e45a2724c8d11d2e27448798e49139a22dc2b9915510a21cac3928f4f1d8e18745fd8b15118e2b148028acf22d603f40839089117a2dc445f90e907d6450c10b8b01032a26144b0894d1352426c4a18d7b01b6059474481c6a2ab274487989cd116e455472488d113a243cc58a90dd0eda1d9c4e688b71d2e109c2b98cc72042251c6f18b8313e222fc1f58b2115be232a4f8ce4911a227448798b1521ba1db43b389cd116e3a5c2138573198e40844a38de3170627c41f58b2115be232a4f8cbaf13a243cc2b990dd0eda273445b876713e2291c8278e1b1c3a2a3c517905f0cb217043288a1917c2290a827c8d11c9227448798b1521ba1db44e688b71d2e109c2b98cc71f822324409861d209e372c45e809d0776339c4cc8d26a043204c57c4cc7842e086c54488bf1a9a22f27a6c9d121e6437440c8f4c9c93204c74b88d1084e392466388c12286085c1f589d121e643742b990211f2622f484f90050776072c62188971b3a33045b68f2f02c636fc56390189f27331c74b88d1118239248a18573204227448798f93116e3f648808db12072232a880ce9711a2109c66388c11c92085c8a1857320423f64409889716da3ec44e890f31f2622dc6858b6b1b9e2b1c4659059220239fc46488c715be44fc0938fa91c252b7e1e983d515bd2db65528cd89fb33f643f187cf1b9d392640988bf13a243cc86e8fa91c92251c5b68f391a861db45348b6496db22fc40989d121e63ea4724860b16da3e9444b4b6d917e204c86e89d121e63ea472489471bc621b4849876d16da2d96810885e9c9327448798f931e7e3cbc2bf85d71af63922797cf2f213e225a6ddcacd116e15fc8aa8e00a27f225c6898fd29d7716e42ce8eba93a3274466388c1227e204c4658e1f21ba1eb46dd872d1fda217c5b28b6915da1dbc45f8a91153a34d479588d11ada2a2489788bc9b7743744e888cb198e230489f8813228238846dd8f6d117639446b487ad1c3e3a0445f90fb10be2cf44c488bd0b223ff42be8e7120762e224c4c9d1119636ec3d68cc7118244fc40991411c4243747b688bb1ca22cf46b48e81117e43ec42f81c51c3e26247ce90051ada23445298fe910ca2efc5128aaf158237747a08c73017a37cc45b90e50d4a23245c48309212e34c47044e519ca2275c4d5896f226d3d067a08ddf135631d445b50fb8f5a274466388c1227e204c8a083a50e5640243928f39116e231c87d8cd30af63f7c6d58b2d119244bc04a80810612429445e4e8193a2331c460913f16ca387a7b6c8cb13a2331c46088131ed936ee4e88cc71182204c4658c691eda22ea4e8c9d11b76230489f8e81117e2d9470f513f886a3a5a740ce811196274445d913f1f4236ec4608e971ec21eb42b98af922a2353430f8845103222f48b585f9200a3f547158e5711a20eec58183e502c616e454a90471df5395e2fc88bb119615cc3d68dbb11822d747f78c170f96395c4ee8b029caf395c3238a389fab3e7410d88d116ba3f52740c9d11ec222ec6698e8122aa22da7b0c8cb0f5a437439689d11176))) (q (q (ReplayFast.packedGroup 6 0x3b3e83e8ecf1266231c59488d12286232c0b790b696533b3c59487ad11952ca659488131fa237b47844b299266231c59489a3200a22f44098fd09d9f3b3c3d688ca9d9f232c3ec8ece9813302442d51399812215a5a7cc0910b93ba66048854a16f1d8485b4a95952a232a7a4d0051e91268e3b089a29837306c7744d7b97aa35ea77fcc0910aa1eb44654c1ba0fa306a67dccfb1ea5344e689888e96e315cc5b849b18e2a424c5df89b09e1330247848ec69fa330247e84d21824e073474e4bf18b723d142b98bf098d720447e651339ea622fc0e582132265251e6048ee9128e31ac69049479bc6251c77f4ee9919641f47a98e970f5a3ba4468842b169e44e445e9005043639840e281bf17da1c548498bbf201a03f44098c670c4245ac2fc895121d222fc051817907d6234c59389951641398683e8f531dd2234489c88bd04363a5c2158e22a27341f47a98b4f1d2e3ba4468842b0f5a44e446486e11cc2388c10b88bf225e2e3c5448d1b0ed539867a986e10386441c7308a36a2731eb489c8b4f1dd223447618bed20fa3d4c74b842b0e3a1c944638e231f3a085c45f8ba70bde44bc44391689d873d4c5a787ad038616e45f68725118e204c42d862b0c4245a68b4861c969f3d4c74b8ee911a21eb42b4857d0af62d3c45b88bd1d86232483288c7006a2e1c6528bed1ea63a5c83288c7119201841c891390e3a204c57b8ebd0ec2351c2028f469d871eb42be85691d863d4c37087ad1d2e3ba44688b4f117a44e438e898d21e604243b58ec91ea626348798b4f0ad21eb45488ed915d92a4645e859d15223ef45af860d1d6d26367a9857d0ad210ac3d6898d151a39948a38ee4951b15a43d68ed915d926363d68ec89dd33ba45758f529dd31eb474b8ee9131a1eb454688bd10522bca546d07d1ea63a5c8028a8d201a22fc73288651f3a28947bf8c96931b1eb474b90f3131a20848a5885519fe22f48028f4e931b1eb44c6881310a926367a990f3131a3cfc5668eb70f5a1c9446381091c821dac5b487ad114a204c42d4e41a0fa3d4c79c88bf0f5a3a5c83887590dc239044648b152126289c62f88bd042638fc5cc8fa71aba186c30f8c17110e210c5a78cce98bf1eb44148af2962b1eb480288bd10522bca4c6c7ad1e12401445e8829102626327a9c8c120fb204c83e91411ea62c527a3c61b1d6e3d1c62f4c8d91a240143a18873191a22f285bc72d216e27a286dc129026222ec86d88b6943b28747e64a2594aa2892840d08117bd302660488cb21ba27448798e491eb6231c6578b5d228a2b3c87588bb1d2e251c5098cd31bc6183c3058ebf116e3bfc81788c9217e00d484490930dd23814562900521fa22f468585b90d0a1a0c5038c0b1e66386a5aed14521d622ec86e8e4913a243cc4a38cd31bc622dc77f8b5d10a21c94849876b118e401401a88bd0ae618744658caf0dd238145f18d0b0b72281c31486231e662ae46058e1aa28b45145fd90eb1176437472489d121e63cfc4658fa1223a15b42eb8fea97f7204c86e8e4913a243cc8a2885f17f622943b64bfb91962fec7f68e7a97f7204c8a2885f16963a5c1d290eb11762fec460843507ca3acc2b986209d673924409914510be232c75988cb21d622ec86e8e4913a243cc3b68767114a367c51d8c7b19b1451687588bb13a243cc86e914511923a5c724872d10a21cac392871d118e273475b8f3f116e2b3412680351196443c7d4910d1c0636ec844895f0c42289c81790ab2125443e87588bb10a215cc30a4e4191923904184910ea1d743ac45e900521ba39244e890f3149e3f1c2bd8c6910a235143104c699d2e43747248bfb118231a421a90eb117a293c5de88bf14ca232c3d68f450af6368423388c70426274487987671a3223248028fc71e7e3adc88e8ca3088a44348188c8f21e22ccc8844bbd9d2e43745fd88c113a243cc3b38d1911920e44838876d0e9231a42bd88bd200a3f1c5de8fcd223a294456088191f7243c44658faf156e231c2228c4d0f5a16ec8b59031061224e47e58ddf1dbd293e87588bd200a437472489d121e6293c5df8de3128e3dda527c8131d2e392445b8a4f11920e440308e5519521cb44298725118e00d4465824d170e2be430c8d3f1a7a2f2c5b44ca99caa22dc52788c91d2e43745fd88c121d622f44e890f3195222fc72e81cb0c3532a64648baf1196186c7ad8ca9118d395645b8a4f11923a5c86e8e4917f6230487589d121e645ac6a2876d0ece1d2472e88bf175e2ef472a88cb1f9a285c5058f5b21e239f446384a519523a3c6ae8b0a9cbb1d9c0308391117a084c46587ad1eb6217c4638b4b1a8e31c418483171bbd351645e900513a243cc8498a271d6d293e87588bd200a437472489d121e634643b388532126293c5138eb6949f293c46550eb9196274487990dd21d61c7438a8d451192392468c876b0e862efc5ae85f310a62144527ca4f0c41351686e90eb0e4a231c395871d0e2a1cb474b8e4913a243cc1c888cb1a8a22dc0308035049a39745678de3177e4224701902f158a257c6a38bb7062e288272ed0dd21d61c944638d45116e093401a8061170e3a5c72488cb07221c7442988510e5a27448798af91a7e2f2c81785f3149e18625e5ce97179641c468c90811cba0d945588a031cb615fc56c4d4593a243cc86e8e491d2e) (ReplayFast.packedGroup 6 0x3f1430a4d4da0b22ca445e8d4d0b5e2a9c6ff49c39192232c5668acf13862efc7008bf916b230e471188d11c6629d467d4e199c322f645df5059a0b225744645059a0b222ec5dd8e9713fe3a74767915b117a358c53288bf22320e4454d8ad5116e2b34756495da0b222ec5dd8e9713fe3a74767915b117a358c532895d1f3a44644f588cb19921b8438e8a710ed53a7682c88bb17763a747308b29117e22f47e38725118e3ce4464912f170d3ce65dd8e9d1cc222fc7e38f390e5a2ca445e88cb0f5a2fb43708d03159e023c45b8f4b21e62cf46498d849a0727ac7e387151d3a3e745dd8e610e3a340c59488bd11961b84538876a9a07232c3708fc70f5a340c5d04fc791961eb47e34e9d9d3a22fc7e4900517763a5c4ff8c0511961eb47e387150e3a303274ecfc913d6416445d8e9711962eec4ff8c0503963a7445b8f451eb630fc463910d21a930fe82c88bb1d2e072c74e88b717760fac4ff8c05187e37b462e80d3176628aa6f6cbbb1d2e27fc4f58c0520b222ec0e58e9d116e30fc40983eb1c4637b44658d691c3e42dc3d68f3921a233243b38b4f042223245a5819121313d1682c88bb1d2e3f240e58e9d116e232c3d68f450c6e204c6044fc991963f2453c8a7d14be22f47e4905917763a5c4ff88cb180a22ec3d6910715da374c69988c9118e2e1c2c08f451aea165c66f4d6391961eb438a8d6299bf232c36d8cdf187e3cc479990929f93232c3d68fc9102630227e4c8bd1f922a0c53f90591176232c3d68b4b17121b9437088c711922e1c7a286330c56374452f8cea9ba32a0c4658bbb1d2e27fc6e88c77154a0fac7274fc991961eb44098c09105e3f2282cc8cb0fb2416446488cb1ba6231c8b18baf1aae22dc1268e9717da00d4047910d0f5a2bb48388bbb13fe25b487990db117a456c69085731dde3ec450f813f1cce1cb405f8fb30612377a733c8cb0f5a3f1a86dd163175e232c3d6896d20b2232486d90f31aae22dc0478dd3118e00d41268e670b8a29246998aed0ae62fc475d8bc722723c6c407867d0eb2302431a8ab8a2c727ac82c88c911961eb474b8bed177627fc45f8e6107d62ffc5328c0522c6231c8868abd158a401445e8aa91502337c39691591a6615cc5f885b117c6166c7d48b6b1e66426c05f8bd520dd45663ec88ca957b232c3d68abd1f8d337e46587ad1f8d2af674b90591192443445f8a6511961eb48498abd19be43e46b4838b19b245647e8857317e23e7c58e515991961eb466c8bbb1d2e22fc1f58e6113fe22f48ac81cb226615cc62e8e69138a286c1e090169fa3232c3d690f919b241644648e97071635a445f8a6517760fac73089ff15023f446048b4b181e31dc0e9857721d2410c7344cdfa1262af43968e9720b223248868bbb13fe22fc7308c0514ca232c3d68cdf061245645568a8116622f5682c88c911961eb45f68bd5116e3ea401a824d1af602fc85c89b5176e2a5266fc8cb0f5a337c60089a2a2733a5c89c8ee91532222c66a4a1f9af6231c3928fc6a1b743cc74b88bb1f52299440988bf1dd21c543928f3921b6231c50f909a95032a0c5408a7d1f592eee5dd88cb0f5a3f1a5ddc8d110261c545dd88bb0ae63d5c45e900521262efc3108a270bfa37843b08eb69eaf23447a988ca9777204c4658bbb1ead3a7604781351d393d5e74b88cb11a23d5c45e88131ea53d5e46587ad1eae30148909105117e294c8048b690ec23f1a804d00511a227ac46590f3201222dc7c78ef11ebe424c2fc91489ebf232c3d68fc6a0131eb45f6808f026a402474e881303de2d3c7af88c71ba634d46b94fc790263ba27abcf5711a227ac8028fc71b121db438a871d22863f3445f514393d61c5438e8f5711963d6c4639143187e36647a44d899b123d5c56988130eb2232c3d68ee8a133450c0e5909918e20c248084ad39d9e23444f590051f8e2b4c59b8e2d11961eb46c28fbf16d23bc43e88f729eaf27ac4658f5b118e2e1c7ab88c89b13362468d88bc9b13234446588131ea5346e4f58e231f3a346c46590051b1222fc5298a551192332438e8c0c94ab29547118f9d1b1222fc5298b87200a3e3c6c488bf1c463e7468d88cb0f5a376c74a8c2918d63e1c756857f0252377444b844519ae16da52ac9eb1a36232c7ad88c69f0f22fc7c38a55143944be2bd8cd3225d344e6898f0a97db204c5f687ad11952a9e7ce8e61154d2fb63958ee89ae7232c3728b689bc337844654f538f5a3f426c0cd811ea52fe65fc8f52949b29347a94ad595aa3d4a575caeb1ea52d8e5b18f5299af335c7a9507da0fa35ca714d07d1c5127ae4f58f5292db25b47a94c29a0fa30a2890d1211ea5388e83e8e2295372a6c7a94b7596ea3d4a8add07d22b52eee5dd8f5292bb41f44ae50e9a1d23d4a88cd07d223144168828f52a137426c7a94d1b9a363d4a7cecf9d1ea53c2e83e8f0a9f033e047a94ddb9bb63d4a6cccd991ea5362683e8d88980b30147a94bffa0fa2ffa730c2171ea537b60df8f52a16f041c7a9514384263d4a594c21b1ea527fe2158f529c4341f47104ecf83863d4a70fd07d1c3d406e21b8f529ac720c489c4de19bc2358c3e5901a94cb3d4c53288bd1d9e22ec0e1881313fe1eb446549ff9ea641f47e88c0911a227fc2158e2294cb3d4c76788bb03862bac5324ecf9d9e204c46587ad1dd1)) (q (ReplayFast.packedGroup 4 0x20bc4188aeb11a239845688ae520b222dc6c28b7521013d4e409914095d72bac4098bf311963d4c45e87ad1dd2401489088131e9d2fce45f881317e622dc58688bd0bde420c5b88a65210a22ec2be88cb0f5a2e2437286e1118e232401a8ca4961b40145869093a1263d947744b89971230225f9c81317e5416682c8f469b0341646c05083a0b2420a842d05921092b4682c8ad09e9f41647a74bf3a0b22fca532d0590c393a5e4098e9714ca22fc7b28b0d1dd2424c5f68ecf18360e4483e88bf13fe3884879900515c222f45b18f80a0fb27fc83e8bec93ff204c74b8a6513fe3bfc45f87150e3a32345578b0da0b2378c5864bed9176232c3ec905911762fb480d8e9714ca27fc45f88131d8e323446885731362251a80dd01b1d2d2fb64098bed11a222ec7ee8c1b2282318c5328acd117e2dc445e8b291c4605945678ea51ba6231a567d059159e3b1a5f6d05917da22ec4658d1314ca22fc68f87a513f622f480288131e112dc682c8b7093f741642c389fa9a3f347c4658c1719b216bc7f74c1b9192306c45d8fc111961b843ee8a8a9837232460d8c2719a6434a60dcecf21e6306c7144c279d2e232445b812b1d9e309c5268c9114ca22fc45b80331192386465a90f913863f3453288bf14b623444ff8d4d1c45296e82c876714b6) (ReplayFast.packedGroup 1 0x4098bf3200a2bac46891412126378c6c04bf397e62bac46888cb117a3d4c1f58bff21e62fcc4098e970f5a3ba438e872d1812))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x12200000210000000112102000000000000010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x12200000210000000112102000000000000010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x12200000210000000112102000000000000010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 169, 176, 181, 184, 188, 220, 225, 249, 253, 256] 0x12200000210000000112102000000000000010000000000001100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 110 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 45) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 45 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)

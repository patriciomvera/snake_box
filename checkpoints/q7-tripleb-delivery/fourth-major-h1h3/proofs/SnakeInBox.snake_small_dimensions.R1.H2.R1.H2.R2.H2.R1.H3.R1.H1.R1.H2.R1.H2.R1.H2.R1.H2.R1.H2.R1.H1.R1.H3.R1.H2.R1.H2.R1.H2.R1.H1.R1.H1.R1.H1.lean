import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe4c63943d9872631c21ebc39318dd0f561c98c6c87a70de4628437f86fe31021e8c37f187d0e061c08c32872f0e04618437598460e5c1ba8c14879f0e5c60843cd95e616721e5caef0afd0596576816481472bc405140a195e2028204fcaf1013d011e5768046879325145dd8948878f2c1c552882513e50f164b68942878718fc3208b1687832c144038a0513790efe4038a0510790ef608e8af6875f379c0008de8875733743408cde874f1d3c3a887530eaa0c5c45588ad162d0e860e88afa83032bc40be818087370a6457d4395811a02221c1caf90d962dec364437d9892312c1bdc57915f90dde667831d19a10dce6768cef02fb2bec0be8aff0d1a2c1a1b8ccdd1696337a1b7ccfb064a33f206ac5cd01aa2c02083ccbb197232345a28c8e81f3328c07c8ca48017002c65a8ca3194a0d3c0058391072632d40838c6318e63214005839306f232d40838cb7193632746468c8f190231c41cd8c60869f31dc5a18c78820f32946518c591672316a005c3a1020e0e4c63a839118ce0e0c62b837f188e0dc41b7837306ee0dec1a7800b1f563ea45eb400b80162f921a7c34f17e50dee1bd8bfc86ef0ddc605437386e6306a1b7c36f18550dc61be8c38820f0e4c1c8837906fe0e046448c8b18ee31e46398c6318ca316462d8c53188230cc083837506e2304c60a8c0f1806068c60041079846307460f810707290e861c9839106f2327c6508c8d191e0e646428c7318ca0e6e6288c49166a312a1cccc8f191a31dc59f8c78872f0e5c5ff831918010e5e1b88c02872b185457b439398d20c7c635439186f20e0c62a437987220e4c1bc837506e230946138c1f182630546078c03034230021c9c38118690e461bf8c4287070e0c1c0837d186d0e0e1bf8c44870330b40018c2e86ff30ec18d8c3c86fb0dbc1bc8c2886df0dcc1b78c1886e70ddc1b98c0886ef0dec1bb8bfa86f70dec1be8fa91f4e2f521bec00b17c50dee1a78bf086f30dbc1ba8c1686df0dcc1b78c0686e70ddc1b98bf886ef0ddc1bc8fa71f4a2f4a1bcc00b17c10dde1a78bee86eb0dbc1b88c0486df0dcc1b78bf686e70dcc1ba8fa51f462f421bac00b17bd0dce1a78bec86e30dbc5fa837106e63e847cf8bcc86e7002c5ed4371869e2fa21b7c36f06e23e8c7d08bce86e3002c5ee436f97d60d3e5788be680172bb45ec400980122de4005434780122ddc005433780122dd4005433580122dcc005432d80122da4005400780122d740054005800a2c9c0034325800a2c94003431f800a2c8c0034003800a2c84003400180022c7c001431d80022c74001431b80022c6c001431980022c64001431795e62bbc589431195e22bb4588430995de2bcc587430395da2bc458642f180162bac00442ef80162b8c00442ed95b6002a175cad700150ba655f800a85cf2aec00542e59496002a171ca4900150b86523800a85bb261400542db9076001a16cc839000d0b5641b800685a720d400342d19066001a167c831000d0b0e4168006858320ac00342bf9052001a15ec7ef00050aee3f6800285731fa400142b78fca002a15ac7e100150ace3ef800a85631f7400542af8d52001a151c6a7000d0a6e3528006851f1a8c003428d8d42001a143c69f000d0a1634e800685031a6c00342758d32001a137c697000d097e333800284b7199400142598cc2000a129c65b000509462da8006849b16cc003424b8b62001a124c5af000d090e2d68006848316ac00342378b52001a112c5a5000d08862d180068433158c00142118abe000a107c55d0005082e2ac80068413155c00342078aaa001a0f9c553000d074e2a88006839f153c00341cd8a9a001a0e5c54b000d07262a48006837f151c00341bd8a36000a0dcc517000506de28a80028367144c00141a38a22000a0d0c50f0005067e003850d00090676003850b0009066e00385090009066600385070009065e00385050009065600385030009064e00184ff0001064600184fd0001063e00184fb0001063600184f90001062e00184f70001061600184f5000105fe00484f3001505ee00484f1001505e600484ef001505de275800882e713a4004416d89ce00220b4c4e10011058e260800882c312fc0044153897a00220a7c4bb0011053625c800882971154004414988a6002209fc451001104ee226800882730de4004413786ee002209ac373001104ce1b88008824b0dbc004411585e2001207dc2eb000903ae174800481c30b9c00240dd8582000205fc2bf000102f615e800081770aec00040b9856a002205bc2b1001102d60ce80048167066c00240b183320012057c197000902b60ca8004814b064c002409583220012049c18f0009021e0c68004810b062c0024083829a0002040c14b000101fe0a4800080fb02fc002407b8176001203cc0b9000901d605b800480e702cc002407181620012037c087000101b6042800080d7020c000406981020002033c07f0001013e03d8000809701cc002404980e2001201ac06f000900ce03580048063019c002402f806a0002016c033000100ae0188000805300bc0004027805a0002012c02b0001008e0028027000d00860028025000d007e0028023000d00660028021000d005e002801f000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x16f44a5401986ca13cc00c8111053a25ec00e862f0b7e189a00ecaf512b22be4278897b0a0a157c00e851915f213c457a8959003a0a8c1438aff15f213c42908af50b7e21042fe84c10e96084412d83090a49028e57a895915f22bdc08e809d05320aa459b8b0115fe1edc2e588410bfa218c120888f062e0a1c28c84c10e961e3c1e4401d88a621044314019804e0094024836515fe00e457a803b15f20aac58584f316021664001803d006a006c57d836b12b2006400b800f001a076c131817d040a2bf40c08573030e007405485bf1082028c2fe84c10c261d2a2a8cb670911152e3a58afe89df0e1424144c190c6223c27784c08a4b2c1c40f82bb0af1146e5838ab3104a27d448682a309b50dae57c810f09d62bdc14c84c316010d8e15185190af10aae1b180270072006c0128035007625ec155436596022bec14981db043a098a1b1c039004e009401a803b00360aac2a543418b7e21044a540a195ea159431a8633160e155405042ad8a4214942a8854f05460c5a155cafb15f22bd457b811d166e0a641548aff16021bfc3db82279602172c56687a282ef172c5668841128d05b628d8f808227146c7bf40a789aa16fc4a440a18a16156a04fc3411605006e04f81770092009400b857f1616044c2cc800d0142029c00d82ad06d62c2457d816d1302044c2678b0106c60d942a1844102fe1f540eb8227055516065018a01162d0a763ea829d160115fe04f89810a9515f65638ade8af72a7c5498b168af327e4583456f85a60b6442f456595ea1edc2de85fc8ac70afc160885e8aa70b342a94561954e1a244f9455f90ee21bc431455d85760c242b68afc8ab72c1c57a87b70b7a15542fe82410c6618d418b8b1710322a4c50789fc8ab3179c2f486268aab2b2454f87d315bd142e2aa8b07162e142c50889fa8aab2c1c2a789f3142215522abcb071032153c4f98a0f0aab2a7c58b4553901e2c12143caf90d8e0a1c36242a385462be22a7c54f160d1546583881905a6153e4fa8bcb13f105de0bb8b0889b7092426d454d85360a343614177805200ec57c803915ea027c089800d002e166405080a700360dac2a68b0b09e225644c08afb007a153c2a9829d0a0a154404f81130b3226042a7800d002e0284053801b06d605dc1b144db89b60c5a2a9c9810226166458085bd0faa18842a8817706c5154643c887310c5146628c8af88a9f0094024809f0226003400b85990142029c00d836b130211d42a1817306c515364c0854b8b322c1c298caa50a61043e0878af485470a8c14786c2821f256427984e8813f152c57b810f013a00e40248025004e076c04f8b0916162bd44be854d099e134458089591082172c4a3454d96162bd44ac84fb1082172c4a544db89b60b5442f409f8032005c007800d013e0604054844b030d152e5848af7013a043c024802512fa14fa2a4caa509420b0c12483168a8f172c566894886830cfc5af834089b7092426d4545862e114c41f87fb10c9150e57d844108e915067b5849f1ed914fe57d81db08ea110c0be83c7160e2f2c298c82512151496435887510c514864308bb710bd14764948b168a373dec19b8f7c8a0721143fd87f889cf2bfc55484e712220b0c28144eb89d62bd2282c50515ed146613782750d85145e584851589aa2564289c84109ed144633c86c305361c8a287c70b0e120c22286c45514cd142e54989d109da2c5c51586d3149d14263d08ba90f4d141e4498a2b10c514163108b8d0c45140e28084ad0e8e0a0412883168a031c14381830889d313a457a44ff908212ea27ec825111513ee58081f904c513ae4ac84eb0f6e12d20edc1db15f513e657f874b174e1d0a27bc5bf09eb25dc4a344f38f7a2bf2278ca2f146e2c141c2841489df092c146831689db22444498b1689d72c0457a8267077a1f14274c5fb171a17e2273c81d121513963de8afc89c3093418b44df849a114c18b82d110bd13761db8b5f0771136e168831685b70b6c18b44d791062edc44044c395ea1edc25a44c195f21b0c431829b08a512fe1338b00887310e458144bd960e11541e3426384c62c0225dc96d129912e619b84c2813b02742cd8afe84d709ac58044b7870a0e2c1e38b0a890b121458544b595ea25642e585fa89672bfc2cd809e89630c5c2298817111112be048857b16050b0e48582c3122112b657f8aa90e8112ae3458308894f208448544a584d62d6413344a192262ed44884499954a242a233c4670fcd123651e847583aa2bea238cac314f228d456c446f80122b1c51d8a9f15bd11b65858a771526115a234c7670db21f9a233c76708c71d94229445d910a2ecc444445b94fe2a0c19d4457961629aa22ac99913360c22229c895111e0c5a228cb01099e0804131444f8a5a2254432444d8bfe2bd2224c919089110e621c88f10893246c18b44478c062bd2222c12702520c4221ec38b132e2c1221dc09b15522bfa21ccb0311da0b44478443789321c6a219c32306420c0a218cf9d1f590ebe1d78df2885f0ebc6f8441f875e37ba20ec3af1bd9102e1d78dea86df0dbc683440986de34121f9c36f1a050fc61b78d0087df0dbc67f437386e633e21f6c37319ed0fae1b98cf487d30dcc67943e786e633c21bbc37719b50f961bb8cd887c70ddc66b43e186ee33521efc37719a50f760058cca87b7) (ReplayFast.packedGroup 6 0x2bd4279810f024214644ac854d12f62bec28d8af91616061c57a84f3021e048428c89590a420a8c152828712f615743568309041e14fa090caf512b21692088cd431ab102860138025006a0064054811700762be4024803d0072000c0148319024228dc5848415082e2c1c21e8a3d01422bfc55381110d1227cc4fd881f055e1402088c02900762be40908b070632009c0128003007200f40248019015200d408b80a115fe2a9c57d8b09146e105c2208a3d082a10f40888267160e08841078591062e114c5c088190956221a133c02501522c1c01380350032152408b41118632009c0128029000600e401e8049007600640548035022e04840508afb15f213ac14e811081432be45838af512b2136c050860b0a91028657a895915f6136c3178a2b146a2c2451b8415087a2c1c20b8a3d087e18cc31a826701422c1c57d88190aae27f40be8a0f03b62c5c14989830aaa2c02050c31709ca10d4285829312ee2c0457a895909d22c2451b8417087e2c1c51e8415087a028414289fd103e143c113450b83b605f428589830af9136e57a84e50b7e17f2133c6330c6a15ea090c049007600d4013802500722bd401e8019063200a405481210ab22bfc08b84db0b2e099a26dc03d004e00a401c80a9009200ec01a802500320c64090855915fe045c57c84eb0fb20442133caff15f62be42af87b70f8a2c0413382990fb2136a2afcaff160e2a9c344854d05461d14382859c8ab3045c57a8af909ca2c1c15182870a3225642748afb0a420a944bb85bf1082218c28385590bfa224410786330c161154184846f0d5a2c24580829308ea123421a850b15fa0d1c2384559960e15264bd85308243009c0128035003202a408b803900762be401e80030241137e583868b0b39136e2f485e70ab205ce5c0862a82232bfc0138025006a0064054811700060c642cb811082432bd44ac84e509d22c1c26d8aa502422e241108563122904864bd8548822f048457b40a9804e00e401d81170052006401a8049007a000c012831902e6137c57c8b0b030e2bd4279854d0a322bec4ac897d0a4202a4087851a81532be42798af70afe048c1548b0115f20a1c35682a30a322bfc5838ab3104a157c4fb86fd0151158e2b18316854b2c1c2928801147a0a9228dcaff0b2e2c1c28d8ab3091a1f643a144df95ea2be4279895915fe2be4585818709bd169657a88410b7e218c2fe862f08a515be48a8b8b1225137e5838ab312fa148441285a309be24342c78595062e0c242b788070d1627d45828a3d06c5137e57a84db09be17e22d1c7fb062e163c485459f8b8a252a152c363160905de4ac8176822f05cc57f803b15f200a457d8117145e28dc5848b05082a105c5838443054a1a2425b42a595f600ec57c8117161200a451b8417088610540b98aff00060a92280c5010b3e2e1c3a24591960e162c2c8831708a6206444584ab93e620fc25544f987fe2c52152cb07154e10f4412897d13fa0a94260411782e6012401d8035004e009401c803d00322bec0018319022e2c0427c857e8b3f2bfc5838aa70d121d043a48591055e1672209c41315e916765838aa708aa166e4fb8bb313f513e657c8af509f21ef457e44f995fe165c5548afb0b3614642a684f90e8a0a7438382628b3726042cc454d8a9a2be22cccaff0b2e0dac3ec8aff15520b0c488890b062e207412885010e8d15fe57b82990245045e0b98aff0dfe00e457a803b15f21edc024803d00060094554857f130216f43e685970abe1d040be81db022e189c3178317058515fe0b98aff0dfe00e457a803b15f21edc57d8019006a00940138af702460aa414c82268abf2bfc57c85190a9a1d22284c6750cd50d8e1b18b088827182430a85fc86c7104c5b584168683104c5844335960e2a9422a89f685b73d5419a8f56855b25641a0426596aa0992152c91504b708dc16d4173803200ec01c8035009200f40148025004e0c642af8afb06ca2be457a800304b62bd457d8b070afe2bd457c8afb06ca13945838981000616f40b98b4d05260a940eb8509147a0c4c35682ad0442083c22a8309107e207c440888b0c12114c2b2885706c50ab64c08b07098105ce57a8af915f60d942728b071302076c23a848d02fa05cc18989590aca090405082ad104a135a2bfcb010526076c246817d15fa15b425e425b9616061c4ac8af515f22bec2728981160e15fc5a6829303ae2c0451e83130aca096c29f457f960e2c2c57a8af909ca260423a84fb091a0c4c2b2825b0a7d157e013803915ea00ec57c84e5004a00d400c803d15f60d9457a895909d11576580829309f5156e57d855b169a075c2208b088ab7150c584425b904a096a29fcb070a422be4412853f050e0d8c356855c8a7f2c1c26d84a089e321044a544e79e4a3c9c50a8a17062d13064128aa5121502865838a2b146a28dc5848415086a2674050436b8a7e2c221b2caf705570a84091425b8c12135a108c12315ed081618b880511e9047657b8b370239061e2788b08813b02742cc8af6822739ec748411192da139a054c2bb0611028e774832d1dd500767bb811280332c241558b0b00722bd400c84d1099e2c044ac85cb108225b44a34019804a00a400d8afb05562c2c01d8af900722bd401a8049007a009c001831909e20dac051859900322bd44ac884112ee))) (q (q (ReplayFast.packedGroup 6 0x7060e08af88c0f0bd417b83028933209424c460595f605d41d0460392862ee44a443919612106c20c8ad30721180657d817103be076a2ffc977108222221c4c3890605047e08f8af68b87170c61043d787ae32b2053c0a71ee117de0538f6e8beb0f5c657437d86fa31322d3c5a718b917c657e87530e3d17b66c787571b2117a657e87510cf21c8a2f3cafd15fe1d44391826f0e91179657e8b17053e1d5438f45cd9d52247475545c792e22bda2c8c9590152251442383088a7b21344a2451f800a0c421eecdcd052e372a1eccd9d1b3e363c6c88d8316b635ea1e9ce57112e39621ccc74115fd0e4e2ec879c872321344a14379947a2c1a1bbc07f07410196032853d15ed0aa62298591062d07660ec8afa853f29e453b8b16852f0a5c14f82a915f50a7e3ea8af6852f2c0414b829f15fe1f6457b43738406080418143718b2e18821b7c34d123a2c0a07cc3190a3d03d657e872317321c7a06bcaff0d121d443a2400b86e2171c1b7837306fe33ac1bb83d907a6002c1bc83910726332c65c8ccd18ee0e6407a8c7918ee32ec65c8c491896035c2f28af481eb314463280f918f231dc65d8cb918b2316c07a860715ed03e66398c6118e2321c64d80f919610f4e1e98c8107ba041c64b43d987ba041c1ec8c9b1966002c66645c79a12344a1b8cd271a4a171c68a83711a2d171e1bf8ce707da10241f2cd091a210dfe1f285c707ae32cc1bf83d91939171e66483d7195a328c6528cc719762d1c65c43d786fe326464b839907030dd463e437f86ea0f4c641437587ae171c2e6837f0702170c1ba45cd86fa313a2e3c5a718bd170e2e18af7183a14f460f45c3983a019460f45bb9bb2001c6ed45b99c26001470a45b79c42213471145b59dbe25cc76e4497892e2c147a18a311e81125e7a084291e85029e0538f6d0a7e3daa053cb05014e3db424b8f6a814f029c58545b39f1a0d1c7c743db9f2a00247cb43d987a6321c1ed85a70722318a1e9c3d90b660df41e945b38b4e31821becc4915fa312c1be84af15e916c670288271c0d08d611a8afe8b5f0c2442489428b5b2bf453e85ab8cfe1c6a2d4cafb03c6015c23a45a798b2027462d45a5997232ec328864b062d149e7288e651cce395c72c8e4b16ca390a0eac84712b2149c43041d195f6074404381d48a4314bc4ac85208b330c7c1884591900a21a22bec7530ea2114a2bdc8a1162d15a6440888b0a72156c18b889b162d156e44c855a8acb1c8457e45638cfe1c822afca1513f90fe679283f91e4d156e44f83168ab305f404e873f0469155e58289bd175e26fa2a4c5450ece13b22a2c76b0ede114a11fc23f15fd125e24b853f1609121e2438b0a8a831b1c57c453f951e2bf228dcaf70c4a089428bc631062d145641289148a17180457a406580ca2bea280cb05084e0e1c1d944f3819603341814163873e0e741814161800a058c0b082f2844b2bdc31282250c4113ae4dc8b0484b7245412d890a89d319343278b1689cb281c5018a01140a0c5c3238649162d136e7928a091e4d13464a58b9512990b3624f82cd136a0ed2214c42916110be617c841889832c2420d8b63082912ae58082990949111e4b48975162d110e0918317000a111221ecacd0bbe250a209c43d06810dae581835109360b3419c40a19cfe2384740403b8ca6195458b40398db61b5c58b40358db21b7c58b402796021ab4384879e80372a9458340198072028400d80191616104c584401995ee006c58580a100762be401c8af5006a0094013831915f600641b2857f022e048c57f8b010fa21edc5848b0109a225642e589730f460dac4a3441395ea13444ac85bf12ee21044a3436b8dfa1bec14ec845061102a6422894480372c2400d80a100722bd428a8b010b7a2b444ac83c8814f3dac7b6854115022c0a01ec75f0eb22c5a00dc027004a00d400d8019022d006e050803915ea2c2400d8981014e0094024803915ea00ec57c801b16021edc2de80a115a2089c57f80a9130200f418c8afb1612156c5838825054a135c209829d0c2e0daa209c82509ae2bd458085bd0f6e1e8c28784c1107e104c42b888a844f2c043e686ff0f45006e0138025006a00e457a803b15f2006c57d8af702460d942bf82a915fe2c0437f87b7044d061e3db879e821f24b44938316815302a4050803b15f200e457a810f0f6e145c580410f8152043c050803915ea012401d8025007a061c1518519160e2c2415288250a9d061e57f81870a2e2c02053c959014d0a9657d848d0886099e5a681d6821f00e457a80a100762be4024803d0006009418c810f0f6e145c580410f93022be40878598830f16f456887cd0dfe145c3d141218ec22c5a087cafb13022bd45838517160216f42ad8ad1021e159431783170a8a206428787a3053a183424684d6821f2bd458085bd160e2bec4ae8963021e143c3d1879f053a1f243e986ad03b61234184817d02420c5c3178569088d048658388190a9e282c5078b16821f2bd42de8b070a8a2bd43178981088e088426040a9804e009401a803b00722bd400d8afb15ee048c57c83650afe0aa457f8b010f6e1bfc11340a1960e2bec0138029007200f401d8af9004a00d400c80a9022e0284585810f15ea13cc0c389590092000c18c897b024214642a68267147a12340eb8b4d0a35099e57c8b0b030e) (ReplayFast.packedGroup 6 0x1b2c73a43e987ba16ec72f43dd87a216e472443d18b620f441f483dd1bf916c62d88e3487a316841e886c91b8516862c186c71b59160e26f86c51b2d137e26c86c31b01136626c86bf1ad5136624b86b91ab5125e1f786831a890fbe1ef83ef1a610e5618d801108660e521efc2db07be3472234c7bb000e11a21b3c97d06cd112e0c7818b09bd0f9e3ed85a086db2ae42c140ab86da02aa026c36d009905ae225816a85fb112c17e435789b20d5a0b3c4d902cd0dd61ba86f6872f0dd465483970b66330216dc37507ce125c65540a785b6029a370c2db0dc1170e2e186e08e6b3c8c79947339e423cca398cf231e611cbe7908f308e5b3bfc788472b9dfe3c3a394cecd085d1c967538ebc8e473a9475e47219d4e3aea38fcea51d751c7673d8e928e37394c73447199caa39a2387ce551cd51c361f98e3e875f36dc1d7470b9b720eba383cd8d1b411c166c58da08e0336346d146fd9ac235d2005c00b1aa11be60058d4e8def32a41f343758dee0dd463f46f798f632521edcf8507b510267c183da87db3e147c443e59f063e221a7c34f1a710f3e1a78d3680170d3c0058d3a86ff0f3c68f434f8dee0f9420483ed069e0dfc67446f7879e348a371c3cf1a410f6e7c383da82db3de40b640a79ed2029a370cf67014d17de7b285f68db73d8c2fb42db9e7e0b6a2e1cf3d05b516d679c85c28b4f3cdc2d3442f9db610ba20fced9083d028e76b80a30b6a3b8a051c0a31ddd1b5e74b86d39d061b3673886cb9cb616ee72285b98b6238c21f9ce0307e50fc670083f087d737fc1f545b79bf60fa22d8c3dd0b6e16e46fc85b11c1116e62dc8e168b6f16dc71243af9b920eba1f0cdc707c10f566e283d4881737041e843dd8d92102c2dd8dbf07ba373a2ddc5bb1bb91b266d486c79b261b166be86c39ace1afe6ab86b99a821a0e69683ef87be34621f3ccbf072d0f7e2d9868307de0f9c6708cbd07bd1a0e6848d0a8b67329c24bcc7b19210df6607837c886330341be43db88620f6c2d98f9287b70f6c7cd44318862125c2d98f90892f0f6c7cc42db85b63d4c24b8f4885b70b6c7ae45c38b863d4424b8f468b870b6c7ad45a78b4e3d3c24b8f448b4f0b6c7ac442f885e16d4773442f81463bca20fc41f0b6a3b9220fc0a31de1107620e85b51dc110760518eec87e70fcc20e85b11c2110762dc8e1e87e716dc71643f187e20fcc2d88e0e87e716e470e43f18b6e38aa1f5c3eb07e216c470643f18b72386a1f5c5b71c510fa61f483eb0b62382a1f5c5b91c310fa62db8e26875f0ebc1f483dd1bad0fa62dd8de487c310bc1f083dd1ba90f862dd8de287ab107c1ea83dd1ba50f562dd8de087a310741e883dd1ba10f462dd8dde879f0f3c1f9834f19ca0faa1e7cd091a1d0e5e1cb83f107d20f8467143979a1234321bec3d50b4e0df41e88397079e170a2d1c68315f90e2e583838b13222c122bdcf4b06f23d322b4c74f0ea61d543a8856910320c5c29c88850ab615ea221c59715ee02742c7844285730ae42d14467800e1eac2334151863a05d40a8455f960e20642af45098002212440f87f881130c6c061809b011113a618e850889cb280450184e909c9140e00085028aab00242aa43bf800a0efa091caf7009600cc09146b795fa1c8c5c28720823b047408b44dd89ba2c12060c31f018112262448b0a89031204585448b89162c2a359c74915fd1aae3a28afe8d531c7c57e46a78e3a2bf2352c72315f91a8e3a38afe8d431d0c57f469f800e1f9a34ec6cd15f10cee19d8b028d3700043fc469993762c1234bc9f5160d1a564fe8b068d2727dc5834337866e2b02348c00510791a3e4f98b068d1b27ec58344e3868e138a077c0ef15e917ee2fd8af48bf317e457a45fd8bfa2bd2342c7a3160119be3cf8b008cd723bc581446f92ea11ba1e6c09d07990b1600082c48cd323c45814667865a26221d9c3b31609199618e815086730ce4581433d867a2c0a19fc33f16050d0e1a18b028cc70c94355466186360222074c0e915e903ce0798af481db03b457a40f181e22bd201bc319006d075e0eb8afa85e7001417943bb87762c121dbc3b716090ed61da8b0487730ee458241c383862be203bc00300ed07160e28af8838f071c57c441b88362c2220ac4151611106620c8b08882f105c584465f863a19aa11cc23915fd08ee11d8afe847b08f457f465d937a2c1232dc9bf160919563648af88ca71b0c57c464f8d962be2326c6c515f1192e4e08b048c930d1c56c464794d62c2a320c00915bd18fe5338b0a8c571e9458046298e362bf2313c9b7160918965388b0a8c4729b4585462194d22c2a08dc11b15ed046608c8af68907120c585426984d22c02252c4a5160118563138af68acf0c6c2b346138c562bda308c62115ed18363148af68c17188c57b45f58f4e2c0229ac62515ed0f8e3d08b0087031e745804045808a14d457c434f87c60d3c6618cc5197632e408385f5069e330c0838cb91976331431b8af7194a32a4649838118ee035463c45f595ea04bc57b8ca31952324c1c083d798ee177463c434f8bea0f5c6528ca3069e0f5c651860d0bea182c1c08c9518f60f542d3837d07a20e5c2e183cf181a2cac607460d87ae328c2fa8af5191e324c3058380869f3234649834f0701182e63b80c918f11826754810f1d55009e58087b7004d)) (q (ReplayFast.packedGroup 6 0xf42361c3ab06fa1b0a26fc3ab06fa137a1f4c37d0756200c1f48e728b770df41d585ba8b430eac1be85a091e70df41d585831b55125e1d5837d092d0fbe1d5837d07dd0b6e1d5837d05b5041e1d5837d020d13661d5837d09b2361237ec00b0df9170e2bd85c2814f15ec05346e18af61b822dac57b0b691cb6218872c8e5710c4395441f900a107a217c8051d9e10ba478c4311df520362188efc8aa720342a98b0291df174c4a141c1838201240e348ed87b2358c6b6476d8ee21db418b48eb95fa1b94471c75301e9238651e834091bb03c459480ee8cd7207c41746698cd62eac33448db961211041a044af895e2bf246ccb0b0dfe2aa431f48d78dfe2bfa31bccbb0c6e32e246acb01052609a2469cf2d1e5e136c78a8f1891a31ef432648cf86fa0eac6958496919b2c04139826a919725b44a748c98dd61bcc57f81fb118f0a4c13548c59c9638bc71b48c39a7a20f436c8af8918315ec78f88790e6a1b842da88bf82da1b6c00e88bc91771a845cf839890d720fc42183088ddb1bb457e46f98f5e2bf2005c3ab0df221ac69488131176002a435c3cf0015204e41e8d1488632c2477a838b1ded0eae66e843119ba337c40983ab15f9204e0af8af888632c142d18cde86fb0df44358af50a6610c2401c80310262c0a402ced31da220144b28af4917b3e2c1ed48bb86fe0d3a45ccb01018e0a64414405580aa006401b481586b20d6c58a44ab9602031c25547fb8ff6205434d48b7997604bc65c47c5900213aa16ac5d30bae0c22168c7c515fd017e02f88b4857f0b4415f891485830b541608914916b00fc01b47b792b6252a3bdc6150392184216ccb05062e1dec40382d910d118d657a86310a561edc5c185fc8c6718cc31a8b168f6f1edc57a48b191622e0c3b948b395ee0c5c29c851a80a7006402980368ee72bf43a8877291632bf43a8867d0ac910a6518842916090b3e43182cf10c122be3e184be851b18a414686a8831304541a98310809b01340c446398c7618e458b48ad960209cc25f48ab961222a621384149143114c18b880710d11fce3f9886890572254415489f88422c5244dcb010526098a3f1c90b0fc6245411b83169133165c48548859e3e1cd43ed88799e5e3c4c78c48779a7a07c469f487582fa1aca436cd2b0b71126e24d84b88d4f2bf43a9857506e90e5e24e84e286eb2bf43538b970d51041e1ba8107072d1fbe13987ef15f921ae218804506f9217e71b8e4a90a334f436a8d3e907b34f40f38d3e8ffb1ff457f483b95f219e436a864e90733c1c78c483787ca102241acd651ad920ce0948af690630a6425f42818d460a041cc482f8ffe1a6a416c1f503ee0c0a415c52d146e1f42414cb0104e612fa411cafd0ea2050a40bce811d11204e6fa85531bed203e22280f0900b3b443a18ed2900737d44068df68ffb163c48882510d451fe648a823712151fde6c7876d1b211fd613b8271162919b6336865e8fd71d3c3f547f396fe219a3f8c67d140e189a360caff0ea21b023f7c67f15f1158e1398af904f2158c57e414395fa09e413985650cf22be209eccbb197204f40a18310851f0a3c2b247ed95ee0a6408c47eb8eaa2c5a330cea11d6d022e04586608fd33adc76447e78b2a0c223f2cb010532098a16fc2df05891f8e40b891505aa222a09dc13b16291f862298317102e222a0e9c64d03a6193a3efcf1d1e591f761b783108fb7170c2da816d0db60f9400e840889572c0413984aa8fb31d4c18b47d79ada360a3eac6dd0ca51f464318bab10c9138657b859712220b0c27086148f8b1d4c2c786a28f7f112418b88171229142e57a852b10c61e741048b830a15148e29180f88873184c5c4853483e7202c43081f310d108165818439089215d410247b78a5618c428547a79612109c26047a595ee18bc2c686148f3f1e7c58447a38a5e28bc43047a18b26159a3cfc4410681127e548849f16051e7610481f30bf9090e31482430ac91e6e57a862f0ae611323c8cb050ec61dea2c5c58b15fd086e10d821f07411d7e1bc8441110108ee11c8b4d04751b0634486b2828f114c3af86c0828b051c0a28b1487030e045ce86848b37166c58347898d5e1ab418447818a5203e2274c6ad09d11df618b84531032222a3bdcb050c96196c403867d062d0b4e32d82d309d51de64a889570b011dce33e86a687972c0c04883ca8edf26344c783088ed7200434d458b8b161d4c3b4c54b17361a8a1c4c98d07111d9e024804b01e11d960fa81508ec728145038316812302441bdc37b15e91d8614b82930d09099e57d826708e90e264018508870f0e1c1c4475d960e2a9c57f475983fe07f4181474b8f921eac342474982ea19923a3c1df03c60c4229fc29304e609b224fc53f093e2c123a2c5d10acd1d0e1ae896116051d064c9899506111ce63758afc8d8313b43ac84528d7b264c40e869a88e31b0435e862a868f255c1a387bf08e11cde57a80f3166603b237bcf051e2d107677c8ed508391b5e7578ec08da73a1474f46cd9d0a3a62365ce5d1ce50f461e88e468d9338cc72345b79c663932205c40b0b6d1b1e6ca8daa8d8b36546d846c389b235fa35fcd691afd1ae66b48d84892f125c6ac43df87be34d2341cd1b1a6916ee1ef8d2e8b73346c69745b38b661b5c75845b38b621b4c74d45b18b621b3474345b187d2) (ReplayFast.packedGroup 6 0x2c04569896d0c05052e410869a81230c74184884515f610d4583881f08aa08e433587db07760cec1d9811502a604d403f80af162a0c440f680908293035c18b409195f6015c14881da810f29f45394059878a25b442585ae8097043c01984cf16022b4c26284c908be11cc23c84770096106457e8af9010e213458086f30f5e024403f884d078a2c0457c87af0de6021c426831d0b96178c2ec85e10bbe2bdc18480ed02920c4446b815900b20cbc3ae88050775024633289370abe052c0488af700060ecc197850308b604a41e285e30bc2177c0ac80f100620c74184847504ce0a5c1688b070d8211540d3423993260cc20e0caff047a2cdc11c41a78ff60c5a0a4c0fb022a168c1dd8b0714fa2462076cafb03ae2cb40ec408796020524332892680971064426808715fa2c040258b010de601fc0d385110f8a0e02025c45b0a062c043d786f30cca02440a483b302960cbc3da838110220a5c0254087960203b42e585e30bb22bd457b8afd0a221994048808707660ee4594832f01f6025440740ed909a2c044a2895b12a6256419d8af501f603b45808afd0de61994048808703820ee45948095127a0c4249bcb010bb220423e2c29703b11ed62f1828b11b9144637985e10bbe055c5828a7d0e822464583445b8b960eb64ac8944866321143b5408780fe021a0e0c07f16022bf43d787b5010f07040e380870295043e01984cf16022b4c22f847308f211dc2038331021e2be43e2831d0cca2bf458089370bbe178434083ad160a28cc53e8510875b0eb45838aa508aa29cc22d895b09fd24de3798afc924f055457e8b05160e1bcc53e84b291af012401881d690672c0414b82a111ae0e02198cafd021e2be40a4814b066212d427f451592da1452408c22715fe054457d47c592da180a3aec821160d144658283090e821f12281cb010f5e1bcc57a84c30b9625642b6866f01521e2225ac95b12a60cea198c07f0aa60cbc25a8b010de60c74583833115f60a5c3e68af700ae11d40ac896d0c050cc61988380896b2bfc0a88afa866317842ef815b8612115441088450d3505662e585e30ecd052e03f831101f6045404883b4829305bc57d410f884e2c1457e809081db2bf43798502816f01fc0a8875c812329f458086f30abe29cc4c58b06809716a457b4033899e2c0456980330096109c5828b01126e2bf453e88110abe29ca025c033099e2c04569845f08e611e45808af90df20ccc0488429126e012c4b68b011082000c18e8603087a13442f083090abe207405b891514ae0a3408740b795fa2be440e869b122a2174288810e809716b402585ad160a2bf40aa8681062218a4583834d14a225b428a404b8cca0ed408a804a81571e24315404b812a0c42021c5d915ed00ce1998091099e2c04569845f08e624dc41984cf16022b4c19884c50992117c2398033099e2c04569893706620ccc04884c50992117c239884d08222bf449c8af5078a178c2ec85e10bbe2bdc09480ed124e16b458283b3077601fc0ab8059009200c40eb403380661be457c8afd0f622bd4020891d009603b4064896d0c0500ce5808937066602440198159076616b40e080ab0086037c25a40ab838a078c57d4033960224dc199809115f216b458283b302b601fc3148a5714a20524019804b05160bea019c33315f2052404885ad07662c140ad807f07762c040a585e3127e02441998af90b5a0ecc582815b0d4a01fc1dd8003002202dc57b80330156075a49fc5cb0e6e1a9457c800316020124018841903b602ac14b8af70bb20e02419c93f160224dc199883315f924fe57c86f90b5a2c141d983bb02aa240a261caf50a5e130a419c503076629f4408855f14e520464c58b068abf2a94583450382ae2c1453e8b070967262c17ecaa514e50bee342829703b50a2e2e585d910662bd20a5c8410789052657d8057016e2bda09bc8110a0502de58085d912ee180a055c37915fa2bec0ed82970542179c57f855f0fb101660a98af515ee04a44268015001e004439b803301560a0c05b82890292016205bc84d002a003c1418b15051204dc02c40ab816e076202cc2fd00ee016417d403382a600cc0a580b9162a0a0c092828b023a045c05584b2924f2bf4199809115f205641d98a7d0e822464583415995fa05640ab892681db2bd43d787b515f20104076493d95f21a1457d829703c6071403f81d892732c042e58959128924de3798afc924f18a453e8b04923b1ebc3da81c28b4704541dd898b160d057e0af85a31609032606485dd15ed24665528a7292270f4c73047a18ba61e82484c6ed03f62bfa317caa70c7d145e3178516920f21044ac8946920b04ac0968b149207045418844ef96161254277450d96162a9c286435d86ba21042684901820e0b6c45b8ca291ff1754357853b0f0123f64bb85d9128523ee4ad897d129923e605c80b708e922163158b950be920163a0876a8fb7154c435869a8af715ec442437f875634ac57d8af91a2e20f41bf8d331a8d1ca62bd87da88632014394441d8862201420e45a78af6169a051c80501451b8e1d586e28817200c20543eb90060faa2c1c3ab06fa160c6d843f190060fc2386c8030e190f3e1d583ce91eb0eac1bf43df86fa0eac1ef434f87560d3a2d8c37d10060eac2d88e9887bb0eac401837d07b90f461be83ab1006)))) (q (q (q (ReplayFast.packedGroup 6 0x17c4490434382ae0eca03cc33b00f20d0a1eac9cf07a90ebe4e787011b120ebc6ce870d1b661c6c1f081130dda1c7c72789891cca1cbc73c89c10e51102e4e7840a9467273c1f0470b939e1c2a518c9cf075d0f764e783dc87a3273c1e843e9939e0fa2513caa90dd618fa512c67d0a2d288e7898b0707e63c742bd87351e0e1ca478184db1e592886580829304c5287624884931385286e3f28afa9433124c2714a139602133c46a4a0b95ea010439b422f884e1062114c22f04520e82033c06700d608d2156c977055927f65858a7f0c8d27ee57b80630fd927e65858acd0c7d1ea62de87b10f5120d66ce83d90bda20d2154c453055214b43e8438b87162c223b6c76d15f9235658088d5167a226a4fbcd3d0dba34fa4fac7f715f9228e72b88a31cb127ce6cd8d630d7d27c6583868f178e1a5a4f7c953108213424f6c971108d27ae4e78f13160e1ae46cc8daf07aa38dc7258e611cee3a2474e8eb301460fcc78e87350d7e1b1c20586c90d961b3436b8f091e323cbc2da80a702da20dc00e85f70b4e1bde7948f2b09b63c0c37b49e985aa24da49fcf251e4e285c49f484785aa0c24423894a93cb1a745bf864e82bf057c57e47b992a627623d6c7ad0f722c5a4f1cacd031606142f0805893c3001418b49df815e0eea4eec5930c21143e566850f0965043e566810e92732b3449c49d992da13c24ebc099130127562eb8706939f36f413f8dba869f0d3c6958d32927f3c940258f268c872c1433f880b0c4f189c5e384ea840f081c18b463d8c7a190c18b46f58b2e24fa34cc8110729196e5828699175a196a2eac6f515f917462e885d50611270e0f281e116290dd657e8a7f0dd60dd21c6c373071a19924e0ce8d1e5a3a8478e8eb7133e1eca4dfcd170d062be46a38d49107a34a42dc42659602099425f49bd955e1902490c28d062d231e57f8aa70dd61b043ec86b2901b0a5c14986a28a3b248428e470792e2250a380c7070e02363c6c88d871af62d6c6bc43ad84c609a41d647c3960a29f427545fb95fa29f412142418bfa09042fd472d918e2c02395caf719460f5c083443188621cb2217c42f0e590fae217872a87ab0f541f543cf879e352a1a7c34f1a991cb6406872c87e7203478643f187e2200c1f98e408f830fc471e46ed87e238ea20fcecb083d170606485c115ed177606485dd15ed09fe3768afd0f8609fc57a46ed95f21f0457e45db8192176c57b462f95ea04a440880f08a4b2c2c376862e85770aec40f852517361a524ddc5710f4123de4af88f6910b22145804833853220ca05bc081016d261e5528b0680bf031402f427984e609e43f7864c916322c457e48af8f6222ba3a5c74b16011d1637885710e890e5600683948dd301744c3404b8806012a134c269160119a63348b028b0f1ba42b585870acd0e061c08b0093731bbc33986ad0cbd26de37885850ad61d12461c8c31a7d1a0e37186829367188c4d8c4d51611047e57b8099023d22ee45d8afe8c4b2a9431249af94fe188a4d6caa90c4526a6566815891ef15dc47b49a78a56219a4d2c163058923de4058a8d11ed268e4128b06934321344a9894a8b9f2a9422b40cf9296134425f85cf019e2bd24cfcec9083d26760308036932f19dc32f423f95fe0a4c0ba823e93272c1c502881b0d250e361c6838f0605035606880d30605032606480d515e9264657b811f165a045a4c4c4310e55261e06288b4930b136c58348d391a61734581498195ee047c597821091e33acc051c8f11d8a028a4bac9530a7925ce69e80351a7d08ee11d8afe91a73aa41a98eaa8263008c0108cbb197204f40988af50c6e2bda45ecb051e023c1c78f87350b8605b445e801d0db6234c2da496f92da180a1f1c3e3174a19ba3f4c7e9083d25a672b8b651cb11b5e36b841c92cf116c14ec847053925960318afa8c93192457d44d389a62b4c580449f893e2bf21d6c3ad15e924f62e2856d0dd224f246ec8dd15e9258e57f8d790bda25866c18d9891a32be429788d092032bd4647890092bb3cb42da43ad8b9e0eb24aac3c5171e12ea4a7c455160d25064a68b8f128524fe57f877b0502138249ec5950acd24e62ec8936913f109444f43d99b3e0f646bc8d8284d309a459e826283f707e40fd863e926f25c4301492792fa180a48cc0d3006d235e57a89590a5e17f227ccf251e4e0fe427c46819b1e1db46c842fd88aa0bf20afc15f0d022be2408c0c3018a0c0a025c401160e0c4450a804a901f3adc402cf2d1d923c7420f87b3901a3c2a324c4410741157e3d98a2d0c9100ce01984cf16022b4c2af47fb8bc2177c18447c596060b2c288411b82322cec08d47b5813a242a335c95b12a60cfa0d3cb010bc2069a2afcb010abe17842ef8455160d157e4b686028a0725b4485403388ee00cc2678b01063a140c2f085df0612117c2af85a28bc72aa453945a39092207434d455f8bc20c742ef83090b962bd42a987ff0a21140e4b685028a232c0c1a18b330679140e2678b0115a6180a0c3cb010f12061a0d3c18d030a069c58044af8f9a0e62239c95b12890dee257837a834f1ebc3c4866e82b31bcc53f8a72821f1bfc5538a728067133c580803315a62c0c4a984fe812329fc314404b80060c5a019c4cf098a132422f847308ee00cc087804b02b22c042f085df0bb22bdc0484159899e) (ReplayFast.packedGroup 6 0x2acc41289f094db3a8c75b470b8b6e0f4c56a438d802a00441c646998022004c34c43f18e160fc2518ca3107e11c36385870c87db28c4386416d82da0fb21f2c16d07c91c76536871c94e329b47474a6f94da3a321e7c3cf14e10d3e1a78a70946736d45194a5d9a9229ba521cae9161528f656c8b0087270e4c58048ff83f2290a421ca3d16151f6e1c584d5083516f60c881930fb50aee15d8b06850709fc14145458b7a2c021c7c38f0a891b9e4c786e6816f210c47f4083810602da37dc6fb131e1a2c274416582be05922d3c07d14b90106020812903c6015c03b440b8b4e102a586c3fb07fa111235bcaf7120a1adc58a48c1914e22943f5468d8d1612ba09eccbb1972230409e44af95fe165c2574253960a2c3458383170ec60f04129868c961b2c1c50386870d192bce16b82c495e311141de4aeb95d6028a2accb070d1a1a5455a855891e723cc2054ac195823c92506ca0d1e4d2a7e4c48eb7153d2bbe6d28aa095db3664362472b8e562422575ceb30b073a5474e43d58b060f5255dcea115752ba624a84330915184e3b186948a3706e4184451795ee145c309851a95cf1c7c75089891d6e2b964cf88f79e262c1c5828f0109b61f7a224c44911ed1bde08886b88b4f358c47942b38b6a169c37b401d8b6a00720e3c2b3162d07160e38b2903890dfe1bf8a6e937f26fc5374a7b9cc629ea2dec5bd0f9a2b62571c2970c551cae5258d988bef1cac16d88b91919007605385a702da17dc1f6801d07b52b8658283bb16920ed256fc29904d92a5e04783109523162c3608316915f0a5c4574a4b8bda35ea363c6c7081516667928f2709ce100c20085989183001431e42459b1e36441228a4a848f363c6c88681048e091428f47359e3a230439a8f071e06136c54b43938f9a0e4a0e1c1e10385285e1f98f1c8d8f2adc36346e78dce2a4241bce571cb2228c41b404b942e012a564cd1715f22bec695883d1591244e4898a7a95bb392c56a43af82220eba56dcdb314652b6637287b10d092b5e6a38a6e95ab398453d4ad192a61fec1e443c387861d8a564c5b902210ebe6b783ae95832a547934abf8d12281c33e87510cc52af63928abb9d6e26244cf87de9557399438f8a6d13123a343978ea115552ae60888d6e956f044435f4ab18d12285c2cd4aaf814638dc7598e4b1d3a1fa67308a7b1d110df675087e906f929a66b78a689557203c3944a9d8f663d8454e4a699af2258c6c18a6895473c1c74e88f0954336bc1ea4a9f933e1cbc3d98a9d9e3a2a5e79685b5117d16862d0840a8fbf1cbc3d987df0e512a56200840306212a4e2958862838709ec0e14a918d16265a2e8c5d1061214ec07c46b785220ef22a2c1fd14b10a6e33c87af050e193c294829b0c6e1ada231c54508c51d1633c86b68d97164c3a246678d921b2a31dc63b0ccd19a648d86688237046c57b45ab95fa2a342d54a8f9b1e1d5c6c84285850a1a52441c29315fd1e7629c879d11052a2e14b823c950f2a6458b4a8392ee252a525c75706211bde05385f70ded25fe0ba83028c8325fc3204809960a202452546139712184a40ccb070ec61a542cd881915031a2418b4a6b8ec6166a527c6890b35288e18f831693d729ac18b47a580321e921e8c3d10d95221e4438b811115273e54688b0906f227418b480392da252a37bc16d003a20da36dcb071e263c6437b45b38db60072247cb0b091e128c244441d8b7e0f664b8894a87570f64511437d87b239bc4f540c99cde032452789cf083a200c1be83ab0b663b021d7ce6f07b20eba45ec3d9117915ee1ec857a91830f6446048cf949e0324467472987b21ca2365ce6f0d95160e0648a4f0b051c76737871c822739bc08943df81920f7a2d8ce6f0192293c4e785b087a3032452783d08d87032452786c289bf032452784de8b7703242dd45a18192293c2d048f38192293c47944978192293c24b43ef81920fba083c0c9020d0446527811089b3293c06484d88dfb293c37e400b949e002c6b08d7682db0f640b6401d87b2007253dce6f1ced29c65278d5e94df293c6ae4a6d9cde39e2535c8190efa2e04443417382e61852459c97b0a721f823ecc97b0a7622022a4c8250d29118e2a4846309d91e96028803689172c2c2458b5709050fa63a887d8876f055c332414f95ee16f44bd87a5116504ee1db813b0766053c1db43dd949e39bc06483dd0d9625a41f448bf87b21b8445f4007800e2c52534cd9b1aca1afa533ca4f019216ec0888813092d299635f86c58d8a0f52531c97713dd297e42088fc94bb045405a8310935f2c2c4d7496992d2390a1eccb071ee62ad47ba42af9b120f62147c2af051d1d5e3ab824715fd29660ab8748949f354c2ea8d5491db2bfc6bd8d8711d924867598920949b1ecc78e46579092212c184412f825e195a525cb05140a192a524c6c70815291e36686d6948b363c1228d9094870a5413980c7099e09b2520c5d517522c0426a88d493e7032457b8ca5116e0fba480c429082d0f5e184869a85b7032416d8900819331dc63c83d701922bda484cd6f1b0627ca2eac9090baa2c0251fc6ed1c9d28f624a838509de2d5c2454a379b4e1e546d246378dde1bc418442db85b6041c31b8ca4946b2c241c284cf0f4d1a362bc8bb50d19282e57a8129141527061ea8d991b5d24860518f0687c3)) (q (ReplayFast.packedGroup 6 0x1bcc2598b05084e2a9407e84451352057458183b90d320fdc1fe850e8a7b023434c80ff11b9143e06283028897181c2d5443d95ee2c043798af1052e0a8445d86a315fe1a2c38887fb0d0903f657b806308822c044cd899917a21fec4ba853d0c0e2c0c4ad808b011a1a643a388dd01fa11d2162c1df058910ee26784d315ea0d0e58085cb12b20f22162c17103b1022e04b808a85172c14213827b86862c120c4ca7d0e8229ca0bbc6f30f5e16b2075c43b0d31031657a80c5007e2c54482827a8053133c58089ef09a603ac426895515f62bd42698b71099e117c23b80eb109a05dc208840d16062c04379804b12da278c25d88fd06ba10f457b833b00f20dec04680330e8e0c0c30380ed005200b40be891d003611d41338951052e2bfc3fe85e70d66114c3a78b0712da209417e846f111628e414f417796021bcc4aa8af50a22045457084b3160d03ae5818afb099e2c04379804b08ee117c5b884d312da2c1c2598b05084e0ecc0ab80eb12da05da075caf506ba2dcc19d8af7011a2c3a025cb0709a62dc4267845f08ee2f2c57e850f160203ac4b6884d02ee2bd428886f316062a9441284b3078a0d743fc890b122a2c142808ae100f202740ae804b03120a2a075c4d316e2133c22f847717962bf42878b01058a209c3798b0312da2a94259890b0ff22b8404e80eb089601e44ad835d0a8e2bd2225cae10a0202bc582804b0622180c145c0010bba17643fd828b15ee112c57d805706ca2bfa5e8c441045d12ce53e84b28a1f133c57e8bcb1606134c4208b010a1e0f125e7c7cf08dd143e1648b0514fa00042f0850f160d2f360eb817d04ce2bfc3e688ba885b2bec220842c9797133c4f78b00803b3c4c7848f190db63cbc00e4b9784860a3c18b48c1959a2c2c2698acd09151aa657d844100c62e121cbc35b072d0aa642082a8874f2e5c45283a687c32bf435488c107c12e2e5c58afa96cb1b8c57d8d2b1a662d925e3cd6d11da362441a41eb83d62bea5e2c30905aa1e02395c2db0dc634cc56b8d6f09b21cac57e41c383862be245fc5b5117d2f0e2978a2f0d9d0f0e57b8763078614e429a49a7912a269a4f5c4df13d52f066bd88f2977f25ec2c68916838b071457c4bbd87160e143234bbb80ba0c0a5dbca810e992ed6165874697672bdc65288b70b751d6e3ad8146976338bc33348bf8dc222fc2d98ad307c91dae40f876a90ef34f469f8afb10ee2d6a5d7c09d0c3604625d5c085014a03b24fccb0b154a27e25d4c5d514421ce457f4ba792fa180a5d2c1f10a8110b60f1805b04cd0e5e2168396974325642e589d8973f0f244a68b9b90921fea321c64316092e5e3f588a7074d2e4e143831694971b9457f84c90952292a1fac3f507f624124efcaf7088a0c4404b8980812b02541da80a5010a07723f6c9df07650256059809503b905be3f6816e972320ec23a4b8f8d560b0c1f44b69852e2da201bc0c5006d2d760b88b5c96f72dec1d04641955a1902270c77b09c12e361cf8b4c9717270c0ec4b898e8e07722d5c05f060515c62b885aa970f1ebc33f864e8b8f018c2e34b85854218125c1c84d12a613425bfccbb0c8a32e2102ca7f04092dee0be89f0840f0b3c103429b85362bf25bcc0730621190e546864296ef1a2c4dc4643960a28bc3214b7594fe2d2a305c60d1722182a4d6cb0b0dfe26b25adc1eb06212a7e2968b5a83d307a458a438d9c6e149c7288a6f0e1e3a8438e8725153d05be571811882ab05540b7838c96e725c42ec860296df2bd42bb84c296db10a420c4b6b812a02cc0764b6982fa0e825b3c7af15f92d964368b6190262b5a5afcf350b692d760f581da96b700e42a046a18d421aac5d28afe8cf72c1433d8a070cb9280e2c9890a8283050403b4a01894e0c221e1ca0114060f0a5abc06500c61842275ca8d09d52d563d786370cdd2d464a9829d129525866b68961154121b6341886d14b90dc63e68370969f11540a54af195ee074457849d795ee049c4eb466d8d0e19b25a6c441068128365068f249643358c6b68b2115f92d2e3118bcb0c41047e57b8127023d2d263378b910c552d1e6cc8a32968b04a403b4545820e0b6c6528545191d15e634a8b9b0af11a3657f8ab30d192c6e3768b1a8ed31da457f4b438f8e1aca594c84115fe1b9459449f395ea323c4f94b419cca1c7259fca490bda2bf259ecafd0d8617b452448618852202c4304b3b870a1e9a59cc0c71159199e72183d30ccd0df672183d30e36393c732871d0e3e26241be4b379ada258a1edcb0b0dd627f20b6c16d07b52cd6032875e96670dcc56f4b2f88aa043a595c5dd12952aee38f8aba94971754379848086fb29bc1be49eb8d8a292c1ea466988a627aa2bac5750cd12ca64bb87cd0b161df6229877d0a721172593ceb3083d2b7e0638ade94331f04727408983fe02224dec27d143125e656589791379152e5c5854a964b1dbc1988308807732ec01d8cb895cb26245724ae7822629bc5734b238cee196a275c3090ede19dc2754a838b7e2a0a590c6b90e5519c6338865e88132c1c552854887cb0f94204427b84f61cda58fc963154118f665d863d19712b7e1398ade963b041c2dc4b1b9c9e2c667328a6e96273a543664b119976051465c4b0f8dd20c0a451cad514f6228c364868114912ba6717870a93df25b44f74ad9960e) (ReplayFast.packedGroup 6 0xcc23584c509920144049807b16e2117c01384cf1602022c57e801b15f20dec0bb809310821be437986a508d611e44be809700ca018c086823b0afa02e204bc4d312fa180c4208b7108be009c0248af50116133c5808afd00362be41bd81770de6021c58286f908ee13240bc81d10ff60a4404b881f160d025e34d85bd02d60b341d9812502a6227a03dcb6b076a0ee41668333059210a4210844f09720c0c482805d02f2025a028c4d316e2117c23b801b15f2012457a808b099e2c0437c8afd0de610f403d8027011a0dec0bb86a501de023c01984450622000c02b8179012e25f430187fb00020c0c02880b5076502e622e8b06816b154c2d14097877a04744198aff0ff604dc1f4408b899e2c044f7845f09a611dc0c384d308be11dc00d8af9012e101c57e84cf16021bcc0248af500f6210421480b50bbe1774077847916ce02e45828afb0592022c2a984cf1602006c57c8b2d02f2012c583408b8382015c02e817b0f121fec327831d0cbe0c0c0be808b02fe03b20e0c4070bba133c580845f00362be45b3847709a605e457887fb11f60cec2a9875d0d35061e19d895b09fd05fe0f5831082f720742de417996021ab432f8b691109025e22f84cf1602009c05c8b71076602d40bd847708be05e433580b5126a254c4ad84cf160211e400d8af9004e012457a8b6701722c145b883b305920b2c1dc85dd09a62bf437980ef15f611ac356865f110a05f414b809700ae169c0e08b77160d025e0ed80b30ece11141888211012e02aa0bdc7fb103a16f20bcc4d309fd02d626983c91772134c1e24093816a02c404982e1077105ae2a987ff0a2103be58085d90c06187c1c040b9899e2c042698afd130e0212057c4730675014600c8051081a00da043c37b0df218a2042c6f3010d01262678b0109a625640244027899e2c04269802715ea2564024c5cb0791009e26984cf1602009c2e589590791009e267801b15f2134c23c845f08ee0fdc1fe80af044e009c0428afd16021bcc15e807b0622000c2228033102205940b58289098a132457d818700ae0c6c34c808d01d6027404d80b9009205fc14180ef12b613fa05ccafb00ae204457e8af916021cdc317828306b205ec0bc829101721adc0ed88fb02fa26e414e417f95fe2bec0bd817f02f20a4435b81db12fa05f45c7418795f60c0c02e80190e6e23e4141407b85f614441a68b07154a145203ac0190c5d009e26984cf08be11dc00d8af907ee0ff40578227010a2c0457e87af0de6061c3ab807d00e201ec03a86a5067e009c57a895b16022bec1e485dd132225f41ae4187899e134c1a184d3099e11e4235801b15f22bf457d8b010de611dc22f808f12da0d7419f80730d3208ec0558aa9030d0d0e57a8b010b9625641e440279602172c013856d12cd0af626984cf08f211dc00d8af907ee0ff40578227010a2bf458082bd0b96177457a896d0686022c055434392da133c58082bd0b962bd42ee8407082202bc04284d315fa006c57c83fd07ee11dc22f847916e200cc1a183110f4a0c0c34c80eb013a242c4d140ab95ea023c01184cf16021bcc00d8af908ee117c235847909a60d7419f807300fa2bec11d80ab00490d0e37982fb0a2204541dd84b3160d0bee2a982cb06861f0a15ec96d09a6180a113cb0115fa1bcc2ec83810c3e180a057c4cf16022bdc2698b72810b006c57c84cf16022bf43d786f308d611e42698085015a089c2358b71010a02bc267801b15f22bf423c84d3015a2c043798afb160e008401980a50f5e069c1fb845f0382043c5bb8a7d057a101c5d542bd8776154c014804b06360af2113caf70bb20e041138a8a857b2eec17d40ab9552133c58089e312da0c7401983530ade244440e87e6804b2bd42228b0112da0d74408830301e203bc012801904fe0c44301807306a6177c108856f052e2074055418786a625b458085cb1282244448a82bd0b2a061a284c971094d10f61bd809181222bf21fec4cf13de2c021fbc4cf160227bc1fb83fd05922c1453e8afc87fb134c21d83f714b62944000801b15f211dc22f846b08f2133c58085df0ff61e2432f817d087a134c1fe443d86760dec37c88850d4a0a5c3938235013a25b44858825160d10ee42083c487ef133c58084d307ee29cc5528b0687fb256c27f43f78de62bf21a1ca2f1609006e00d8afc866b172c4ac83c885c3101c07640fd80ca2202025c5e10bbe00a622a83090a11006e07e80290aa6133c58086f3009611dc23c84d312da278c57d893915ee0d0c2e585dd0bbe2bd44f784ff1082255c4a88b0312b6006c582842705962c1c0ad82fd08aa0c741fb82e1160e20945528379097a222c34383fc85c303b4170817d00ba015c4dc8303038a022c21d42e1960e209455280ed08ea099c0be829715fe1acc19a84bd08de1d3c388871505c2179221dcbab06210ff63fc845287ef2bd40ef8747088a062604788dc8037177c379818900350d0e4b6860281fb2bec4b6843b0052133c025847708be11e426284c916e2134c1a18b070882154c58086f309662c1421380fd0bb20e4207ecaf701fa1bcc2598b05084e110418e860305f217842ef8b4f0ff503f640882f909a2256c4a98b03059603f429e844a81fb20440318b010de612cc5828aa5088203f41fb8a73013a10f4422814a87ef20444c8812d1602))) (q (q (ReplayFast.packedGroup 6 0x292433386d31d72267c3d9857b0c6a3c1a01ecb0915ee14ec4128aa506321f64446889310a6215c22985f1007a2c244128aa50bf6182c3d38285096d00f657c841315f62bdc580830d05ea183430f803d15fd104e1b184130cf518d6051862f96263ad2314caf715fe1a2401e462596122c0457d8a3906f225b455288e106c6104c582862515fe235403ec07d15f9189657b85970c220a5c3e58269162e175423e8a7508ad00f601e85970c221aac14b85d504d1187e580882d11a9183657d817d0d12220c1d0460b960a281c4ff826f0cb917ee1c5898b0f4e2c122a7c5fb15ed0a3e34485470a9e294c14745fd904a22042208afa8bf72efc2c6824d0c1917c6440844115f5179e57d8a210bcb2bf40c3c37911c20d8c209847d030e2c122dec47d0c7d16c635787808b5b17743c9826a8b57250c4a0894d0bba256c0c445a795f21e2432645a396120bdc46d4555947615522c2c2a100c607720c4caf5088a0624188455593061552144c28910d1057657c815d03be07122b3c56b0b0a159a2bac1fd03fe181a2b8cab5160d15860ce819b116e18f457b453393a2272c26b444d88a6117211bc24d046e1132024c09d009101f653e898b00f90f3e1e78d3d069e23d468b8d1516a634fa097caf7025e2bd2023caf50a66011a2a8c29d17890f564f58afc85370a6c57c40ff892e0f5207bc0f701fd125e24b872a804f125c013454b969a2c22177c2ef0eb5151e2b08b068a7b2f4458442c5858a2bea28dc98d0ed5022e4c6808a845f08bc584450f971a2c22240cb8515f511e65ae8afa82ab003c0aa437186e22bda23bc35b137911ce3f88b0488d715d458143979616154424040898646022213ec27d072d117e57f854b0d65116e14b8bae889b182c57b43e387c62c0221ecb491601017e17b805e83d707ac754443b8c4a2c2a20ac01f002e21da206ca490ccd10264db830880870a840218760880f13b4223845c87fb2c2c5a58b0687ef262c31243c996aa2c021dccab311310e56192860886872f2431f42fb8ef60c5a170caa512290b363c48b5484b3096428d42bd8aa60cea0f5ceab11a61f72088cc8f15ea328c57b8111119e34f469f885103d604f211dcafd14fa22c2082c23b15f9040657c867311a103fe0938101020a040c07f80aa85132df4432428386221d1c0f88382847715cc2f8423983c62e92085c7b10bfa113429585730ec5042625781090216089e0be83a083832c2c56689ad179223620c3ca7d0c8d05fe580837301aa1f920bdc9a506050226046808882f31fbc2fd417792da2a9441287f882d71f3451d897882972b4c580413795fe1fac3728768821b3a8c39289890e5e170c0b685b30b6a03be7968f1d0f66267c075c5831d7103262b88afc817310a420a40b5893e29f424540af84220ef404e897d1552242a055c1d108ea048c1884097924624ac58b4093831a06140c589ec811720040a5408395ea256431a407d8baa07e422b405196161bac55384568037133c580801b12722bda019c5b10dae03242e68e808037006c57d40278e562a8200dc4cf1602006c4f78b02804b25b42b7401b89a6006c4b6860280372bf42678b01004a172c57a84790bba0e5404e80eb0bc20c6c00d8af9004e178422a8b06804f0144339830912da129c583402580362be42678b0109a60094019807d024e022c2f085cb0bba17642ef808315fa0c742678b010ff6024c0af802713322c1a049c4cf1602177c2f0847916e2054457f8b0708aa2cbc38b805081072bf437987af0106057c0138a570c51020e2678b010de600cc010801508f22dc40a8866515fe2c1c0be808308aa2cbc02889a90e261aac04e899112fa02aa045c96d0c0501f65808af50b9625641e4404992da14c2012c4d3099e00940248b0110822c1c4cc899b0ff60f12012c96d099e2c0426986030bc2177c03e802508aa2c1a03ec4cf1602006c57c86750ff6207411c40738f6a0842012c05100362be4012867315f9009626984cf1602210422d8af511fa117c582808b00362be423b846b08f2024c05780b5012e0084011807315fa01f437980250475025e26984cf1602117c23b8b7100a2057c420845b15ea0f1404b87fa816b05ac2d140af899e2c0426988410ff60f12049c84100020b243fd8ad1015d022e028815f00362be423b845f099e2c045b884d306f6130c046808f15fa05dc0198673011625f430180970ff5022e57d8b7108be01440af801b15f2133c580837b0986023457e817709a619cc047803308ee024c208808a81272dc422f805102be006c57c84cf16020dec261808d15fa05dc26986f301de2c14339808f006602d420683b30aa60b2c16485a301261fec41940b596e2117c028815f00362be42678b0106f6130c0468afd02ee11dc33984d3011e00cc045409795f6022c40e840d0b7a0eca049c81106060174578408b90820f144f785dd0ff6000440e83030b7a014c1d983b50a22101c5b58902810f3ad4051407b8cae23f2028c4cf09a62c040248af7108223f2024cafb09a6133c00d8b0115f2022c0248af515fa0dec0bb808f00660234013845f16e201442ee843a80a3014458283790822101c1d983b905920c0c3d28a95081101464208b7108be009c0248af5011602342678b0115fa006c57c837b02ee1be437986a509a603bc0438b05011e) (ReplayFast.packedGroup 6 0xa644b68b09147628e40248aff050a2bd4063884b154a06f40dc83c513b211745618acf12a2018c03e8ba905ae2bf43f581870d561acc185845a81bb00f44f18b0100122bec14c8a3b14720de40248aff050a2bd4063884b154a0f144ec8ac3159e254459c84bf17522be413f8afd0a521e043f580650a6e12341d081d102fa1aac22186790daa1a7206cc04915fe0a1400489e3007a2c0457d8299147628e457a80c71096224406c81bd03660f144ec8acf10ae2ce425f8ba915fa15f406e817708a50366004886f109603e40248aff050a323c16d800916ca35e4371834f1ae6361c41a800b0e02278c6d38adb07e20f4c4388e430e36225401e8b0115f60a644b68f351a5628ec51c8af5018e22dc75f884b154a06340c582d503461ce46528a6714d22a843e08e4f1cca1c740fd858f09ce114c1358aff08a61a244488b010532031c5618acf028e0a5459c84bf15f209fc0a18afd0cf2036414f426b929a254c42b8e81060a12947af863f13163c0c789841283f720944b68aa5121503e64ec885901f1036615a869c801325b4584804915fe00f44f18b01050a2bd4063884b104a2a940c2818b03f600240fd896d161201241428af5007a278c4258ac715862b3c57d80d9160a2bfc58080c7104a2a9414c8ba90fca20a425f8af915fa09fc294827904d610a442b89d9036e22043af8063051e130422984b716d20b4213cc88d1116019429d84410c920d8c04081788013275402c894d036e068c4ab895112a622344408b03112a225c42b8afb05321d7c03180af025604b413c800908de0744222873912162c040638aa50886116c185830f0a2a0dbc18284a50c7e0e2c4c58419160a0b2c44f83fb05e509e6580829900c60b5c14a8af515fe209458080c70532018c5528b6908ea09e40a383131126114c0a386d507360ac4367867915f90e6e58b8a110cc619e457e431395f2233425585d50a4a1aac1c5898b08b62c14185822e860b09fc139828685af05f43244295911e22544638afc84f3224c57f896d0b1e09e415a82ef05621aac2a085d504e616b213cc58f0a3a245a135c89315fe150414384530b1e0b4448b82b50a3905e6185860700d227ea06ccb01018e2bec5d48b01018e209406c898b15fe2c040638825154a224c135858f122e094428e839b0d4612fc158817884d7225413540d9911a068457d8299105212fc06c8af884d7114c3b1868913fd07ee4b68b09009200f44f18b01050a2bd4063884b104a2a940de81b303720f144ec888d158e2b0c567889310a6215c03e85d504d62094446888f112a220457f8b01154a2bec14c875f00c60d8c3248afd061605f4463857d03f509ae582826b15fe2c04063858f122e094428e839b0d460ad459c84bf05621fbc329426b9316182c22941fb88b61aaa03ecb01018e1f9457d40499612278c01e828515ea01f40248b01052a031c425882512da06140c588cd15f214a40fd84d504d601644a6827f036e06f44468857050e05dc22941fb850a2bd44f1803d1602031c03e889b15f5044616582f2809301f401e89e316020a541428af5018e212c4b6818503162bec584872d1442233426a84cd15f2275402c894d0a5206dc0de811112a62c0c13b827f06f20124412896d154a07ec57d8295018e26044eb806313f602ac18783050a2a0b2c18941fb9112215c143817708a5044658280d9945e09e203ec03d13c62c0414a8049050a323c16d86e3069e2bd406388b71d7e369c1e9884b12da2a9418c8185031617540fb81f5105a07e403e8afd1ac63d7c5828f030dfa2c2479a838701b2135426384cd1366275402c894d03f626bc65281b7037a068c4a88b031d0235c43808b65178e2b6c1f8811106f228e451d89c515f634ac14f8f131e4e299c5908aa10f821c64089841308ba181c031853d08320a9457c84290db2153a088c2c9104a25b4552888d1102225c4c081770a2a114c192844505ae0c4a06cc9e3160200f4063826501b2278c01e8b01052a2c2459c80c7063207dc552807d160a0e1c024884b104a25b413f811104fe2be429489e316022c2418c882d109620944b682f5111622040dc81b713b2215c143817708a504461b180b902222be42948b09050e06e42fe4111822205dc2294111911a222c032853b0221153e3dd854088270f4c4388e431c5e393c71b8e651c9629bc56a8e8902190c4e1b783f505e50a164ac85c913b10446189811881b3278c5808afd007a0a542ea8b0916722be41a38529018e0c640fb8aa500fa2c141c3882d0092212c412896d06f228e451d85e715f60bd405f84bf083609fc21480d915fa2be41a385d51122118c06e817708a5036622e87d110c601940dc853b12b615fc152854101b21b6404f80971229037613f8af90cf2050c32986d1053d00f675f89e31b4e2c041e9884b104a25b45528319031a06140c58af71946275416a82ad108e14ec0838ac715862b3c5a88af512a22c2479a86e31d020d3c005854f007a0de451c8afb1a562d946b987010c4a037457b830d05ea187c57f8597122e184414b87cb16d209a458b85d505d21aaa06ece431112114c71783ed0e36044c31489f511aa187c0fc807d01ba358c7af8b051e06106c5e3842715b62be468a86ed0b72393c0888e65164229bc5508e371c962b547448ea30e4a26241dc8d7b0d7e)) (q (ReplayFast.packedGroup 6 0x33c3af85d1068202fc279885902a20ddc186888885070de42208b07047b263c4b6882514061dbc32b87d8846b2be42978652840f0b1c57941698d0e19c20a7c1e70daa2be2015c02b15f904d60be80b081ab01940be8648805700ac58440b180ca0de41d040718c962e6432e402b80561bcc58586f10dde1e542ed839f073a035457b89710cae250a036c67f0d9d00ae0158af5019a032c584806782c6013a015c5db1612013c1cf839d01aa2bdc4b8802b0f32241a015cb09009e0e7c1ce80d515ee081c1c580a9160a019c4ac802a80cf265c57b8b07160a019c4ac809280cf0c244108330809f0e2c4fc8b0680572c241cf839d01aa2bdc103897109e62c1c0be851f0f620e2c054826104ae176c3cd802b16122c1c34380a9160a19dc373839f073a035457b868d09e61ec42ed879b12e205f428f838b04c2097412b89490f1a2b14565807106f2279c4e68417044e10a4032865d057e145a015c0b106f2273420b83a100ca00ac1b8816315fe01b4027806708b212a425181350f1a0a744a3413588520de457b8b050f5214d45628acb0c62155c2b68b99150a1974319855305ca0cf419d838302d204d45c540b196120e7c1ce85db01aa2bdc4b88b0702fa0e2c0548b0504ae053c032802b06e2058c03385710162209434a414f873e0e7427987b10bb6035457b879b12e22c1c0548b0504ae053c4128b06829f053c3b186490f39053e1cf839d01aa2bdc4b8838b04c2095c12782f30d2a15c4033816306320c2442480ce81632bdc4b88a07140a145c3c6894880e32bec57b8b07104a0f0c0a786950ab200142b88a990c2a141411a823d0c66019403881db0e8e02c457c8a29050517ee6b183d48adb10a43c8443988722bda2abcb05151a202451285568a3f2c24017838b160e147c068816313f1147e57b884d12b21072113c227132d0e1e7328ae6815302a41c38b0b070a2c22261c0971d550e1e2ed83870196034457a8af7159a25c44ac8948870f02a41c38acd16e50e1e57b80d3070e2c221c6ca4502790b3e522851f0d01082e1bc841a81532c1c054802f109a098412e82570bb6093c10585db018e2bd4261420b95ee24e44b88b0b04822bd40658b0912861e543cc878d0efe2b14565850b16060e5c27785710866033c2fd8a3509820b3c2148951063a2c2c27783970ae20c8457b897115fa15b416088590a260a1c2a0815f04160e3418b85670b1a28022b6c60b0852057c03f864d03a6193c42e8af90c920eb4032883b006a089418b8a0f103615b2305c76515f517ee4b8882515f60ee457f8a5902a2057c28985ff110e01941bc86048adb2494348451390b2215c326450b92a6033a261c95913b10b3e37a8afe8483256420e410183da2c5205cc455009102a613088ab16120d8c1bc80b90bf62c0c12e825715fa02a457a80cd018e2bdc0808acd0f2a1e64585839709de15c42198b0704822bdc4b88af90f5e0de45848841104a1fe457d875f0f3e05d403288b31076076a120caff15662bec3cf845a820302a457a80c715ee297a054cafd04c222ac05c85db12b202a40638af70a2625643ca87990202107414e82078ada1e82054c95915f214bc3d788d7098609042b68207108a02a4167850b0f322e4a103c95915f214bc3d785a70f1219e43398541053a081a27ac84109e917ee13085fb11562be45b78afc8bfb14bc32640ff919e358c35f82db10da2c8457e86c501fe2a3c340800510ed17ee0638af714c517c64128aad14761a52064cafd0f5e03222f3cbad10c517964ab87ea8413089429a8209062d16f64b48ad48b5b27e4583403d9c962b5401e8e5889c72a3c2714579973a194a171c88105c622222a7c4cf09a62c042ec83808a4b1de459145098bb6250a280caf712f60dc2271c5ed0d022bfc0018a450621132e0c2829d0b6112fe40d891f122912de58486070f3d12b602e8afa89132c2c2b88ab3091207e457f446f8b1e246c48b445b95fe2ca43e686c088772c2430383408827209434b43ad95f6076459881da8737165c5598508871b0c64181874915f50c4e58584a91616132c0fc8488861f2bdc2cb89710f9a176430a430590a2288c43b42f38af22c1a174cb0d12090b560fc82b195fa358c59b427784ee138a14ac309103a0f5a147ca8d0eaa24bc50f8336850b182400181ea84f310a41bc841a836f06dc585426b85a2114a0fdc4290981071e2b88aa9072d06f657f8d790bda29920dbc74114fa18820d1cbad10cd061e57e857311d505e644a845c8287106c1bc868e81f32c14164850081df0b2c1b7833881bb21ac41740d99e023a8c39280eb15c902be7448ea30e4a262439780ef0e5101f62ea85bc80932a9421d8ba30c7d00f656a88a3113a395a004c84b104a25b4552818d0316278c5808da7007a0a1457a8c8f116e031c16d86e3069e002c0248aff1af22c24004837915f634ac5b282991ae61c046c3883515b60fc406c807d05aa06dc39c8ca508ba299c0318a690c9207440578aa102521f040f580dd16022bec14c806305ae28ec51c882512da2a9449d895712a2254c74080f916022bec14c8f351d7e0c2c74a8143099e3d7c31f898b138a3c0c7898f271c5e0e320a1c5e5075903e64fd809d122e1aac25682e9038d037625d8acf04d2020457e8179030d01f606e80d9007a278c580800915f6) (ReplayFast.packedGroup 6 0x15021c6ca4911e627d41c645599d021b4c3174199833222022abcaff0dca1f342c54549907a2bea131c5dd0b96098a29acb09099e0d02295cad514f625a436440a5814a1372293c5790ca9147e57f8121168613b228bcf011e0e22f4569857a8a170d2c1a289c28a0b0d3c1e788f50dc634a42fb8d148a072bec0ed8b3503b113ce031854289cb2be40c68185145e14a42d344e18ae22a941cb44c387ca13540b6419f833e1db225ccafb00c61922249ca3b0fa62b2c32044918a7a2c120d2c1a50b0912165e38ada8907358c5e3426185420a641304439890e2dc4242431580ca0c5426b43d592ee23ba04bc09715f50e561ca81ea878b130c75443c3904a140a042c98b01090e1e387871912d2393a1bbcd63178d004e1bb85a30706004c14a43839612110421d42ef85b616e20dec59712f618b20a3c147020e329416d8c8f108225645414147937e2b240de4121912622441778121028d0dde007801505290b963a8857d05c90cf62e58a3c861f172c4b68906860b114c172ca9311410b5e376871b1c9e044c55542d5960a201c502807085872bfc6bd81f91ac636944b042c1934e225429585e685632c046d382d515410a561b98aef0eb20ac2144cd3315ad0a0656d8a3305aa3692038c071160909864b18aee837b2bf46b18b21154206f40fc8da484bb3d8423e8f5e84af041c16d8ca50b7e323a128c3790681093e2ef85e117360a52125cb1509722824583423f954a29ca112c6271609082665282ad191d07763c5878d1285073e3fd83c4826b16dc09a41799b0e36720a2ce4307a62b7209ac5bd114503460b1879e819727dc18240bf9c5e1bb47808e4307a6393c38d8386815b0e5c581409782e2077c1d6402b8056176c06381c715e901ee29c817880b72b34383402b849e095c12e826100562bec57b8971161201ec0548b050bb6210449c850b16060e5c2b8809700b62d8c3cf405b95ee210409a8b090056098420d85db04ae02a4582807b15f6093c12e80d115fe2bdc420893912e2142c58183970ae2025c58380cb087605d402d878d16e5016e02d80650741016e57b8971044a18442c98aff0e9205d418e842916160e5c25484a30ae22bdc4b88b050c2210e404e823f015a016c10482c080b702fc0af8429160a001440383c110ca21a4144876f008a14a44ad8af90856108c0d2814503ba03a402d8a96817f0c5c0e7886510020c2405f81d8826b2bd44ac841c817f16c405f4097960e2bdc4b888251406025c2c6823d121a1e0c3bb82510495025e583882512e21df42298097026a17fa04bcb07104a114c2ff85390a76025a125c24901e908f657b858d0c2a09344864097862e1dbc4c940079d523aac1a48007012d034606889ef1605071e4ac89d8821317f457c40d181a20974130802b038e0a0412b85db1612092c57b87cd0b2e12bc57d810905ae25c45ab410982122c1c14080d104ba098401581c704962bdc25789db015208f4582424b8bb6031c57a895913b104264b681088217259416b410982122bdc06382610056095c127810b06f22bd41a0884d12b2033a085c25d04c200ac0e3810b160e209434a4109960e042c12e82610056071c12b828101a225c408488250d290426257817d0bb60de4058810906e1042e58380d104ba098401581c7050201ec0548b050bb6281412580a9160a2c1c2ed80c715ea2564420894515ea25645628acb09ca042c57e424b95ee1f342cb86a315ee165c3e6824a8333073444540d181a2176c56688410789061e2cb89710585034612e826100562c1c0c3881b033a06641cb8231038e01ec0548b0504ae0cf4068830f05ca2bea187c96d061e27c439f82c2867b0974130802b038e01ec2ed8af70f9a165c4b884e0861f2384058884d0961061e12e826100562c1c0e3807b0bb60c3c12e826100562c1c1cb8231038e01ec0548b0504ae176c06380d115ea061c1728afa830f25b4412833d11c202c4426888908a6241c3bf8186867b2c1c412896d13e21cfc485430f95ee0c3c3e6859712e21dec18b824d104a243a17dc31707d2163c3a642e596121aa425b424b861e25c412582fa85031b9457e407b80f62bfc14086e515f90a0612e807b15fe098401589ef1606071c2ed82e504ba01ec57f8261005627bc58181c70f1a0a042cb8af7018e2bd45d042e584de2bdc0638af512da241a137caff0f9a165c14040bf834a2be203dcba115ea031c57b893901522c14015826104ba01ec1378379017e27bc581426f80f600ac0548b0504c20974172807b17422bd40638af712e200ac054826104ba095c2ed8b05068209e442689ef16060e5c5838571140e2094349817d04de1834058865d061a222442984f085cb02fc4f78b02817f0e5c5838571140e152203dc07b104a2c1a03dc25d04c200ac03d8571072e27bc581407b80f62e8457a80c7191e00ac054826104ba176c79a8b091ec22c2c16d86e3069e002c57b897119463afc4fa8b051c5e0f4c4f7884116063a041cb849109262c1c2548d63131e263457d8d2b16ca280c6b88309178e1c0429d85b10e1a14043af8af91a2e2b246bd841b107a108c4848b1114660f542d086ed1c6e1c2c38c852714e23a2408980d880f72e8457a80c715ee25c401580a9160a098412e8257049e120c5018b07131e26343b78afb161201ec32b853b0f32))))) (q (q (q (ReplayFast.packedGroup 6 0xde457b829915fe2a9c2a9817f02fa1a4c0908bab00fe06040c1816702c904861da82f3087210040ad8853024229844a6412196020a6457f801b10a62254229894d019e2954561827f07c2048411086aa82b72bdc44485f100ca2bd4063815a82ff0de45808299074202c402e845d02fe214c59584508cc7151c315465f95fe0e6a32ec49504ae2c1232bcb01018e20c232ac8010d79193e3518b690d55192e45b83df0c4a2b6c5a382811b4a360c56f8d15097519265a086330b39190657d85a903c60a5c43a80ec8197032c55b463f963216f4319c9691c950aae2658a4881372bdc04d8063088a030c155405b8bb2016a318c959083918be3518b690d41042657c8a2f021112461c5898b09210b6e16d8a5d1a560bba0a0c74702820c4228fcd6315fa270428f85ed1af62ada243c49f14fa121a315c96d038918a65248877156d189e57d806305320742312cad71026041a310c3f30e69187e55b8813099512e657d82990971185614e81028b8f171c5ab460d970e2be2305c50511d90cde19b8929124a0c5a2fec2ef156d17ee405895310d117de4b689428be314bc4ac88628bcf360c5a34107820e29746958b1c8a9312ec55c85491a290aee37e82ba857f13cc282870105160afa2e8c4f30a0a1c0447682be844f263c11342e58ea60b921efc2b907bd16f67338a6e8b63399c538459d9cce1c722b6ce6514e10e1e3e083868abf1f04728454d8dda0e1a2a2c6ed1ca1149e6cd8a328a3f366c55043cf879e35c228dc3cf1ae5002e1e7800a869f0d3c6b84505869e35ca279c34f0015137e46786b88997233c35f44bb919e35ba16dc2db0d0512d616d86e2820f041c3414497892e17ea05cc0b9161503be0778b0281bb064c06e448989e62bea242cb3b16110fde1fb8b0a867b0cf4580443995622c1a1f3ca890abd0f36552848886fb062c265404980922c2a0b9c17315ed0c561bc831486d710e45854169931e05a217ec5f1160d0a9e4b88a0280fb0e2c03e4257907e146a0cfc197033d09466d282db0dc60d3c5b2825714622b6c12882a68117211404542eb9082232a173c98b00a109466958afb15ee329445b8a6682df369469583cf15fe35e40b7854514622d9412842e19a6609ec56b42bb8e020aea167c5051b4e095c6b98a3115b6358c5e342bf95b628c215dc485146109461288ada8573041c37142a79ae635bc157428b95fe35e42f6817884f72a3c20a89f7059d095e0058d730e0109466b98d87106908fe57b8ca5116e0f7a0b7cd7915fe002c38287010bda35946b841598a4e2be2087cad30b46290a008c4df0021040e4ac85cb128903de4f28af881430de425e400d801a172c57a408589da2c5c51c888a8097213c42e84d080630a2c225400d9612006c55285db02b20e1407b8acd0bb225b428a83c31736012c5cf809d12b6237c5818495047e21742ed8159021e172c55285150bb22bdc07b804b0aa62b344b68b9f12b6237c0b781031a2a23d41a7825710da35cc6528c8f116e233c6b782af16061254005870105ba028415f87fb17360f0c0bb85df13c63afc5848385104a006c0068e9508fe2bf4379808505fa3c0c53b8a7900620dec04783291ac62c847548931146624cc1f883e7079a216c2f482b9179e17b479a8e2f000600e437685410ca61e5c0af8da5076a2a542ce82bb02fa1cfc1bc86651af210ec1be423f91be2c0c2a988250a2201e41b7834906a22bec57b885304a213040318441047d094657b888b08ba0de41058065047f0a9c055403191be2c0c24a855315ee0e14077836b06720d241a980310fda1094210885315f60a9c11f806500c6222211fcafb15ee01cc0e8843f120900c657b8311088a000c07883170062216c03985190a9a2bec14b82a108bd05be3d78afc82b71114039410f95f2040e0ac8b09084e03dc1c288250036003456685d90bbe17844b687fb1736012c57b84550002154c10581030de62bf2081c10f05fa26d4145844b1116214c27f40f7961205640068aa50bb6176457d8acd12da266c18e8385104a006c42084bb02b6181c128831d159a25b428a83c3013a0e1400d88410e12062c0c782fd05ba0bac0ad860705ce2bdc4cd8177104a1ab433681c508a628e451d845d0f5a01940b7823f020628ec1bc820b04f2109c07b848d000a00d42b6831684a32be4213820b038a1a1c0a1423f8afe2b8c039415b870a209400d815b047e0e1400d88e0847f152c0e2c1990fc5056e4cd838500361a1c12883c682b32b345828afd0de612ca039c3bd12fa01ca087c49f047d004659f8bc0801b003458185e1154a0c6c22a8acd02b22bf2006c84112da209418d85e108aa176457b808915fe043c24f8b09011a00340088433038a2a9448582e1013a2394173869908fa2bf42d88b0504f616f418d815b0aa612d4268427b95fe043c53c849f0dfe2f3c1ae833b0aa6012c3458b770a3e2be413d888a8b7b2bfc5bb87a715f109ee213820a838b006c584415795f22c140ab827b176a07120d1c45303460c12153c291054e227a179cb6b08060de417945b990ca218c2a984b48b632b3457e86ff0965111e27684471115162e3dd869e839f2b340e745859a560f3c005837f1ae61c0464782db159235bc1578adb07e21c6c38e8e651c9e1f045908aa08af725c426845798c562e542fa456d8a5a) (q (ReplayFast.packedGroup 6 0x2c1c5598ad910321a2c2c341a5960e3cd441283d30d223d8441e81a11d7e3a045818c8f096a13cc57a806509c20e5c25184a91d2a06945838257104a25b43488f61107a323c25a84f315ea14ec2ec82a71a561dbc1848d3315ae14143808283063a12a479a8b07104a0f4c032841b04ce1c4c21484270856108c0d881010d0a21fc1c1825313e202240e541a595ee08fc04482a115be2b5c6d285050e0206941bc8441086a27c472186c51a5618040f18bb303d62ae41578adb14621c6c089871f05fa064450c8b191d423adc4cf842f11ee09f43318545120a00bc03941a585423cd458384db1e26106c71784271e020694721871305ae16a41ca42fd960e20944f8873f0785072e5b4823c834b106c0d2843a83731ebc517867f05a5068657f8b0703422be43d7867f0df6139427441a1907a072c220884107a6390c1bc8aff0dca3afc5818b0709b63c4c64784b515ea25b42f1882504ae2acc56c8f610d7e116c695817d0d161a2457b8ca5047e2ecc3fd8453116e2b7c56b8ab905a2161c6d28505055e2c7c14b83190372068415f8adb14321b141c38b4103ce01b468b83bf1e02013c17e406d8f5e28bc03642fd89de0edc21941cb95fe2c1c32d8aff0bda35e47408c8f096a2bd441e82fd0392072c29b8539197619546958af7194a08fc5d98adf15ae2ae46d28505055e2c7c15f864b070e044c4208aff0dca3afc58384db1e26323c57a806512da178c412825715663d8425f838b070a0e741cf8f01077e345c37d87110ff60c6c2fb859509a2112c5628acb0c9e25443aa8084897f3cd441e8d7915fe3a0458384db1e26106c71784271c6e146c780855f015e060c32f8b3d15b2345c0d886f885fb0bf468b8b0715fe1bec51786e500ca095c55987fb0c5e1d8c25f838b070a0b54540859a897f2bfc5838ab312da019420d81b10df211d456c829713b228ec51c86c105f6117c25f85e48cb72be43d7867f0df61394274caff12da209412b8ab30612165448543bf9e6a20f46bc8aff1d022cf471c855f03050bf657f8ebf1d022c1c26d8f1300ca178c4128ab31ec218bc69587631e6a196c1c583851032166c17e8f0110de28e45b48689062e0b541df8a2d123e04dc2cb84e88cb72bfc5838f351a56178c7b088251d7e3a0426d8f130836109c780812109d3323c25a82db0a0a0a2c2798aff0bda35e4382883d05de2ae46c18b4707e238bc2a6811315ea2bdc65288b715be196c3618da51c6e2924274462f95fe1b942c787530c5d1c663d78a2f0f1201b238bc90500e50a0e1bc82830c251c56559859507851c4e115823107411c3e51c81368cab1eac3e3874f0d3d178e42086550e1e178a388cb7702b51c3e4ca81ce87a3358c1e847098bbe17da383c2970d81178e3728a7d159a178a32dcc8f15ea22dc6bc80fe85a7196c1698b968dff01941bc83a0826b292409a46fd96162a944fe426d852609cc01581f904d91be6032817d03ad1bde7b080ae8b0f161c18446f58dee147a376cd330c491b8e14985f4875f0ae41ef8ad70a0a13cc74a8d2b0c0216ec14283ae8d832bfc55986c08d931fac22f46c580ca05f40ed46bd960e2acc35e815a8d7f0de4220888a8d7b1a2c2cd46b984f21f8235bc99305f51a167218e2f1a5620f457f8b07160a136c7808e951e26345c1bf88f50c160b5c3868da5017e07e4015853f0d0a19da332c1f9005614fa0d2c175034a1992357c06503ce099a350c08908951a763798b0a832335ec0c8469b8d121d3234cc4bb10262ae234ac2b90c1619dc41e8af91a2a12ec2de42d78c16174456d82d68b5b16b4524465f90de21fc32f4693843635ea331c3850cc51a463798acd09651a3658388251566242c3fc873f14d51a1e583876f0c251a1664682ee8d0719dc2f68b468cef2ae429342ed85da2a1a33acd830cb914663048eb28827045457042a395f219e428c82a30ca6053c23a8b0706f2104a06ec5cb159a0372338c5cb038d13ae582880b09d519be40889de8cd7176c015866e8cbf396432f46678cba12ec6c145279af6360c2d68526840b2864102465d938209ec28f463f9af6197457f451b9c6e18fa0c9cd2b0016146c38083ed0e36044c38f89890c162b6c5838f13147e136c0c941019d523aac1ca8351069204020c8cab9032116de55c86f68a5716dc2954663871e290a309cb070ff2184a0dfc1cb037e194a30ecca50c3a328a32fce4315b918fe2af863e8cbb358c3eb855c8b7b35ec6c18aff168e149c13d85ad9ac62ada2aec51f04f62702057ce81015d042657c867f0211151658483851151064e3978b19032513a62af8182887328bc2f84331927a056a179c98f132d0bae4c784e884232bdc04c8127042108864ad894c840b23142de41939d42203c45f41919b06147a0c6c38b0b59060e71785b70e1616f4057417f840a2c0a027c385009d057657c842702b9059e58484410681059671b854482b70c24410833082a3134c4a1400f801e1d640a8412192f60ee206ec95905d50166524827b081500a657d802900b22c04149801b03f209a457a855d0bba071a02cc191032600345668058805306440c98029001a2b3402c40298322266440f80dd15fe2a9c4248999103e198c57d865f04ae2c0c32e818d0322064c01488491332207c000896d160a006c1c28b010416109c57c82791476) (ReplayFast.packedGroup 6 0x1afc0cc8e95112e3a741c68eb284ab323c57a8d2b1765091e1d78c8f096a329457a823f0c4a141414584f30e02001c14083f11c5e15341bb8af7116e2c2402f89ef1d02044c14a8ebf00ca2c242208b0715fe2acc3488f611c5e38dc2af8e8109b63c4c2428f01107a17b46bc8f350baa060c69582a31a2e1ebc37d887f10f62b6412b824716d21be43fd8255036217d420d82590636019a1d7caf90f5e19fc2728b0707362bfa14acb0900260e7414a40d19612080c068437795fe0ddc3d7867f160e0efc6528c8f15ea12d411f862515ee22dc6958bb30d322c1c34889ef1d02390c003850505160a047178a3f07a62c64279870107e215345a0884112da0ebc71b8e4b15aa3a2475f83b6877f13941cd43b79d461c940758b091ec22c1c4128aff1e6a03644cf8385084e10bc1d5820b1d2a028c56c81991d3a1a2428c43af907a35e46c18aff0bda2bb46b18ab6873725b437d88251566242c2ca8b24871b0e540808b4486ef390c0038ca5191e2bd425a823f0c4a14141458281028e28641e989ef1d022c64279870107e20e1c5a08af9107a345c57f85ed1af22bdc45b8f351d7e178c7b08d2b054638e47258ad51d123a8c0758725133e10bc1d580a317621562194cebf01450c6630486d107890b5e4ab83e68547358c2d0426d8a0a0ddc140423d948a27d409e85ba839b29245d841a1933e3d843ef4187957234ac2dd413f991e0bbc57a8ab7071903562cb8ab30736061c2c383e9176d001e0038b0880eb1a646c1400793de001c57c8b0710821ebc517867f09ca06845818af500ca1a444b6882504ae18dc06a8af7054201d402784ef091e13841cb823d064212a426881cd04ce120420d8811027e0a8a03acc8f096a001c68a82db0a0a2bd406a8af7116e329425d82af03420a84581808915f219fc3d784e5160e095c31b8a2f037e3a543488f6112da3cd44208d2b05de13cc3808ebf1d02019416b838b073a0e7c0b188111c5e1c3403a838b1d2a2c1c3488f61104a25b457c8f350f5e28bc33f81bf191e01942b8824704da0de4309426d896a13cc68a82db0a0a1c0425d82af1c5e1c3469582ef1d7e2c1c13383a1034a08c43048695017d01d60e5835d09a21a344ab89510d2a01d4583882515f2181c2448247133a2ab454c804504d901d605f8ea9072a0ca403a42d7991e12d468a82db0a0a2bd457b88b7194a12ec15782a115f219fc3d784e5160e095c31b8e950d223d84412896d108234ac17784f30e0228bc75f84e1072e08f416b832109a20f0c04e81cd074208c471786950e1a2bdc79a82670902204405f812307290b5e05a848b086e0b4c3b7820f07850a8e212871684db00d4329424780ca110443f8b7a839b0de435f81c510b20a8a06ac00715f219fc3d784e5160e095c31b882512da2c0c0d08a2f037e01942ec826d160e2be43d78a2f0cfe13940df896d104a095c31b887f048e0e2c1c282d50882124c2ec806504ce03540d2831705ae2a644ec89b712ae25440e642d7854e27c43c48b690af109b6136804f09c20a9c14183c30ede056c3c486170dc6089a136cb07092617645818af90cfe1ebc2728e950d223d8412b882512da3cd44208c8f1a2a34ac17784b509e60b6c2828701145e3afc740826d07162764090895712a2182c16b8af9145e0b5433f81a5062e1fe44db8a9903990b5e69e867707e20b5c58388530cf6182405f42d7854a221a136c637145e1384153876f02b61e2416a866d062e1fe2123cb0709c20a9c343423d88821aa4044843a839b1e2401a860c8397121c16941a595f21ebc0a7867b0ca6012a06acaf90cfe1ebc27286370bb228bc0df829301aa0bac5b983090f32159c41d831680572b344c583d50aaa1d2c27a85250b5d001e41e81a11d7e3a045818b07191e12d42798af500ca1a447b083d3108225b44128f35005636940038003039a14e435f8d2b04ce2bdc11f8bb303be02242408ad7157207ac28282af0e022b6c51881a5070a0e743508e95017d06961338f351ec20e5c20d843b0e26109c0d88684800f2bd40d0802b1b4a2c1c79a83d30d223d8441e8ebf1d022c0c26d8f13191e12d42798065034a0e141ce839f1e0209b458181a5160e124c11e8379086a10fc4b6882510821afc4498af5080a11dc0e58ea91d560d440038ac516e5072e12381a1005636942ec8f350d223d8464784b5107a34ac6998ad7160e095c1c5853b0396182c56d85d1070a3afc7408e95017d09b657b8ca5047e22dc04488110d422b5c0b18e430a0a22d4380840f1c5e1abc1f6871b022609b457b82a115ea22dc6528f61107a2c1c26d8f13191e17b455f83ae84db182c56d8a3f163202bc56a8e4b1c6e064469585ba847b091c41e8c8f096a34ac6998ad7160e14ec0d2838b15ea06840158da50d223d8475f80650d5e099c0ef81e303d609b458382570c6e2acc55f87cd047a0a841d0817d0d6d08f63e685d9160e2acc412896d054e08f4129426d8c16174456d8e951d020e1479a80be84a71d8c35e4247834210b41238395191e12d4279883d1a5634cc56b85050e022c1c12b853b0bb206941c28f0107163cd43488f6103423afc7408af510fe09b46d28e2f07da072c3058adb0a9a044c1298d7b191e12d46998ad71382360c6b18d6c84a7146c390898911ee267c75b8e951d4100ae015853e8397))) (q (q (ReplayFast.packedGroup 6 0x1b5418b896d0b120eaa20fcaf90f5e19fc5848acd1616095c4f78b0315ee0e6c57f80890d52181c0318a2f0c9a011415b8b0908822b4c21d43ab8a3a12821cdcb0715f21ebc33f84e5073506960d2831686332be429687d4856f00dc0b1425795a62b2c5ca8af90f5e19fc517829b12da210418c8b0704ae209420f87890f0e164c14a89d908ba18b442c8653056e13b454c890a863327bc740884112da0f4c7218d2b159a3d845698acb172a3cd457c87af0cfe345447a8a2f05363afc57b8ca5116e041c2828319108225b45698b9515f21ebc33f84e50dca2c1c55986fb04ae20940e38587061200f44ec8595111215f428984530f0e1a6a18ccaff1af623b45838825083e1e6414a81c71b4a0b8c4448c8f13b22b6c2e88247112a216438d81ff1c5e194c0898e37063205143908e891d4603ac4cf84310756028c2c18eb2883f2be43d7867f104a21044b68ad3172a042401e88890a2613c2207caf7116e32946b185a083b703b40ed837901f9101657b897106e10b5657b897106e20b54003cba1000d0ff62678b3284df2acc37287cd0b2e155c137855b026d0fd67598e951d390dc657b85d906e10f9e2e581c687ab2bfc6bc85ed0bcd0d6e2108435083509de212849d06b609da1dfcb470bda16f21dbcb0505960fd41dd43af88520aa21c4c00b0e02358c1e74377873e003a1b7cb3d0e150ca67178e4307a62c6a11cc3090f1214a411c8b5b0a810aa64a982a885fb118c2ff42d58dca0b52065c0cb14910b6658f82d79c6e051216ac7cd0a9d0aae6528d2b16390a8e429885700e10a6e56282d6851f10ac23b41f38dca254c582880b151a10a443085fb08e607cc16c83170ede229c45281b30af21eac58b8a9b051d0a56338803c850734ac0134247896a34cc12385bb0d3219d20e6c5bb0c3e0732064c85113ee032213ec96b12a2251a12ec56d0c6616c2121ccbb0ca232e209fcd8f1b2204fc3b8866883ff390c50c80ae837300445d840ff81fe125a0cfc3e90c9d04fe6c8819f1b1d03fe4fb80fe815f0f4c58c403d800e2c2c53e86f3159a0ff2015c5ad1c71001e01e85391612090c003802b0aea2c1c2208065007a136c11f86811d7e07fc0fe8383073a17541b18901071627bc7408f0104ba3c4c20b8c8f096a358c1a781f91b4a3cd4439887d1a56086c1338d331af6091c0bc828105760b0c1c38113015e3a0464784b51ac60d3c0fc8da51a5634cc12382bb070e044c58481fd03fe3cd457a883d089606c47178ca31a2e146c71b813f0a56019a057caf91a2a19fc0dc82ef15122a14717851b1c6e02bc09a8493034a2adc18b8d3f118625cc36f851d12a218ea015c03d1d7e2c2401583851e02001c121825d0a7214ec69589ef1d02323c25a8d63069e07e46d28d33048e0aec72183d30e36044c58384db1e262f1c1408f351c5e28fc58c80af15aa392c13e8e3684ab2dfc2dd402b80ca001c01e82430a7214ec5c08d2b13de323c25a8d63069e07e46d28d33048e0aec5e3828104aa3cd41e98e811c8638bc51f8b191e021c6c0898b0709b63c4c0fc85d51d7e00ac7b080af15aa392c71b827d828e2c1c74a839b017e0b0c4fa8608805721042ec8a7d005509564f78e81191e12d46b1834f03f2369469982470576390c1e9871b02262f1c1408f351c5e28fc58c829b13de2c0c58381f9161217542a28427109a106c10585d904aa1ebc14a8663005e13c44a187b712ae2b2c41286bf0506224c2318a9901ea111c1bd87c911ba15e432286b50d3d095675f8545109a20f41e989ef1d02390c64784b51ac60d3c6998247178e0a047178a3f163207e46d282bb0e36044c5818b0703fa3cd457a8d17028e38dc7258ad51d123a8c0758725133e10bc49c8f610756209413e80a30242328c2ac8d7b04a90a6e57c8d1505de38bc1e98e81160e390c6b18da51d7e176414a8f611d2a0e6c7508d7b0c7e1c9471b8e4b15aa3a240758e9d133e10bc1d580a30ab23acc5d88ea91d56234c304836f10ee1fdc3634295959a180a12ac13f1761091e5b082da848700f429c8007160e175401e8aff15661f344b88a9110360ee211fc34112020d8c1c582d48193278443b40679d7e24e437b403d800e32946478af5096a08fc3128505048e358c5e3828103f2369415d8d6d03fe2bdc45b8f35161217540328255007a11042ba806715f234543d7867f13de137c740855d070e3afc0898e2f145e38dc0df855f160e3c4c26d86911ec203241c5838505aa3c04340821b030635ec15540c9961211041a040679612017c0338166807b001c12381f904aa32946478af5096a08fc31285051ac62f1c1408da5057635b457b88b71e6a390c01e8af91a2a1ebc33f84df0aba0e1c58380c91d02044c3488f611c5e0f4c2728e370a36392c6958ad51d123a8c0758725073635ec26580591762156420f842f06520eaa064cb07000e175401e8af90cfe1ebc54680c90712090c3c48953145e0a6c154403d9c86001c12381f904aa32946478af5096a08fc31285051ac62f1c1408da5057607f457b8065107a38bc42083d30a9a28fc5a089ef16063a0458c896d160e1a4401e8b0715ee0a8410f8ab30dfe0bf201ecd7b03222adc71b803d1d123afc13ecea30e4a03ac7b08b07104a2c2479a80d9133e0e14213827d148610bc1d5841b041600fc0518435087e) (ReplayFast.packedGroup 6 0x17c002801507fa369456d854d1e26110457f8ab300c618bc2428f0109b63cd441e82970f9a16a424481d1194a07ac0f38b1d157e2ae441b80d51c6e157c5a0806c81871b040058d1711ea1414380828b1c5e1c3456d854d0086210457f85ed1af23cd441e8ebf13de3a0408980af191e0bbc55c80d51c6e157c0c18a491ac62ada057c959060901b67b08ebf13de3a040578e95157500164208d2b0016003c68b88f506fe1414380828b159a2c2c0218b9515962b4c7b080b5160e013c717870d1612017c036839d07fa369456d854d15fe1b940b180050d820c6c1c58f1308822acc031862f090a3c042f68d7909b63cd441e8ebf13de3a0408980c30dca1ec44ac81a30bea0b040d982528187323c1778ab901aa38dc2af81831492358c55b406d9e26010c5848d2b172a2b2c5698acd16163d84007837f016a2c1c027844115fe2acc031862f00be002c68b88f50a0a1c041458e2f0e1a121478086e50bda35e426d8f35107a0a6c0b3841b08760bd418d83fd1b4a2b6c2a680050d8207cc74081131ac635b406a8e370abe01b458e82ef194a323c0de85f30bde068a002c0c30636010c5848d2b172a2b2c5698acd16163d84007837f016a2c1c027844115fe2acc031862f01160a5c3c387cd0b5212240e886e703ce277c1848abf000a148c18b404f95fe1b9468b88f50a0a0a2c005870100862c2479a883d05363afc72183d312da27bc42088250a0211741718e810ebe09bc6528b1d15720f541f8871b022638bc19480d51c6e051474480d9009e04e6213841a81ab2c7c0a38adf1b4902d65668b0b15a6001a036cf611d7e358c55b8a4903063a043dc400f80862c245668b0b15a62e543d78b0701160a541be863701aa003c06a8b0701162e540218b09159a2c2c569829506fa18dc517867f0f5e0a5c3c380b5088227bc2428b03051e06940f381e503c206c40d581af178601b420d84170a5a0e2c1cf86070aea023419181cb094612a422c89c3102a0cfc09c80e8834b2c2422081d908ea12240be817500c22bdc17985510636058c21d40b58f0e022c5ca8ad3052a0df431b867f0f5e2b2c14d896d108211740ad806d10b21342007c6650af21e2418d800f088205a41cf81630c0e018420b81b104cd003e0218b09159a2c2c5698295145e25b44f78841104a1174581875f110222542688853001e0e2c1c282a30cf614cc12d400f8cfe2c241a0841b084e06c40dd8225054a02d40168321001e10ca0b4cb090882059c20d838305ea06ec007415b88c60ad42768a850ac90356583808b172a010c5848acd16162b4c14a837d0c6e2bfc16a8ab30df6161c184831b0b2a035c025805f0882018c0b1841b03620422025c96d10821132021c1a5009606dc0258af9160e022c02186ad0ff625b4301404395f22c2406a89ef1606056c57f80890d52181c031804b0f5e19fc2728b07011618dc0218a2f01ee19343358479008a00dc0b184330606081c222816916e61fec5d3811c836f2bdc5b941a596161a44583416980c61104113415b80962be458386fb01161fec4b686028213075c23a817d052e22ea01bc06305ee00da06ac04b15f21ebc33f84e510821c24084804b10821c241878b0915f21ebc33f84e5145e2c1c04586370f12169c06a84cf087a2be43d7867f009621043848b0701161e242728637161228bc187876f0b4e0c243888aff01aa133c6d2896d104a03340b486091a2a323c16d88f50a0a23b46bd86911ec234ac17784f30e0227bc74083d31c863cd475f8af7194a22dc34a83f10e36044c789824703fe1c847178e37028a3a2475180eb133e10c4575862082132c2c37981b681ab2094420896d007a222442c84d0819b22540df888880972b4c5ca8af9073625c4583808b034a012c3c38789052a2772025c1a515f21ebc33f84e5159a095c58489ef01aa2bfc583808b0c6e0e6c2208b0b172a28bc32681d3008a012c1c5839f070a0f040668acd15a62be458489ef16062bfc5838a2f0cfe0f043d78109007a074c272808b0c6e25c4585857505ee181c219831b0396056c2b88169062e163411b8825121d033615b899d00c2033413385f510760a5c18b822708110ade5848acd16160e1457c8a2f0cfe0e2c1e0839f073a2b4c3d78109007a074c272808b0c6e2bfc4b88b0302c61d64219831b0396056c2b88169062e163411b8825121d012e5698af90f5e042401e8a2f0cfe193407b8acd160e022c4b88b0b15962e54272829b05a60c7400a81750a1e003c18484c1109a0ec4025857b0b2608944a88611150a0a5c15b42d395a6168c57c87af145e19fc0e984e5159a2c244f78b03160e022c31b8b0b021e0eac2198607016a0c6c3b782d2856f00d41d641a5959a2b4c12b8af9161227bc58180d515fe2c1c045839b12e2110458587af0cfe28bc03186a90112181c15b834106c61e24133823f071626dc18c81a4856f2be4584825713de2c0c5668b0b01aa2bfc04486a90c0e018c517867f0f5e193402282b707572b4c5848441068103561cd8af91612095c2208acd16162e543d7867f09ca28bc37282d50f9a165c0318b0715661bec5e6831901a90e6e57c8b0904ae27bc5818441159a2c2c5698acb145e19fc3d7829b15ee018c1cd8aff0d5202243038b070116107c3c4834104ce08fc0b18319006e011432986df0db2)) (q (ReplayFast.packedGroup 6 0x2c7204bc97b09ad022e22e80b1111501c62b980f480872bfc55986c104d500f657f86e50d91001e220838f0c0e08ba002c005000e2bdc5b9402b899e1992007ce370169001e58480d90086003c1508005160e1a445858089000e10b404b844100be1aa424486070896058c219820706221114047830f108210640d681a901d203cc3a180c2800f010c0078b070d222c2c47f8da501123d8404584db05420014695883d1d7e390c1e9830f12da27bc4208825191e3a0479a84b51a662b5c01e8d7b0c16174456d871b02263c4c05f85d90bb61fec5d9831d032207fc03883790ebe0c5435f8199000e18041088897111e1a04208804100561ba4188814508660c0c1638e8902f604340708f01092a1442038c043001e2c1c3488b0b11fe369401e883d1a5600141878c8f096a34cc56b80bf0bb22ecc0c8808b0ff60c7442087090bc21dbc31b8ca50bb6022478989ef1d0220944b68f61054222dc75f82c50b5207ac0518d17145e1e2433682eb044e05f403284ad01da117426b804b02c60c0c0f381e5036206bc0d58897139a0c7c38c841908361cdc3a38855017602f426484c5120a01c428584a307f6058424d40a39c860f4c25a883d1a5634cc56b85d10e36044c3058adb03fe1c846bd8f35081638e40a28e891d4603ac4cf84310c420fd405140d993de2c0a06ac5d90bb6275a061c5dd128902fe002896d0c0502d60a28e88815b069c166403d960e209400288410e121a44585808b0086003c15086e5156600f42ec85db0bc21fec3b786e70d161af434789930f0a281c1bc82fb032a012c03280070dfe084424687130452132426282150e8e07940f083650a1604b450e824a807b25b40028602801f00140078af716e5003e0078aff0382010c584805f015a3c4c57f85ed1a56002c6bc8705000a0c3c64784b5008620f46998ad70a0a0a2c0e0800f160e022c42087091c5e1c345848441104a2acc26d89ef1d02178c4b680630dca0a6c75f8da5007a2b6c68b854d05de044c55c8b1f0a3638dc05a85d904fa165c3e68393095e05ac3278259074e04dc51c888c816b345c79a8f611d0220f42078ae91d123a8c075810d0e4a267c78084310c420e1429e815d01460c0402081eb1d663a5474e40ad899e0ff456f82f501a1003e00280ad000a0c3c64784b5008620f46958d3315ae141414589ef1d022bfc2f188410e120f4c72186e5038217b46bc829b1d7e003c5838b0901162acc2678da502de2b6c38d8113007a345c1778ab9163e07fc01581451d123a8c0758725133e10c40278ca50bb209f42cb87cd02d61c3c22d40ad95ee2dca027cc8f096a20f46958d3315ae14141458adb1d02345c1778ab9163e07fc57f85ed1af200ac0a28e891d4603ac4cf8f35116e3d841e980150ab2028c3108f12807b1b9437d81a70f121fec1e44015991e390c1e8400f808620f46958005061e323c25a8d3315ae2bfc2f18f6110821c244b686e5038200f4583808b104a117426b857d1476003c37d87fb06fa0c22007c04f0ff61b9c345878508bd00166958043107a2b345698b0b1612003c68b837f11ea02d4583808b000a19946d2801515ee328c4b88b1d06e22ae40c8860b0ba2149c1c380ad0882121405f89530d96024c5c1890109d502fe5668b0b1612010c695800f1a2e02d458384db000a005456986651b4a2bdc4b8837106fe20f46518b1d032223d43058ab90a4e17441c380ad085a38bc71b855f0c923c4c2428f011e6a3d8475f8e810a3602fc7b08197072a2af474a8ea0817f20944208b0908822bdc4b880431e6a20f405f85610c7a04f4229823f03be223418682a4817f210426d8e2f1c6e157c57b897106e235ec6518ebf1d02060c2058c8f12b21072056c0b515ee25c41b88d7b16123cd45668b0b15a62b2c41e829b1d7e390c1e989ef1082209450c8e810ebe0bf45a08b191b2238bc71b81451d1202b41c28138815b3a8c39280eb133e10c47b08f010f66145c6b180a3156e10342ac401580862b4c5668b0b000a2c245ca80150d5202b41ce86a116061ee200ac04315a62b3458580050cca36940078d1711ea0dfc00a860b15b617441508b07016a2c2479a8f611d7e25b44f78841104a1174740875f112a16a41ca80c3070a3a5405f40c385422c244b68841104a1d7c2d4845d112a0e5479a8acd15a6106c71784271e023a0468b88f506fe0f4c7218f611d2a064a056cb09088210ec04489ef160500560028043159a2c2c5848b95002a110403186a90e26086c056839d0d422c0c3dc4015960e2acc3728005054202d40218b09159a2c2c565829b12da27bc420882508ba2c0c3af8895111e022400a80c302c6017413383a103ce05f455f82fa818725b405a8b09108220943af89ef16062b4c56680c3157e053c076821f04620e5a061cb0915a625b405a8841104a1d7c20d842711020a6c565845d002a223c44a8ab30dca2e5417d89db139a0a8c4ec40ad95a62b344f780ac802b118c448889515661b943ba87c709da160454283370cfa056c55f4005816a2bfc2028043159a2c2c5848ad31a562e545658f61001e0dfc05a8b07009e1214780844115fe2acc37284db00c6017c3178f13000a00541cf83fd03f636940618d2b0016003c68b88f506fe1414380828b159a2c2c0218b9515962b4c7b080b5160e013c717870d1612) (ReplayFast.packedGroup 6 0xce41bd86a50baa1e3c27086cf0c5609d434b40b39c860f4c65282b9034638bc6d283ed0e36044c64780eb055e01e2052c50503460f4c74a88251c862c2c7408b031e060c44122832502e2022c22987f91566138430582c304da1c340ff8a191c6e076c3308b41028a267c38f8e89086207ca04fc0a9079a01ca03cce2f1e06369456d8329035e262403c8e37028a3a241478e9d1d5206c410a40799b4a0a0a01ec82503d60e540b88895011500e657b8039024e00145828b03161612545848385004a230442082a112da2c1c412803d05921424108805d0eb20dac2b8835d013d00f6581803916160014582849512da01e41ae40399c5e3a0472183d316122c2c0128005160a2c0c24a83850916133c46083e7191e094438d8113194a0ae457b88b7017a14146d284c509923c4c5838ebf1e063a5479a80390842109c68a89f301d60abc56d8329014a3c9456082e900ae02cc08a8153007902960d789891b4a3a0458182530e5e3a240b5814502da38dc0ad865d0b6a34ac79681d9023d00e60028b0316122c1c0128af7160a2c2c24a83851e6a3a047898039059214441dd87ed022a054c188844500ae00f201cc00516062c240128af705422c145858495070a2304420896d0112122c2648f351d2a38bc7408e4307a6133c1f38c8f04a21c6c0898ca5116e02f46d284c51e263afc781850900722bdc0028b0516062c2c24a8b09070a00944608b0701123cd41f38f131d020314165832f06662104150896d104a001428480a5062211143b380f10a0600644bf40c596160014582838515ee0eec3f6811502a60c442228057007900e675485110f8a1c7c43b8989024a2b6c1948661133e2934399816b02da056c2da8f2d10f23c9479383f915823c1c1d483ff05d2015c478837706ca0ef474e830300723a246bd81451c6e03840208133018902ce1d18510814b05c428180b30149049615c8505030e0aba01ec8771d2a38bc72183d31616001458283850916133c46083e7191e094438d8113194a0ae457b88b7017a14144208da509920a844b68ebf1e0634ac5d98549055e2b6c194850906ca0ef4092803906ce06441b48e3706ae05141aa8e89125a24fc1294039844608cc1b54025960e2bfc5848e950bda329415c8d79034a3c4c7218af7116e3afc74080051e060f4c5d08c8f017a14141458e2f0e1a1c6c089802511a61c7c4c48d2b1766152412c83d503fe38dc3308145133e3a245268e9d0e6623c4783887902c23cd411381e8804b390c1e98ca505722bdc45b80bd0a0a0a2c57f85ed1af20694717870d0e36044c75f8b0b000a3c0c582802515a6133c6d2829b04f900960028b05104a25b457f8ab30ff224fc72183d3194a0ae457b88b7017a141414585ed1af20694717870d0e36044c42084d112ae254474a86e51d7e2c2c781864b065206bc4c4872f007a25b442084d112ae254457f8ab30a2a3a5441287f90dca3afc5658f3502d60f940ad85b51e5a29344cf86611d5224ac01280850d8218240258039039100f64a1827d0f160a643608043011618ac0be8a3b147200f214dcadb06510a56409828884fb25b44128af7116e32946d28d2b1e6a09f45d98e890a920b62147cf03160a3a740d8899f03d22934783873311e205ac75583e5125a056c49f895c84fb2bfc5598e9504a624fc3fc4215933e0852012c7c70f9e25b4412802509a20b744958084844f2b4c1134277949a267c33081018202000c0eb426f8cc2044c4cf8721149a10c40db824a84d705ac112425b82b60f920d4ce8116063a5401281af13121cbc0b5816d02b616d47968a4d133e19840d48ea91d3a0d34744887706dd09666bc8d8315fe17b457b88b7194a2bb46b1861e84a706bc74e89890362094a05ec107102602f2129c72f133e2a7204fcb03122a1fe403980c3013e094a12bcf0703d1027e581808f06a6027a129c0651112114c1928311069a1f120d0c71f0cc226240d0424b82d608f67968225844a0f920e5c733039508de3fc81c50f7e20ac105422f9e06390c1e98e2f0572041c28281a30c161c3438d81130e3e26245828ac10e5e05ac1f2815b0b6a3cb4526899f0cc20ca42de8d2b163908a64ae815a844f05b4112c5b502b5085649081e883f719840a2899f1d1207ce55181e99e0606cc43c85b502b60f94053c0a70e663c4a0f3c8f10b6a3c1c43c41c9839219520efce9d0b6a23c47968f070365076e72183d30e3507665268d3d082a267c33081d79d523aac0f58351069207a2007ce2f001d074e4c4899f0e5e29340e5c18d1e5a0f940e0c5b502f506fe47388e90fe506f61f9873083770fcc78f41b78f661cc20d9c7b31e3d06c67518eb8835f3a8439141a99d423ae20d2c4f30e09002e0058704834713cc380419380161c020c6cf5f0b85060e7af86e082f73d7c2d9416b9ec2170a0b0cf610dc1056e7b085b2821f2b3408740e993ae03a20a7c3ad03b50426133810881a32d6406841398c7e2bf209bc3850319047e07584d8821b131c13b40fd898a0a3a07ac5791601015617b805481e7137c075c2db097503a608f821112fa03f2070cca51a2a041c57c8c8f13e6199a06ccaff050a07ac3a8864081872bdc094805700e502fe20987c480733aa47558609125600e205ec3df15ad02ee4e0823d0a3d02d671782d681632ba474440a39a56)))) (q (q (q (ReplayFast.packedGroup 6 0x3afc781806d099e36940c3816f15b62c7c69581d109120e1c0898f351c5e146c71b81af131200c400180c30246206c046406d80263a045848b0700322c2c58183231d2a0c8457f8ab315ee018c220862f01920014582893f0072180c2ee86e5070a01b4420810d021607741cc809d0afe046c096812b06c2168c20d835b06c60e0c1b9889f05d20c1c17f8155072e0534088844480db35e46528af7057222dc74a80390c06172c64780bd0a0a0a2c5858aff0bda192c0028b050bba2acc0318441070a36940c38b1f1e6a12141c18d15063a01b43fd8821018501b67178e370abe2bfc2f68ca5057235e40d281070a0a0a2c386854d02263c0c0e881eb1e2601b2046c09d029100c66bc8aff116e2c2c5828385160612547408f0303d60c4433082cb133e00c40db8d1502d62cf40b68ae902b63a240ef403995fe17b465282b91af206942208af7116e2c2c0028b05070a3afc5ca8ad307223cd42428363070610a47178d15109a041c4a5850512a225641458c8f13e61c3432580eb04b2153428d8e370226023414c8da51a562cf45748e891d3a06c44cf80391ac60f72046c0051e062c2c5828e2f15fe17b415c8d79034a2b4c2428d15020e1414145870d0c96153408981af13123cd445b80251b4a34ac59e8f1315d21cbc744816b1d3a007c0d88804804b00145828ad3090a2b2c5628aff15661b9403184410f5e02a43cc878d021605545c8839908be110c3aa8a9e80272bfc2f68b0715661b946bc8af700322c2465282b9116e001475f87af1d02009414b829905a203d46d280c90d5a34ac79a82891c5e141415f828b15b6153408980130702177c3fd829d000220847178da515fe2acc16880c9116e0ae46958289067a323c0c38b1f1c6e3a04282828b15b6146c15f854d02262c1449f8b0b070a2c0c24a8043013e11c435d88650b72154c0468030813f345401e4025960e2bfc5598025013e209442085090185027e57f8b0916162c1c5598af70032018c2208005160a2c0c24a81d106221f141a6851480ef015c744870b1492358c55b405794da267c0db816b02da056c2da8f2d03663c1c4788e951d3900f67818aff1c5e34ac6bc81a91e25004e5858b05070a38bc15c82891e6a110475f8e8116062e5456984ef06821214009884d1a2a146c71b894b1ac62c744ac8ab7191e29241ee8ae91d121b4c0d8899f1d2a00e678181af0d9a26240438256804b00645818b09000a2c1456984ef15ee018c2208b0b070a0d8c185811b00d20e840408382803f2b4c79a822480332c245858af71606009401c832112da0d741508f13160e20946528005160a0e1475f8f0307ce210464784d10032005c0108023063e023c5478127018a007c04c81271606023c46980171c5e0ae445b80bd0a0a068c1e988411d2a0a844b688251c862c2c7408ad31e6a13841cb851506a603046b18213042e2f1c0458d7b0e1a192c44a871b06521664137401f8a1216ac074821101e20de4032805d008a1174025843310ae19e40ba812502b100665858b0915ee2c1c412896d004a21042688e2f194a0ae445b800507ce323c05e850503460f4c74a82a11e26390c75f8e811e0600644a185091e6a00f400f84150252015c0618365156635ec305870d0e36044c03b84cf1b4a2b6c194809f108225b441289cb138e274c44589b910a6093a04fcf2704a63a240a28e371a56091a03bcca50572323c05e850510822bdc150896d104a2c2c582838516061254740809f09c202cc10e8d150e8e140a01ec84100322c1c0028b0516162c240128af705423cd4412896d194a22dc1f38c8f017a0f4c74a8f131c860ae475f8e811e062b0401e80a5099e3694128871b02261c7c4c4872f02d601dc0b640a5960e25b40128af705422c245858b03108200f40028b05158200643d78f350a12250c65288b707ce323c05e83d31d2a0d74789882505720e1475f84951d023c0c1ad8e2f014a04cc01581f9021a1e4c18983cd1a2a123c48287f90a2a03ac03980ef045e01941bd85e9009504ce74a88251c86329415c8af7116e3694128871b02261c7c4c4872f02d601dc1f241258daa03b2062caf7054207f43ac881100ba084203bc15b0b6a3cb4526899f0cc20ca456d860b024a2acc017c7f90191006665282b915ee22dc0128b09000a2c141f38c8f017a141401c896d10822c2c5818e9506ba0a847898b07104a0e1475f84951d022b4c79a8e2f00320cac19382cb1d5221dc052812900ae027c0598d150cc6151401788dc80332c245858005160a0e14583882512da2bdc5818025007221042688ad31c5e3cd45ca8ca5057222dc1f38c8f017a14140d183d31d2a0a847898e431d7e125474080c5082a04a402b8019084e345407582af0e1a1c6c089809f00f1006602b812905422c141c2849507660e440af86bf112e216442b804102b207c4281807702ea006421940c5961200145828b0712da2bdc012884115a638bc79a8ca5057222dc1f38c8f017a14140d183d31d2a0a847898e431d7e3a047818ac1018a109c68a80eb055e00f4386822f0e3617b4089871f13121cbc0b583e502b616d47968a4d133e19841948b471ac603ca062cad315962e544b6884109a2255c581835d104a2c2c0028b0516120e1424a87af0fda0eec1d9839104160c4454a815f0d7e045442c885708c6) (ReplayFast.packedGroup 6 0x38bc00c86bf1e26224c42c8857005a20943fc8057008900b6064893f08a600b414486650c1636943868adb1ac61c6c1948d6d0226019c6c18145017638da016c0c91c5e0e2425a83d31c863a0468a82db05de182c386871b022619dc14383290f32369401e401996122c2c0028b05070a00042ec884112e22c0c24a80130032054419083e7191e00e46518b07104a38bc0038d2b06b63cd425a8e811e06106c1b18425084e345416d82ef0c1600bc016875909c2358c78987f91ada014c0648527065100be7408b09161600145828385000217644208971002605442788ebf07ce323c4b7803919462c1c7178d2b000e12d420d84271a2a0b6c30582ef085210941ad8f3512a23c0c0368e4307a638bc6958007071212d468a82db0c161c3438d8113104a2b2c5628e9516161764420897102a21ebc14b878d0f921e1c0e8808517223c4c09e8a99005e01e2036c045019219dc19480531e25017630c8ca280af1f241764053927e03247408e4307a60e2425a82db0c161c3438d811305de2c0c5858495007a019c6d2814503f20c4c71b848f1622125a022c58d094209340b9403d819224fc0c8803c80732c2c00085d9160625c40028b05092a2c241c28841002613c44a8896f15962b140a887af1e062c1c412802700720de43af86bf0c32183c23183c309422a641e6808501ea119c35886d1008a1a9201ccb0316160e1424a884100320c842ec897102a23c4c58382a112de2b2c56284f107ce323c25a87af0836109c2148d1505b600e402e8a430eb20ddc03f84e1006203b201cce811c860f4c7178d2b000e0e24305870d0e36044c4a88027104a3cd442089710f5e2c0c13383a100622a642708085041a363c01c826d058624fc194803c808b09243be403d9c6e0514033403985e218e42344031904a25c4420807b07861fe430c84b108ba19e436a88590ca5009e412884112e21f2430d808515320f0a00cc8c111f9004e57f8b07000f2094090400195ee00640318b09161600145828b0300260a8401280010132035408d897d0c05000601380070de21bbc2ea8005160a2c0c3d78b0b16122bdc00c801301120e1424a848b14960dac26284a315ee0a840318441160618140e884890742181c1168b6d02360d7c4e180310002081c11c4031902200c457b82a106ca0edc0554007804e00145828b0316161254584801908822bdc031801305420e1424584cf000e086c1d0823106d5001e6d284c5099202240128e95194a0ae475f8e811e0634ac30281d109120e24789860716da3cd400384191a2a38bc210810705560fb4080860b15b61534089871f131200c40008207088a21dc188819103da146c330899f149a1ccc0b5816d02b616d479684f906be04742ee88410e1202b2013cb0b16060c840028b0516122bdc00c80130112009474a82a100c611045838ca5057222dc1c28ebf1d023c0c695860503a23c4c219860710221a844b680531a2a180c71781eb1582041c2e58505191e068c07582af0e1a3cd429a8da515b61534089871f13121cbc0b5816d02b616d47968a4d133e198428d80e1004e35ec064882515661fe2018c60716062c144088303006e014c022831105961f1408a834b068a0ed444f815f03de0562012c3850d52043a009c96d15fe17b45838ab30dca35e465282b915ee22dc5858005160a3afc58184950f5e3a047818013002e008401188d3011e049c0128031052e0a6407a8381067a36940d3816f0d5a34ac2ef8c8f053a1fec79a80bd176608842d588211c5e14142a48d1505160f54130854d0a3638dc08987211312129c2b7809d06a6030419c87570aa61acc6b183d71392132c7938a490162015a018cb0b16120064009802515ee049c18f80230042005c0318b07160600e419080310a8500e657f8013004a2c2c584801915ee049c18f80230042005c0318b07000a2c141c28b03092a00e417a82c905be14441a9856e80732bdc244803195fe2acc3728af70f5e180c2ef85dd13be2604039809d1036208406b83170f121fec36e831d0ce6112c07b402580262bfc2f68ca5057235e40d28b07161200642208af7116e2c2c0028b051d7e3a04569848506c638bc68a884d020e1414145870d004a0a646d28d2b15b61534268811312b2323c07582610a3638dc74a80391e2500965858005160a2c241c280191c5e2bfc2f68ca5057235e40d28ad3090a3454083850505161c34220836305ea213420d842900262bdc58388b71d7e3a0401884d112a225640128c8f1b4a03ac3258d2b163e1534789851b1c6e044c74a80399e6a2b4c469831f1e0606bc3308989133e07a45268f070e6623c40b58e9d003e3a24796870b09ce27dc20740318046008400b8af70cde0e0a009caff0bda2c1c55986e51af22bdc00c80631612110465282b9116e2c2c0028b051d7e1ebc7408b031e06004c19183211d2a18bc064893f0072180c2ef85cb191e02f4282828b00da0a5c14c86c101ea36940c3816f0f1234ac56d8b1f1e6a20845d983871c5e044c28d8e37035e262401880030c1201da018cf031d2a06bc4c48d2b116e2c2c5828385160600c45d58b6b09ba109c68a803c80db329415c8af7116e004c7408b09160e00645858b0306463a541908aff1566018c220862f01920014582893f0072180c2e58c8f017a141414585dd0dca)) (q (ReplayFast.packedGroup 6 0x10545d88395148d009668a8ca50145008e7548eab06920d443fa402181ce038c15e852080371cbc1254015942e08f2007cf0304ad00367408b0311e2021c7548eab11a61b341a68629176100064f78000800b1cec39e890a800300145828001161204dc1c2869c8003000457c8005160a003400785d912e22c242138441002a0be44a1400f8036000457c8005160a00345838af71612109c220805f002a0be40078af70542018c04c80d50236249a007c021001e2c2c02489991336073a010c00d00022be45848005160a057400d809b15ee11041508063171205d4303853c803b0a140f3401b80022be40028b05001a006c00a8b728037000457f8b070dca2be40028b05001a0074584842708820be43d3801b13f2266c4cc81ce803b00040068af715f200145828b0b1612109c02f844105f200540078f350f4e132400e896f0bba2c0c0008af915ee005c5858005160a040c0ae818906b23afc7818b0715fe2acc372844101b23a0468b88f5194a041c282828b116e323c07583d51af217b40d283f113e609641c381131c5e146c39089891c6e03f4031883d1a56103c5748e8914da267c7898a4d0e6605ac0b6815b0b6a3cb427c829103c2150a00ecb09001a0014582800115f22c2c2138af700be003c29e82f502ba11142208b03092a018c5838aff15660c443a381570082204417f8117013a0422007cb051606125457c8023001e055c219401595a61e9a007cb03160a0b2c05f400d801a003c420805a801f2104006800f12da17644a1400f80022be45848b0b001e00ac6d28b03000a2c1407e8841160e00341bf8d2b02ba109c79a882512da390c68b88f5107a3a047818ad30416106c3318f131c5e0664445843f0ce20c5401f83b907a604fc44b888f191e070c6b18d7b0c1616141778d6d0dea2adc56d81ff1c6e04d40338f251e4e166427c8401002e0502007cb07001a124c0028b0500022be44208b09084e25b457f86e50f9a165c55986a311fa2b14569820b0ad100364208b0712da003c56680090019003e0008d1711ea3294083850515ee22dc0028b0516062be44208b091e6a2c1c412896d1c8620f47408f031616005407e802b05423afc6d28e9507a60f9c6b18c8f13e635b45e386f505762b6c0ff8a19070e2d040d7898900422b4c264800f08ba222c35f80651a560a942d4801103ca075c7898e391762198432f86cd133e3a2436b8a4d1d3a1ccc478801c80432c2c5828b0901fa109c79a88251e060d6c105841b0cc638bc0cc888b087e0c5401f8e37112e0e340fd4015804a2c2c75f8b0715fe17b40008d1711ea32940838505051635e40028b0503462bdc45b8af91612109c79a882512da390c41e8e81158a2b2c5698841083619c435f8c8f13e603ac325825907e2076c0ff8d2b0226103c71c8e4b12263a245698aff0bda1b946bc8f0307a6010c449878d0f8e36941e280150e4229b4010402596163afc5838aff15661b940008d1711ea3294083850505162c2457c8005160a2bdc45b815d084e3cd4412896d1c8620f47408f031e2600940818e810002345c47a8ca5020e141414581a315ee22dc64780eb07aa0fc40ed811313e609640ff8ebf15fe17b46bc8af9160e20f40028f03160a225c44a80411a5616642078e39028a3a2474a8252804b396444586bf0ce234ac10580d9191e27cc08f84cf01d609643418da503fe16143908989009d003e79a8897112a01042cc83950cc2267c0db816b02da056c2da8f2d03663c1c478800f1d39008636989890429007e28587c48033008401185aa80030004566896d10822c1c004800d8e12250c00680b88027234c0644001800225c42ec801315a6180a009c0191612004c220800116160014582838516063c0c421832306422dcc74a81690a96043c0128f3509820d6c68a8e2f109a15d41bb817519461094120848f072e0e946478f1309523c945888e8111ea358c1a781a3020e2f1c3868d6d07de03cc1df854d02262c2c2548ebf160634ac00f85d90f9a165c11585c70741007e6bd84cb01fe38dc28d81af00ce2624385872f00b205ac6d2801f05263cb413b83ac80332bfc0008007160d004e00089710bb200145828ebf1d023c0c4208013002e234c09883e7191e25bc25a8e951e6a34ac00c8001000a2c145858b09070a210400988d31e6a17644b884f112a225bc5658ac502a20f9c647831f002e3afc7818d2b160e3c4c03d8825004e16640168007071238bc74a8b0b0bb221044b88151096a0f4c72183850f5e3a0458184270852345416d82ef0c161c3438d81130e3e2624397816b003e3cb4526899f0cc20ca4140867709c200c469e402d8416025c443877d0c32183c1e18a99010a1b442334019994616ec05e85490a0a0abc0d18b0700f6001c2cc869507e2076c1948113035e19844c4899f036e05ac00f8f2d149a3c4a009c3d31082000405b8e4312e217645858005160a2c241c28b031d023c0c00983e7191e12d44b781511e6a0d6c00c85d50dca28dc31b848f072e20745838f130ae212a41e187f91a5638bc064838905120fb4305871b15b6044c194803d05de345421380fd04162c4404b805d0b7500660008005160a2c2c584884100263cd42ec897109e225444b78ac502a20f9c64784b507a6390c3d78e811e0634ac01c8ca3160e20940038d7b0712) (ReplayFast.packedGroup 6 0x2d47448ebf00fe1754420895912da167c5838aa5001201345808f351e060f4c721850505761c6c0898bc715b60ca4036898900e6267c0258077176229246bc845508da13fc5618ac7104a329441e8ab71e2616ec00e819d0135017657c8d150a5e141c031404d961629f43a08456803b01cc740802b07a6390c6d38e2f191a12d40d283ed0e36044c0368f0316022bd4022801d09ce1b4c12181cc808f15dc5468773089100ae0238b08801f00ac0074047808e2c0404a404780ba01fc5ac82030402181c0348047160a0e143cf8afa808f2bf457a8af90f7a01fc10082030c0e07e457f8b590baa28bc33f8afb046a11040688b0700c22acc11f804715ee165c08480d70dba0c5c1f48070808f2bec03084410972189c48c80d30f4a0604026804680d3017451a8afd15ea01fc02e81f915fe2c1410082030c0e2d6457d8441120201ac1c58163160e02340308ab300d22bdc14c8919091206b420b406b80ba01fc57d8b590402080c303816680d32bfc57e807f0baa2bd42df80830b2e067a02ecaf5161601a457a895900ba017c27f405d80ba01fc0fb81f50142014c57d406996022b3419a405d96162bf457a8aff127a017458085cb159a1ec446c861504be0f8a02ecaf512b2017402f84fe80bb028402e8afb15ee110403f84b901020a64029836300d601a402a40a39616262c2e740a196162bf45828a7d00fe1754583898b154a115a04fc83d0bf9006e740801a81332c2c554805f068600fa03fcaf5013201fc06e8b0a81372c1c01d85a51472151a04ccaf501322bec0e389590b821f9402f84fe80b3016405c405d95ea017457d409995ea2bdc2df81c68087267c217804309b6012a04bcb0b14fa0b9a03fc07f15ea2e8204acaf50ce1023e11d8afe80ff025403f84d310822bd44ac808f15f5025657a8af71082090200dc06d0035023e580829904c6200a046cb071566201c4c981d50d160cc2044ca49010f2ec403b407f95ea0c3c580807f099e2c2203fc84115ea256427b8af7128a170450d401b93123a2400d807980e6267a03bc6d30c6901ce2c181b080db3a540d74067960e281c527400d8da6267c390842f0e5e0032031c03b099501762df893700ba017e4d8814a80bb2c242208363109a18c2029cb090882014a02dc34f034501660c581850b92164202bc18f0e061432029c60706c5007600e88d300a50076781899f149a262458281d3003a066c49f404f9e263c0c12e81af034226240274055861a0c2c08c404f9e262c1c75488d30b9a205c147402b9e0e06ec027802b02d63c541f284db0451006e5838f130035014e4cf8f030e4223c41f5804a809f06dc39984db1e29012e7818f07037621e42da817b014e130a022ce95035e3a740d881d28087267c21781bd142e063479681c1098501065858a26807f2c2c55489b2807b2c2c55486228073041c10482da806f0bbc1048b1c806712d410482b8806305ec261402f89c6032a00ec733039606347928f2707ca100c00e817a805b2c040fa8a2080571c8447889891e0e1ccc78c8f2f04d5008e559802280531a9c1544027852a0b6a012cd7b0c160b840bc400380060004584802515fe2c1c0034025960207e4509402182c2096a00dca4d09b6006a001cb070042000c0008af709562be45808299018e2c2422884cf0fca1104101843b070a190a010c001160200842678b08804720944b6846e80432c1c0008b0115ee031c14c800309562be44128b090fca129427d85d504fe2bfc00a8ab30c860e144b68841046d00563a88744801b05ac47880148007000457b8b010532031c5848451099e1f94101800308fa12dc5848003160e00a40008b0115ee0a6406384cf09f62bfc5538ca50956345408387e505623a0415c850509060a040ff846508fa11fc1678387022617b46bc84a504fe358c57c88b71b4e3a540bb8715001225b441281af06121154339868b02863cd469580a108522c741a080211c5e213464783d3019a38dc75f84e70056009c0a286611d12267c74e842f001a06f478481bb10f20acc36d40039612000458084cf00062bdc06387e504060a642288607088212943cf80d108c211ec01b805501be036c072833b067e260431380fb16f1000e652800115ee12ac68a810716122c0406384cf0fca0ac474082b90a0a120c14081ff059e0e1c0898e95035e2c1c412829912da0094582838510823c0c27d8f351c5e38dc0a28e891d3a06c41f5800304f2066475f802b005d000e0128f03194a000457b84ab1a2a041c5848b01018e133c3f282b11d020ae42828483050207fc167838702263a540d78299160a2c1c7178e37028a3a2474e81b107d60e141ad8f35104a2c0c420849509f6129457c802d1d523aac4698023005624b41a6843f032e000c227804b0622154c0328094805f267c478800e805b2c9c0078ebf11e100ae57f8ab300022c0457b8299018e0e540614025960e20940008b0115ee0a640638b09094a09fc2558af9145e133c3f2896d0cfe2104066802507a63cd46528d15020e0ac474082b90a0a120c14081ff059e0e1c0898e95035e13ec57f84db0bda35e42ea8d63116e369c7178ebf1c6e05147448e9d036200344cf842f037a05ac261815b0b6a3cb40dd8f071e123c046958027191e25643d182e5136a158a013ce2f1d2a390c26580331492))) (q (q (ReplayFast.packedGroup 6 0xde0018aff00aa2bfc0018037009e2c1a02acb05012e2c1a027cb0b0e2a002405c40379612135458380011b4e34ac6b183cf05162b6c32b8aff0bda35e40058e2f07da015472183d30e363a5468a8af900062c2c04b8177000e00547818ca51d02041c19487d7004a270442f802307d6004e7178d1515f200dc009804e80ab2bfc14c8b090006031c2208b0716162c2402d800709aa01541b1403787a638bc72188f505121f5c4e0885f0fd23afc01b899f156e0224015403996162dd2017c037007204e2014cf251e4e100450a802e802b09c413f800316160d1c4208097154e2c2408686eb14fe00544d789530d4e00a43238bbd158e114c1d78a2b037e1fcc3ed809106ea154c21f815f0fd60cb409d40298dd629fc014405f8c0e124202eca7d0145016649e805880b72c2c4b680090a62180c10c80b880ab25b4298809d00a9013e1e98e431d7e00e44cf87d7009e00aa021cb09147e081442f83d3004d00f642f8a3f004d00a641180288063254c27f4027804e26243f48079006100ee721865d10be00ea018ca4d036e00c201dc3d30fd100c601d803d006100ae7898a170e6600ac1f2817b0076010c41c89851e05015e1e78192809b16dc28f40238cc201cc2e6804c8043358c02d400f896a003c28280211026008a027c9c1155d013674087e88097003c03a40279d2a009a023cb0b0316015a022cafb05721bb2021cf2f16bd00f6796818280773cb45af402b9e6a0632013c59d035d009608981ae804703ac157402195720aba00cc7a70045005e00b80188037009457f4015802a2bf2008cb0b14fe1bac01e400f817a2bea006caf507ce3cd457e807f160200440fc8aff001a1d440cd819700560f4c7218da71c5e323425a8d6300b60fb438d834f05162b6c51f8b410bda35e45ac85d515ea2bec6958027056238dc05a825d004238bc0158e431b4e2bf403f8b01002207e464684b51ac60d3c1458adb147e2bec6958027056202d471b825d16123cd4006819b032e0f4c02d83ed0e362d0457f8b590baa2bd458386891566139c06b85951d7e003c57f8ab3011e273c4588067003626ac780400f960a0e14213820b001e3a54027402195f234543de88510cf2005417785651d022adc0368e89149201cc5d88b0709ce3afc420899f00ee10bc0de8f13142e3cb42da802114aa2552007c00909790036015800d08a600440078b09070a01fc5808b5915ea21044b6802315f217c413c84fd160d008e4b6884108a62c24213841b06f2222c4128b06801b2c0403f801115fa07e457f8af50ae6163c0068af90a5e1ef44ac896d160e17e44128ab3049a245a006c011160201fc0fc8aff001a008c583400d95ea01fc2ea8afd005600445808b5903f2003c58483851156213401d819d0b4a06543048aff0b1e1d4c18f83d31c86369c7178c8d096a358c02d83ed0e360d3c1458adb147e2d042f68e8106522c044b68b09070a2d64213841b1d7e22ac4268f3503f235e457f8d631b4e175425a8afb1a56009c5838f13056220945598769016a1d7c355880d1d12187436280730b76187c0f18a4915822ec4006403b92da256457f8aa909fe252c1688a550b82010a007cb0100fe004457e81f90baa2bd4582800f108200ea007c8411d02003c025802b1b4e2bf403f8b01002207e464684b51ac60d3c1458adb06523cd457a8b051e020f4c7218e2f00b60fb438d8a3f1682114c5ac8439028e02d475f801a8077257c57f82c1008d003e025802b07a6390c6d38e2f191a12d4580807f0022358c02d83ed0e362bf40fc834f05162b6c51f8b4115ea2c141948f0115fe17b46bc8b590baa065402286090f7a2be468b8147016a3a240078bb100762922007cf351d7e003a01dcc8d0075003e039899f00da0fac3698077001d012e582802b00fe004423e8b0115fa07e457a8b590baa0134420804a809b2bfc554804505a209fc14b84a50b82071a025c95912da02bc16086b8808b15cc4714043915e041201dcafb1a56027a008caf50022017c00ec95909fd00460088b0b15ea2bf403f85d50f7217142e4894f0dfa2c1a008c07f0baa2bf4015884115ea2564585896d0b3e2c1c5528009009a3c0c22a846d1e6a2c2427f8ac3158e20941568ca51d7e3a046d38b0107a6390c64684b515f634ac0138d630a0a2f1c15d8adb0e360ca4089806d13120074008801d1d0200ac1e98e43191a12d457d8d2b004e141457a8b0b16120ab457b8d631b4e0aec38d811316062f1c56d832900da35b4580896d12b2210414c80cf160e2a9403f85d50b3e002422a8457093e2bf40268f0308da3cd427f8ac3158e329475f883d1e2600ec57d8299104a25b442081ab036a053c07c817d105a0f1c256848c8077345c17786f5016a3a2403980450086283403b803b0371004657c8d150a5e141c177803b01e6197405a8e8900e6267c025807717620044461827b080e111c524806506f21a4c30f401d9d7e01fc2ea8afd0056210457a8959161625b42cf8b07154a00240268f031d020f4c7218c8d096a2bec69580270a0a2c241568d631b4e0aec38d8113178e2b6c194806d131235b422a846d1e6a13fc5618ac7194a2c0457f8d79163e17b405a8e8900e6267c02580771762292402e8afd15fe17b46d3802b1d022bd45858b09055a2bec6b18c8d096a34ac0138d6d163e) (ReplayFast.packedGroup 5 0x2c0c53f846b000209cc456801904ca1c1c583400f92da20ac412820b08a613044454007818e17741ec8af6800b2c1c0078005000e2c12002c003000a2bdc00a8e2f0022001457b800316160ab46478ebf19460ae40078b09000213546b1834f14822b1c5618e43002600846d383ed07a61c6c4bb884100f60a4c5528007104a00247818d2b008a23b456d801b1d020ca474a8177054e00942738455131211b400b8273107a033c78989510086021412a819080372c2c55289fd1376115200bc2b91ac60d3c695804511da2b6c1948e431c5e28fc6bd87d71d7e00841f683d30e362c2457c8d15163a00bc789803b10be01cc013899f0052021c015401196120014000800f15ee000c00884d5002b24dc2eb89370ba602e2008cb0908820042009c00316162a9c0028af70b2e0f0a008c8d506c607d40fb8606801f001457b8aff0b2e000c5858aa70785002e5858aa70dd60f6c4a989bb01261152002c00b000a2c14583800780062c2c53e8b09001e29041fb4005960e002c58480c700020a6400288cd03ee07d445c84d500062c2c13988c9107a358c6d384b3007201247818e8100be25b47218b0b1336266475f82731a56015c1e780c7161238bc01983d3108200744f483ed05121c6c6478a0b002e3c4c5e38bb315822b6c02683290079001658380050006016a002cb070016031c0008b0909aa00b414c826903ee014c0018b0b148234ac6d380051e26003c781801107161bf47408e9502ee001a008c0030002369c14c800b161213545858a4104d2031c01680051a563c4c0fb8053104a0024552884112da195c13f8011000600046d3829900162c2426a8b0b04d2031c01680051a563c4c0fb805314fe3a0474a8177000d004632384551d2a05dc1e1820f04320a340e288e113423a04003400f80ba2c2a003cd6300ae38bc1f683d31c861c6c1e78af91a2a23d400d8adb065200946bd8ebf005e262442f8043004624fc5478012800b002c063800116121354016829904d207dc029882500062c2c004884112da195c13f8a41158e2be41a3821f002a022c28188911126003c53b829f006a15f444888950e2a05dc003800508a6162c2f485eb025e0f2c1b68658801f225413f8b0b00a2208c1f084550ad6114a005cb071a562bfc2f68d79001600046d38e2f07da2c2401b800316161bac45c8099160a13540088e81007e127c78180411552031c14c88cd00fa3afc26384cd04e622dc023899900b227a46478a0b194a2ecc007804b15b627042a6851b02ca013c06382991612110431384b9091214f4040860700de007c4ef404f9c8625b41e9884110be005c5608f13004d)) (q (ReplayFast.packedGroup 2 0xc26a803080072c1c0018b0b000a2c0c0038aff000223542ea896d0f721bf424c82190011001e0018007012e2c1a004c00908a9001e0018b0b0dd600145818a7f007e0014581895300062c2c58286eb14fe2c240008aa908d62ef4420800700222be4583800b15ee195c411800f02fd00460018b0b000a) (ReplayFast.packedGroup 0 0x57e800d00062c040008afa80072bec0028b031612))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000884a000000040000000000000000040044010000010040000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000884a000000040000000000000000040044010000010040000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000884a000000040000000000000000040044010000010040000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 52, 76, 86, 90, 102, 174, 205, 207, 210, 215, 219, 234] 0x4000884a000000040000000000000000040044010000010040000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 105 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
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

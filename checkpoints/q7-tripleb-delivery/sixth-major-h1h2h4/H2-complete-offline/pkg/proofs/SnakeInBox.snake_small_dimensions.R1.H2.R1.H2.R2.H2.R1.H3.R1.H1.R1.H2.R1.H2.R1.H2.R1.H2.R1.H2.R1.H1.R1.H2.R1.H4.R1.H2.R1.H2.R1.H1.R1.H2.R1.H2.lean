import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xd619431843) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x108133) (leaf 0x1ea3545a895)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e634c59873)) (.fork (leaf 0xfa1d439855) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xdfdb824c)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61b43584b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x1ce2dc548a7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x610a212422843084)) (.fork (leaf 0x1962ac45883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xb215422815) (leaf 0x12e82c)) (leaf 0x1ca354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1ce1dc33827) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb355f2bc)) (leaf 0x3785f09f1342584701e))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee39c5b877)) (.fork (leaf 0xfa1ec3986b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xee1d439853) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xd2d9e33a)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xea1941a825)) (.fork (leaf 0x1aa25449815) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1318b2)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 7 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ca1a432825) (leaf 0x13683c))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ea3946a8c5)) (leaf 0x3705e09d1342504601c))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1dc39867) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xe45c1380)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1da1b435865) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xcb58f240)) (leaf 0x1622b4558a5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1341680d)) (.fork (leaf 0x10d18f) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xff5f73ec)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fa3746d89d)) (.fork (leaf 0xf21a433849) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xbc5712e0)) (leaf 0x1c629451883))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023c470881)) (.fork (leaf 0x18622c41803) (leaf 0x14a864))) (.fork (.fork (leaf 0xe214426849) (leaf 0xf1ddc256)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1e61ec39853) (leaf 0x13d673282))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12581a)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x10ae0e41a)) (leaf 0x1ea3746c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 22 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xe619c31823) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ea3945a8a5)) (leaf 0x1b62ec4d88b))) (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d432835) (leaf 0x146685508))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ca38c62865)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13d84a))) (.fork (.fork (leaf 0xa611421803) (leaf 0xc758730c)) (leaf 0x1d22a452889))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfcdf225c)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c23746d8d5)) (.fork (leaf 0xe21a433865) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x11b806)) (leaf 0x1822844e899))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x10ea1b)) (.fork (leaf 0x1021f43d85d) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee5d5254)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1d239c54869)) (.fork (leaf 0xf61dc39833) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xee1cc1b833)) (.fork (leaf 0x10e195) (leaf 0x153876))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x108e0a264)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1be3746d89b)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x118629450))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1d239c728e3)) (leaf 0x1be2fc5089f))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x10e1f5)) (.fork (leaf 0x1021e43b869) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c53867)) (.fork (leaf 0x108a0f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcf597242)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x13e25c0f817)) (.fork (leaf 0x16228448889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1025fd3f8)) (leaf 0x1b635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf21a432849) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc05792f0)) (leaf 0x1ca2d4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x5702e)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x2023c4748b1)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xdcdb2362)) (leaf 0x1ee2e45b8b3))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf61cc35863)) (.fork (leaf 0x1b22e44c889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x10de14426)) (leaf 0x1ba35462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 15 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xd619c31843) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xbe0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ea1d439865) (leaf 0x145683504))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe0dba24c)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1d2394718a5)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x11f88e)) (leaf 0x1722a453889))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x19a2b44688b) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x398370680ce18823026) (leaf 0x11de34270))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xb5563234)) (leaf 0x2f85009f1342584701e))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x2023e47a8d9)) (.fork (leaf 0xf61cc3585b) (leaf 0x148860))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12a8a4)) (leaf 0x1fa2f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1408d0))) (.fork (.fork (leaf 0x104147) (leaf 0xd4da2246)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xda1ac1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x106605262)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 47] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 13 7 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 1 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1b23544c859)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11762744c))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ba36c6a8d3)) (leaf 0x2f05009d1342504601c))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5250)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1da1b43584d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xca13424845) (leaf 0xcd593242)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xba1540e815)) (.fork (leaf 0x14224447889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x130830)) (leaf 0x1da3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1d21a433829) (leaf 0x125643484))) (.fork (.fork (leaf 0x10213d) (leaf 0x11d80a)) (leaf 0x15a2a4528a3))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x87)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe615429843) (leaf 0xf3de0258)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1da3945686d)) (.fork (leaf 0x1e61cc29833) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdbdb035e)) (leaf 0x1722d44a835))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd219c32863)) (.fork (leaf 0x1b22644b889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x10ce12422)) (leaf 0x1b235462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(prev h 26 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xea19431845) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x17a2ec5a8b3)) (leaf 0x1ba2744a88d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ea1d432835) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xe35bf37c)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da39462865)) (.fork (leaf 0xe21b43582d) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x120890)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x19222424809)) (.fork (leaf 0x11218d) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xfe5f525e)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1d21a433865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb956b236)) (leaf 0x1c22844e891))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1021fc3b83f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe214427811) (leaf 0x12b8a6)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1f23a472869)) (.fork (leaf 0x1e61dc39833) (leaf 0x13be70280))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd85a9248)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4c897) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x109e0c416)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 78 [74, 70, 110] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 25 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1be36c6589b)) (.fork (leaf 0x1ce1a433847) (leaf 0x1378be))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xb155b2b4)) (leaf 0x17e27c4b81f))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021e434859) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129822)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021c434831) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x107145) (leaf 0xd159b244)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2644a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1035ff3fc)) (leaf 0x1b6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce394718c3)) (.fork (leaf 0x1d21a432829) (leaf 0x128649276))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x11e88c)) (leaf 0x1ca2d4568a5))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xf7de825a)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ea3cc59873)) (.fork (leaf 0xf21d439865) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x12689c)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1762744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1348b8)) (leaf 0x1ea35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1c61ac32863) (leaf 0x11161b268))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17627c4d893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e07c0d817) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xea1cc32855) (leaf 0x144e82286))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe05b924c)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e639c718a3)) (.fork (leaf 0xf61ac2582b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4d82302)) (leaf 0x1ce2dc53827))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x640a813024043084)) (.fork (leaf 0x15a2744688b) (leaf 0x14c868))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xfadee25c)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x138840))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb4561234)) (leaf 0x3785f0a013e2684b01e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x112a23)) (.fork (leaf 0xfe1ec3986b) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xeb5cf252)) (leaf 0x1fa2f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xf61d439853) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x123896)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 31] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 13 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 1 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b235c64859)) (.fork (leaf 0x1ca1b432825) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c668cb)) (leaf 0x3705e0a013a2684a01c))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4728d5)) (.fork (leaf 0xfe1dc33837) (leaf 0x14585a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1b43582d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xca15422843) (leaf 0x121812)) (leaf 0x15a2ac5288d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xbe13c0f80f)) (.fork (leaf 0x11518f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xffdf83ee)) (leaf 0x19a32c6288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3546689d)) (.fork (leaf 0x1d21e434867) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbd5732e4)) (leaf 0x1c629c51883))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x85)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12c828)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1e61cc31853) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xdb5af24a)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xf61cc2d853)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10c611266)) (leaf 0x1ba3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 26 3 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe61ac31823) (leaf 0x11462126a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17a2ec568ab)) (leaf 0x1422744d895))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1f23d4798b5)) (.fork (leaf 0xea1942a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xe2dbe37a)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da3a472865)) (.fork (leaf 0xe21b435865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xc8589310)) (leaf 0x1d22c454889))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12f82e)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xd219c32849) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xb8569236)) (leaf 0x1422744c821))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0xc214427811) (leaf 0xeedd63aa)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1e23a472869)) (.fork (leaf 0x1e61dc39863) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd212423809) (leaf 0x124898)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x20230440841)) (.fork (leaf 0x16e2644b893) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10960b414)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(prev h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 6 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x118e2a452))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1ee3cc738e3)) (leaf 0x13e26c4b88f))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e43b839) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xe7dc8250)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1021c436831) (leaf 0x13666527e))) (.fork (.fork (leaf 0x102145) (leaf 0x122894)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x102dfe3fa)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x116a2b)) (.fork (leaf 0x1d21e434865) (leaf 0x13b846))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xc157b2f4)) (leaf 0x1ca2b4548a5))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x108153) (leaf 0x12d8aa)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdd5b3364)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x10218428821) (leaf 0x10e615428)) (leaf 0x1ea3746a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [110, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3646b897)) (.fork (leaf 0x1c61ac33863) (leaf 0x13583a))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x17e2ec4f89b)) (leaf 0x1b627c4d81b))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ea1d439835) (leaf 0x145e84506))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x12781e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da39471865)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xc6d8623e)) (leaf 0x1622a452889))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12620c09803)) (.fork (leaf 0x19a2b44888d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xfbdf03de)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb6565234)) (leaf 0x14227c4e891))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023e46c8b9)) (.fork (leaf 0x104a07) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xed5d3254)) (leaf 0x1fa2f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f23a473869)) (.fork (leaf 0x1e61d439833) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x10c147) (leaf 0xd5da4246)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x720dc1a833)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x107607262)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x10e1d9)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1be36c6b8d3)) (leaf 0x14227c4d897))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x10c177) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1de3a4738c7)) (.fork (leaf 0xda1942682d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xca15426845) (leaf 0xce595242)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xea1541a815)) (.fork (leaf 0x14224446889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x104159) (leaf 0x101dfc260)) (leaf 0x1ba3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21a432829) (leaf 0x125e44486))) (.fork (.fork (leaf 0x10813d) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x4f01e)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xf4de2258)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xea1cc32863)) (.fork (leaf 0x1b22644a889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x10d613424)) (leaf 0x1ea3646a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(bitC h 43 1 0 (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 26 5 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xda1a432845) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x1ba2744681d))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xf21dc39837) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xe3dc037e)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xda1ac3284d) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xca58d240)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xba1340e80d)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xfedf63ea)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21a433829) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xba56d236)) (leaf 0x1c22844e821))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023fc78881)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf0dda256)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1d239454869)) (.fork (leaf 0x1e61ec39863) (leaf 0x141852))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd95ab248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xa213c2684b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x10a60d418)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1ce19c31827) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xb255d2b8)) (leaf 0x17e27c4781f))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1021e42c839) (leaf 0x14785e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xe95cb252)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xd1d9c336)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x151872))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x103e003fe)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce39471863)) (.fork (leaf 0x107169) (leaf 0x12964b276))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f23c)) (leaf 0x16e2a4538a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x79072)) (.fork (leaf 0x19623c45883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xf8dea25a)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e638c69873)) (.fork (leaf 0xf21d439835) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdf5b724c)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3345688d)) (.fork (leaf 0x1762744d88b) (leaf 0x2b3))) (.fork (.fork (leaf 0xce19431843) (leaf 0x110619268)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 0 5 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xd619431823) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1762744d81b) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfa1d439835) (leaf 0x143856))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xdfdb836e)) (leaf 0x17e2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e639c718c3)) (.fork (leaf 0xf61b43582b) (leaf 0x13c848))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xc4581300)) (leaf 0x1ce2dc538a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2402803004003004)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x12e8ac)) (leaf 0x1ca35462845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1ce19c23827) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11a804)) (leaf 0x3785f0a013e2584701e))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c5b877)) (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x13866927e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x123816)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x105603262)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 13 5 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1b235c6a859)) (.fork (leaf 0xda19422825) (leaf 0x1368bc))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1ee39c6b8c7)) (leaf 0x3705e0a013a2684601c))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xee1cc33837) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x128820)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1b43584d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcbd9031e)) (leaf 0x1622b45588d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x11018f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xffdf825e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf21a433829) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbcd722e2)) (leaf 0x15629c51883))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x5)) (.fork (leaf 0x18624c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb615429843) (leaf 0xf25dd256)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1e61ec39833) (leaf 0x13de74282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12589a)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x133836)) (leaf 0x1ba3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 7 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 22 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xe61ac31843) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ee39c5b8a7)) (leaf 0x1b62ec4d81b))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f23d4798d5)) (.fork (leaf 0xfa1d42a835) (leaf 0x144858))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xe2dbe24e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ca38c52865)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc7d8830e)) (leaf 0x1722c454889))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x12222408809)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfcdf23e2)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c23746d89d)) (.fork (leaf 0xf21a433865) (leaf 0x139842))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb7d68236)) (leaf 0x1c22844e899))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x110a1f)) (.fork (leaf 0x1021f43d83d) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb212423809) (leaf 0x124818)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1722dc1c837)) (.fork (leaf 0x111195) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10960b264)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 14 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 6 6 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1be3746d85b)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc728e3)) (leaf 0x1be2844f81f))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021e43b859) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xe75c738c)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ee39c71867)) (.fork (leaf 0x1021c436851) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x122814)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x4207c0e81b)) (.fork (leaf 0x12e25449883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x102dfe260)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1be35c4f85f)) (.fork (leaf 0xf21a432829) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc0d7a2f2)) (leaf 0x16a2b4548a5))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x5d03a)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0x101153) (leaf 0x12d82a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1ee3d479873)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x2023c440871)) (.fork (leaf 0x13e2744d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x10e615266)) (leaf 0x1ba35462855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xd619c31823) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0xea1cc2a835) (leaf 0x145e84286))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xe0dba372)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d239471865)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xc658523e)) (leaf 0x1d22a453889))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11620c05803)) (.fork (leaf 0x15a2744888d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xb5d64234)) (leaf 0x14227c4e899))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e4748b9)) (.fork (leaf 0x102a03) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xecdd2254)) (leaf 0x17a2ec5683d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61d439863) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x107147) (leaf 0xd55a3246)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1aa2744a815) (leaf 0x1528f4))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x106e06262)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 13 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3b03e0700d91a83204c058)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x3705e0a013a2684a08c))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x108177) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe65c5388)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c718c7)) (.fork (leaf 0xe21b43284d) (leaf 0x13466127c))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcdd94242)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13a2540e815)) (.fork (leaf 0x16224447889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1308b0)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xe21a432849) (leaf 0x125e44274))) (.fork (.fork (leaf 0x10313d) (leaf 0x11d88a)) (leaf 0x1ca2a4528a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4e01c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf45e1258)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0xdc5b124a)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0xda1ac32863)) (.fork (leaf 0x1422644a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x10d613266)) (leaf 0x1ea3646a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 26 5 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c23646b8d5)) (.fork (leaf 0xca18c22825) (leaf 0x114e22442))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x17a2744a81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xf21dc39867) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xe3dc024e)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea39462865)) (.fork (leaf 0xfa1b435865) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc9d8c240)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13e2444788b) (leaf 0x168eca592))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xfedf625e)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xe21a433849) (leaf 0x12263d272))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb9d6c236)) (leaf 0x14227448821))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf05d9256)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1d239464869)) (.fork (leaf 0xf61cc31853) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd8daa248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xea1942a845)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x10a60d264)) (leaf 0x1aa34c62895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 22 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 25 6 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be36c6585b)) (.fork (leaf 0xce18c23827) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb1d5c2b6)) (leaf 0x1be2fc4f88f))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021e434839) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021c428831) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xd1d9c244)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x103e00260)) (leaf 0x1e636c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ce394718a3)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x10413f) (leaf 0xc2d7e23c)) (leaf 0x1ca2b452825))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x7506a)) (.fork (leaf 0x15623c45883) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xf85e925a)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1ee3cc71873)) (.fork (leaf 0xf21d439855) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0xdedb624c)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1b62744d893) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x10fe18268)) (leaf 0x1ea3544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 0 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xe61ac33863) (leaf 0x11161b434))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1b627c4d893) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0xea1cc32835) (leaf 0x145683286))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe05b9370)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1d2394718c5)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x11f80e)) (leaf 0x1622a453889))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x19a2744688b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xfb5ef25c)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1388c0))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xb4d62234)) (leaf 0x3785009f1342584701e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x2023e47b8d9)) (.fork (leaf 0xfe1ec3585b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12a824)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xf61d439833) (leaf 0x140850))) (.fork (.fork (leaf 0x101147) (leaf 0xd45a1246)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x105e04406)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(prev h 13 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 1 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ca19422825) (leaf 0x11762726c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1b235c6a8d3)) (leaf 0x3705009d1342504601c))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ee1dc33837) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xda1ac2682d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x121892)) (leaf 0x1da2b45588d))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x7a0d40e815)) (.fork (leaf 0x12223c46889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1005f93f0)) (leaf 0x19a32c6284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1d21a433849) (leaf 0x125643274))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb615429813) (leaf 0x12c8a8)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1da394668ad)) (.fork (leaf 0x1e61cc31833) (leaf 0x13e675282))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdbdb024a)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x20238440861)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10ce12266)) (leaf 0x1b235462895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 12 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 26 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xd219431845) (leaf 0x114621440))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1722dc5a8b3)) (leaf 0x1ba2844e81d))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xda17426845) (leaf 0xe35bf24e)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xe21b43584d) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x120810)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x15222414809)) (.fork (leaf 0x10f18d) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x12f8ae)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xd219c32829) (leaf 0x12163b272))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xb8d6a236)) (leaf 0x1822844e891))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12b826)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd7da8248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xba15426845)) (.fork (leaf 0x1ae2644b893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x109e0c264)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 14 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6585b)) (.fork (leaf 0xd219c23827) (leaf 0x13783e))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xb0d5a2b2)) (leaf 0x1be2fc4f897))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e43a859) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ce38c53867)) (.fork (leaf 0x1021c434851) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x103145) (leaf 0xd0d9a244)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16a2644a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x1035ff260)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e639c728e3)) (.fork (leaf 0x1d21a432849) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x11e80c)) (leaf 0x1ca2d4548a5))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xb215429845) (leaf 0xf75e725a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x12681c)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1b627c4e89b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134838)) (leaf 0x1ea3746a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 79 [75, 95, 111] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xe619c31843) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da394568a5)) (leaf 0x1b62ec4d893))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x12789e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ea39471865)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x12de54278))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xc758723e)) (leaf 0x1722a452889))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x14620c11803)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfc5f13e0)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb6d66234)) (leaf 0x14227c4e821))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc214427849) (leaf 0xeddd4254)) (leaf 0x17a2ec4e83d)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d239c64869)) (.fork (leaf 0xf61dc39853) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd5da4346)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xea1cc1a833)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1328b4)) (leaf 0x1e635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11862926c))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2844f897))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x3e83f07c0f51e43505a074)) (.fork (leaf 0x1021e43b875) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe6dc638a)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d239c63867)) (.fork (leaf 0x1da1b42682d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xced96242)) (leaf 0x3b0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x16224446889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1025fd260)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1d21c434865) (leaf 0x126645274))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xbfd782ee)) (leaf 0x1ca2b4528a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5602c)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xf55e3258)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x142854))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xdcdb224a)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0xee1cc33863)) (.fork (leaf 0x1b22844c889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x10de14266)) (leaf 0x1b23544a855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(low h 122 [121, 124, 126, 106, 90, 58] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xd219422825) (leaf 0x115623444))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ba2f44e81d))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc72875)) (.fork (leaf 0xf21dc33837) (leaf 0x14968b514))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe45c124e)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xda1ac3282d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xcad8e240)) (leaf 0x1762b45582b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x13a2340e80d)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xff5f725e)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1d21c434867) (leaf 0x12363f272))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xbbd702de)) (leaf 0x14e29451883))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e478881)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf15db256)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e23b4728ad)) (.fork (leaf 0xf61cc29833) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd9dac248)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xda1ac2684b)) (.fork (leaf 0x16e27c4b893) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x10ae0e264)) (leaf 0x1ba3646a8c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1ce1dc33847) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xb2d5e2ba)) (leaf 0x1be2fc4f81f))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1478de))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xee1d439863) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xd259d338)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x131832)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e6394718c3)) (.fork (leaf 0xda1ac3182b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xc357f2fc)) (leaf 0x1ce2a4538a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2102202402803004)) (.fork (leaf 0x19626c45883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xf95eb25a)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1e638c59873)) (.fork (leaf 0xfa1d439865) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdf5b736c)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1ba3544e895)) (.fork (leaf 0x1b62744d88b) (leaf 0x2b5))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x110619430)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 79 [95, 111, 15] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 13 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25ac42f86010c41028e2f380a287d70fe424642e985d20b8c13343e9885610cc05a845504d50f3e4b8817705710e4e1778392844f203c1138814877f24ec38543bd924224121dcc78b101d0ed640b8a2310290ece0e68970876324644758956875b220c4428268875724dc4be43a98c4a25aa1cfc86910d626221ccc81d07310e7642b885113110db61b6836f04cd08c6118880307332084136439385d6099a1c4c123024a09aa1b3c7b30f6e09a2118c9750ffe08c4401436386ce0d8c133438786d60da4133438587c20f9c1c1c7b110910dfe1a2834b04d50de66fd8e0a85970b2c62f4375859631721b9c2cb18b50dc61658c5886a30b2c62b428d851a2dc21a7c28d16dd0c961468b6c86470a345b54321851a2da2148c29116c50c761488b60862f0a445af431385222d72188c29116b50a5614a8b4486070a545a14301852a2d0217fc295167d0bf614a8b3c85ef002c59a42f1856e2b72172c2b715b50b8615b8ad885bf0adc56b42dd83262aea157c2af15550b6e1578aa885670acc54e42c785662a6a149ca8d058e0a4c53f42d9858e29ea16bc9650b9d0b564b28592858b259c16240a392ce028a169c2e709210b4608c896c859f31d43c78c768597314c0008c54857307244b842b5810e01f214ec32700ba0cba14ccab3156a025e2e5809712e90a5659c827b16750a465ab8b5902f325c40bc868512f10a3e5a389bf16910a365b2828116cd0a2e301897282072c945918af713722be207acb0d01ea2c3a005c00b163e2c34587819500160a5c15b8b1f02062b3456e8aef00160adc0c98b1f02062c845828b0715ee2be45758adb05962b2a0cacae1136e2b8a081cb0f161a2b0c4d88ac480170b3c08182b715be0a5c56882b515820abc5588195051a0a3c14882950516002c7048e071481002e0058a4e85170a2c52e42958532299a148c29514e90a3e1488a84851b0a3454a4195853a2a8a081c2b7052e064c15782b315e62bd45708ae315ba2b345678ac3158a2af45558a9d02060a4c1478a7d14fe29e4536819514d5040e5468a871512040c15c42cf856e0a5c0c98b0916162bdc57c82c915de2b7456782cb95762acc4d58ab485932be457b8ae1136a2b8a163c2c714d209cc53542c7851e29b215cc63512d90ade569827f15a90a5e0c982b5157d064e15b82b9052e0a4c1478a8f15222a2453e8a7f14f229b40c98a6a85730acc54f42b7855e2ab215ac2b505660a7455042b5855e2aba159ca9700062a62157caa504f22a9a14ec28d052e2a4a146c291051a2a0a148c295052229ca14ac299052a299214cc299053a381c7028a3e853b002c52642998516296a14bc28d05262a02146c291051a29c2148c2950522298a14ac295052e38147018a3c852f002c525429585162962149c28d051e29ba146c291051a2982148c2910526380c7008a3a8527002c52442918516295a147c28d14be0a3c1488dff1bfa28da148c00b14890a3e1458a52851b0a341478e011bfe28e2147c00b148d0a3652a828b92ce2942005c9631485002600489f900150a2600489f700150a1e00489f500150a1600489f300150a0e00489e70015001e00489d5001500160028999000d0a060028997000d09fe0028995000d000e0028993000d00060008991000509ee000898f000509e6000898d000509ce000898b000509b64b48965130909ae4b38963130509a64b289691301099e4b1896712fd09960058961001108e6005895f001108de005895d001108d6478800a84631e54003422f8f26001a113c791000d08963b7800284431db4001420f8ed6000a103c7650015080e34a800683f71a4c00341ef8d1e001a0f6c689000d07ae343800683d3199400141e38cc2000a0eec65f0005071e2f88006838b17bc00341c18bda001a0dec5af000d06b62d48006835715fc00141a98afa000a0cac5750005064e2b980028323000c2b28000831f000c2b18000831b000c2b080008317000c2af80008313000c2ae8000830f154c00441858a7a00220c1c53b0011060629c800882ff14cc004417d8a6200220bdc52f001105d625b800882d712cc004416987e200220b2c3ef0011058e1f5800882bf0fa4004415985c200120a9c2df0009054616e8004829b0b6c002414985b200120a2c2d70009050e16a800482830b4c002413f85a2001209cc2cf000904de14c8000826b0a5c0004133852a0002089c2910001042e147800082130a2c0044105850e002207fc285001103ce13f8008818b064400240b9831e001205bc18d000902d60c580048167062400240b1830e0012057c185000902b60c180048157060400240a982fe0012053c1410001028609f8000813702e40024095816e0012041c0b5000901ee059800480f302c40024077815e001203ac0ad000901ce055800480e302a4002406f814e0012035c07b000101a603b800080cf01d4000406580de0002031c06b00090186034800480bf019c002405d80ca001202dc0630009016602e80048073016c002402d80b20012015c02d000100a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000801100050036000800d0005) (ReplayFast.packedGroup 6 0x73c4b84447888e25e22f9c44d12f1112e2258978889311244bc44bd850a12f20e5c1cb12e106ee0dd896e8be306d44b7406d800601b20d8c1b112dd06e60dc896e891f123c4bd45ef891a25ea245c48b12f517b613d8666892312444bd45eb8d5e25ba2f4c6b112dd1786355896e8bbf0a244ab45db921625f22ecc90312f9175e39b89728bab24344be45d1921225f22e7c90512f9045e08b896c822b04544b644ed89da25f22e6c64512d916b613c85b48ab719044b644618e7225ca22dc73312e50c06397897285c300242ad42b388b611844c34195860206545968b2f164a2c8c08182e1032a2cb40818b23164a2cbc3278b0f16262bf41598ae105162b8a170c96b025625b45868b1315fa0acc570860d15c506562d682e1161e2c340ca82e1161a173c2d685cd05662bfc57282df03920a6416d82c70b120b6453b899f14f1173e1708b0d0b5a25ac57c8afd0b9a0aca0cacaf715fa065415945cd95c2030c57145cb984615ac61045c99a26143c68a452f92e61d1c29741b3836625ba2e2c2f305f2099a065c97d12721b5c2bc40c98196032413345c38d820e622dcc971034205c415c45b790862894424458b92f6123c24689e10b1516ce20182668237046c4b645b192f6123c4f0848c8b13162454542e185c22c5a234c4691b9d16be2348dcc8b5b0b8458c429985322ada0e4c1c9158d0d7e120823f04d60aa41af832e8437085c4e0821a869b331c1a68cc88b572fdc38f8bf88b53344c4118d148b4f09dc43785a58c7e045a2d1c85f0a5221143cf82688b430bec17a88448b3f30e413b8c368b3b30145fb89d317f1166e4b580e51366038a2cbc85b10aa0b9c19345958c161cba2c9c7410e61162e17d8842814f0cbc4ce832a8143029c05082b8890f0ab41c641d183a225c21d0c2770eb625c44b6805505710d760b9897085ef123c4ef848685cb0ab428a842a85bb207c40d8988859325ac076899d01d10ade48487b512e90a5e0cb849284ef25cc14b827712e10a5e3b0896c852b1794320429182c214f2147c3a1104625d2146c3ff093a10aa0c9c6810e321c3a07ac7bd0f7209a2078ccc706ba3322066c8471452210a005c28f0b160a3414882af16aa0a5417282dd0016064c14b82b7166a2c8c59b8ae1059203c45718ae1164a2c8c5598ab5019a18544b540f195762b3c07a8ae315c22c945918ac3158a03c4316896c81eb2b745658adb15e22c1407a8b1a85bb0b7457582f702062c02172c2f702060b945828b1d00162cda2c5c19f16fd0a3e5c98b910b162e041478b828b170abc5a8831d069e0c0e0cf8b7c855f0c0c2c582e1163a0abc1728b068b172ccc1708b17161a2c3c5988b2513762c8a170c2af16062c0416482b385262b9a157c29305ba2bb2149c2e10b16164c15782b30b120a4a2c9c2991571162e0e48ac88b1325c45448057150d001e6228007188d161e64180051909161664882fb1925142669f886f1a7912866d084a11b4511a62348dcb0a123722234c46912f9160e6f582891bd90bc66f980091be90b9616e8af105e2072414b8acc85bb0b942c1829905b9160e0e48aca85332acc14c896b01262ad20cfcb73033e2dcc4b9869f16e9067e4b78b75033e25ea167cc7718ea0b3c16189788b03090410b857f811e022c4ba885912d515f602483b2839b2fdc12a8bf883932b0c2f38ac4815725c40e480ab039911be6c2846f1b0d0ea631783a88af71ff44ba457992fa240c515890a8aef01bc03982148aeb026c03d821485a70b4c4bd44f189e225f22b9c6ad12dd0d8634f897286bf08f411f824304d60d7c1b089868ae307c40f982668adb0cbc14e84330856054c2b6456f923621dc486456d816a09aa2b5c74b04be25ba2b4c4970946261a2b3c9ad0431159611f81570435158e07480ef0e8e00fc4b74561871209ac01d80ee8abf187c13180e886c3125c1b0832e8abb127c200842a8ab3115422b826a8aaf105420982668aa70cfc1a089a510e625b217dc2fb12f515461bf83288a9f1ffc4ba454d848209aa2a5c2630e6114fe6c288c91b0d14f610a89a704311286250897a8a770bec2464539891e25ea29bccef0fca33c229ac6bf0d762622299c6bd0d862622298c971067a0ecc19c81c9027e02ac13544378fa610da297c9730d361b74398452d8daa1b4c295c79d04d114a63e8879d108911a66e48dcb08d2248c4ba452592e61d6c36b87348a3b1d1c398450f904e2094136450d8a2a0e32280c43d120513ee5d78bc4848b2fdc1228bf889e720645018812823b04744b644ef92f6101c26344eb900e25d226bc819140a205a26ac69b09a319bc33344cb92f6121c4f5848a898f121c4bd44c19b660a146da44bf92da047e138811e8977047c4b644b984da1dec403411992da26bc08c44b799d633fa25acd490506352a257cdd5095d12ce4b986010e69119e2338dde895f119c6ee44a5918623044c444998be616d2244c601109111fe6c284591b0d11a66e485171b95119e6ec82871bb5119636f86dd04d1117e1d68902887b1f3421e444f838e09b2116c179045a0fca220c96b0e8e17d4310443d8f9609a2162c2c508771e3c4bc41c5838a09b221cc42f13b610c21f6c96b0e8e0fb2118c23112e910de3e88268881b1b5c4be43f5850e14fa1f9c6d7077d0fc6277897c87df0a1c1d2853e87db)) (q (ReplayFast.packedGroup 6 0x19ce4b786730d7217a235ecd671af11aee045824904351ad65e78bd68d6704944b646b197ee1c8c5fc41ed8e2207b438541c189d607042a746af813a02ea352c0490395149e49b852712f112f622986a4827b19a42f6413b964a2c8c09d813d04d507960f284bc8d5b342c68e407f80fe17fa355cc610562318a160c2c1053506f62f081bd0bd11aa66b58d7d1b191a9e147826a8d4b11444c346a38e3609b22dfc5bf0b5907164b685e5102a089c0e285cc8d43171c40444b992ea08c41cc85c7097114e64bd849f0a711a7e24f82968a2f129c01f83268753141428b42f792d616f41d482f68d330c0450a86088d2f15ac30446958336099a349c69d0d3609a2348c32913b20cb2268c69b09a11a3e43c887b04d11a363bb86168d17065c4b7874106c21182344c49d09211a1e02d805f01d51a160cb896f06c2147204bc09712d51a0613b860883af25bc0eb803d036919f628585178a2e173a063c2ed018e198a2d9c4010b6519ee0ae84ad055a0b944f484288cef25d428580890719199601b86648ceb0a9414d44118822103c13341b192de12b40ae81b1138e06ca335c1d503ae09aa333c0910719199615684ad064d113622689788cc700d40d1802e8cc302444ba465f90fe220413443d390b60f4c4ba43b192ea21542a742d3893a25ec1fc82d2851321741448753076119764b580ed1352039a314c49d05ce17ba313c08d01d10c966ac8d350649189668b8d268c4733cc684461f99e6341230ecccd19c5001e0038cb68c37328c65b4585994632f21a8c3510b09174e5fe8c10898313045f345c197a62f9a2dacbd317d90c861908bc4833f067c5d04593970e2e822c4c19f17350bfe5c38b9a85b30b643148cf485b30b643138ce485b30b3c3128cce859f001c3118cb8800f0b3c16c82ff000e31a2167c2cf19490b662c482d90c3e30a22c4c5830c3a304a2c1c4d50c362ffa26ac4c10b822fa2260c4c10b6a2f52260c3210b122f1a190c31106422ec2188c19f06222e7215ac27900220e1c15a419f85fa067c5c444b192e6065c0d2859312dd128613d88810dba1352116c5e704ee08b223ec7530512218c475892b12ad09f64a285d2814b09f4052431d896211f2149c29306390a661498b130532160c59542fd85260bf42608b1488d31284234462b894218aa284c5090c55196e6c18d928cb336046c946579b06364232acd811b21194e6af8d708ca3357c6b7464d9a5a0dca325cd0f1a4519266888d208c8f343c690464599d63402321cced1a0119066618cd88c7b331466c463b998a336a31cc323195d161e2c38cb0859730741654637983e0b2a310cc1f0c4118d65fa8c088c672fcc604463197ea302a317cbcd17bd002e0058bbc869f002c5dd431d96260bf2149c31d05262ba218ecae515fd0bc66f182f08607378c6f34195832a2e92163c1951745002e0ca800b174d0abe1638b8a832b18bc181834f063a06541578b528c5f0b1c5c7462d858e2e32178cde505e1119e6eb846688d3371c234462b9b8a11a22d7cdc10b5d12866cf84a08a13367425043759b320dd21b9cd3b06e50dc669c8370896b34dc25a85091a8512d625a8d4e8c533384313cccb0c4b32d4311c2cf19410c8e63883228b0f31cc191431798de0c5a189cc6b0625161663382fe859f001c2c2858718ca0b3c63c45878b0e321a2c2c58519290b2e61982ca8c4330d416542df98620b7a2cfcc2f05bd0b6e61582da86a3309c16c40078c3e0d440038c250b3e30ea003c0071891187e607861d97f6186e5f285c197a216d65e18589975a0c865cc8311833e2e1217ecb290531067e2c1819f06420c445a58b2705f9067e0cf8b768b072c44260cae515f5072653c81c886f329dc0e442f186f20bc42c18df085e30bc46fc437986f213042c18dee89830bc46fb44a1898236c42508da8898313046dd437586ea36bc2508da686eb13046dc437386e614246a34373896a354a1b8c3710a1235121b8c4b51aa10c9619285091a810c9625a8d4c86470c8c19282cf19010c962c38c8e8647161464e4317862e0c8c1678c7e8647161c64643178b0a326a189c313062e0b3c63e43178b0e322a189c58519310bfe17f8313059e31ea189c58719110bfe2c28c9685970b2c17f859f18850bfe0038c5085bf0dd416f859f18810b7e0038c4e85b70dcc16d859f187d0b6e0038c4c85b30dc416c859f18790b660038c4a858f0b1c1928195169e0c5a163c19f16f50a6614c832306260bfc5a64299833e2de20e4c2df03920a6416d82c705b216222c8c591008225aa1f3cd331a620f9c69883d31a650f9e42d8974856f21cc1f3896c82e3141c28c8515056d051e13d81a102e2051a2b7c2790b8216d203ec279010a01f22b3c279017a027c03e4565847e055c2b3856489a309ec26844998ade25f217bc279093106de17b897a836b25bc0da89bd036d046608c811c817709fc05d44f589ea25f2222c44512f11866359896e871b0e344ba461780021dc2143c287129d1556144855481d303a44b546158c4625aa304c73512e5181e39889728c0b20144ba4603900225d214dc00105350fde13d814687170e2c4ba438f871e25d21c8c39112e90e561ca897485070a0c1fb45ff84f201f2071c0e312d503b6076896a81cb03944b540e781ce25aa075c0eb12d500be139802e839f) (q (ReplayFast.packedGroup 6 0x18044b948098f92210a194c93f12f1095e4f284db145a095c2bf884505f6202212bc4df098a084c12d82150106097c4b5897304a2095c12e82b70aee279426d88070da61b54405832909b60bec4044329908a0f4c4bd854505ce0ca240bc7ab193d20364b9845b143a181a405c7910a571e7c29548098e3a25c2194c72512f6129c19481a70bdd201e4b9860904ee1d6c4b8896d00aa045a402c05512e111ee1e988590afe1fcc0418214837725e4455847a837325bc0dd89a103711b264b983011412175a0b7c97908ae05bc22545fb8bf616ec36483a0900705441354801842601e410c47ff97c616ac5f58c008c9b25ac57c864c8df30b1c60c86410b3e12dc18b864719560f9c65f865119aa1954674850919f6119c68586f91a3a12bc354cd2b0b5e0dc41ba87450d5104166be81048ffb1d141b88d2b1a3a342c67d871b19d11fd64268a0b10851abe1c486ae8a9b08fc2a647f392d600fc12d80e28fe315142a087248fd320645028816828711140a1844a8fcf1f0c3e3826887431f1c2f185ac86bb0d741d042e386d20a8417186f08fcb00d419342b3824e04a415983888fbf182c3ef46e789361b9a2cecc070b3a2f8c5f547e390aa1eec390852904d11f7e3e2886d0b6d126649b84988e3f0adc3e285b68c2b1eec38f458f92d6217c2c7861488771eec42c884485870b0c21d432b8656275c194444f83da1c4422788128ecb0eb43b247dd90460fd23edc49d0aa10d7e24e835e890f0f4c42c848712e91e8e05e80bf04cd116622c847712f209ac46787a28fb30f4c42447d78e8a35aa0cdc96f03361a42330c8550cc21ef21e6c529108a1e7c2324283892e15a43a783cd07ba0a0a3eac9d707211f4e308860f04d10ec6048809307611f3608a89b3022d1f062f3880e8f7b0f4c42a8390831325cc30881888f731b5c3dbc93b121d1ece4ba839513520e3a3d7c14506aa09aa28ec9730d2614720c4c18d03121ebc4b947a580aa0cf23c7c78f0ec725c4026833d00c60eca04bc1490ec5024e04980968d2325bc25387a486bf1a4401d835e8f5f1d0434986068aa7154c42447ad8da2248448747a78dae24e448747a5807e06ca2a8c2e70aa11e8e001826c8adb0ab42b6477d8f16185a26ec49d09ba1df23d0c6010c261acc3c3477d85ce1df23cdc87f0d191e163c587848f3301544b641cf92e2073c4d181d08f2f02b410a4795829e1e4e12d82128f23180442f88448f1f0154298478d87a2145a346c79d0d191e1e4b5803b07a203aa3c2c78d08891e0e1e887528efb25c40d085ee8ef70d842f7477786b2261a3a5c2630425016e0598388805b016c01681ce82d71d2c3a380e3007625aa0b4c16902d6261a3b9c97304ee1b5c34c47718f161e342f9476f87a621541c6476d8c22183c29546878c02184c343457d84e20ae20f0c9730d3209dc4b881e10af91dae19f83410aa626942db87698c1625b21f6c96b0b1e0fb23b3c8770ecb24dc48746b38c02182c359896a8ec705040ac843310ee17ca3b0c14b02ce0fda306c2d100e20452061c0c30c1a25b23afc97d0a4e1f142e84759927217623a9c2ad093a0c9a2f8c1b3016217c2059c2130166085a3a8c2a7065d1d3e0938129130d1bee0ac826a8d871274172445f92fa24e422f464d82060bf40958b0c8c73142c1c643af87a60adc1d7884c820b36341ba85ae81e7041407983b286f30de436143e787ce1932192c6fb07ce0c9225ac3e7096918b61bc862c86a31aac1a843138d560c4a18bc6ab062d0b1e3558638855f0de416341c986f20aba0cfc1c906f2067a0cac37903290b660e486ab06f20b6468242cf86f21aac0e482ce800f07241bc86ab000d13061bc81c9098113561bc81c909a916260e483790b11160e0e483790b063042190c37903920c82188c37903920c4217ec37903920bf2081c3790392040a317c00b0c5d14266d5850888d336ac234462b9b5618aa1bacdab06e9194e37d86528ca31bec328437187ce0dc21b9c3e71a5e0dca3a6c6fb1ab51d1637d8d5c8e7f09ac2ac82ab08591cee4b7803f04b606c239cc97b0346131a39bcbf704a62fe239ac975012214541c5473392fa1b5c49d85d88c9f2c943278b228e5f25cc36b89730a4a1d6c50a872e8e6307241bc8b9706411cae1948725868e0d244c347238122024c2a747218f3e1c7e42a884481cf25ac07389a701d51c764bd84a7032e17ba38dc34d19a91c5e37d83e71ac632cc6548cbb19ae33a467d8d0b1a3a34ac1b88d5d1ad61c0c6b38d5b096a34a468c8d0719ee339c38ac34d19a11c0e6d58d7f0dc6196c31583750def119c2d784af0df10d3e3868a170e15002e1bc834f0e062e5438086f700151c0e163800a8e0307645c046fb92f635542028d5686f32d1c0b08b4883931bec0e4859106f11bee4b783790086072237ccde905e11bde1578194808f011c018802e8deb32cc65d43d587960f544c3412b964a04ac59140d981ba03641c6405180a200ce019802e8b9b19b42f041ad8b9a06b42ad40458062011401746f3854a1bc615f829a8ddf05641d3826a8ddb0d4c13546e7892a261a371cd8d1b1e11fc6b98d788dc32ea40f38baa8db72ed414ccb9705fd0a4e0b6844a82070a4c08182988d872e5c1638971176e2ee40ec8b9f17020aba35fcca719751ae65d486b9175507665d481d91755) (ReplayFast.packedGroup 6 0x2ea45d586b90b85008e2bf83d309be13141bc837d004a137c262857f06fa15042a281a702aa03841ab821700e60944124802281c30d5c4f287c90b6e127440482fb098a137c2bf837d181a15042a283d3034e05745c08155042e1604128824917c603844ba885912d60b2401a806b04ce0a8c392832e804b00941ab80e2804b0f4c42c8975055a0e2a011c2b710da25b401183d310b221544b580e9017a1e8c24e83930e4a05a2011c975070e0094011811c82d30a8c19741078daa1b4c13440e19b2a13142bf825d020e2be442c83d3084a2be457b89e510120bec3e485b70afe0f4c26284df01360e8c1bb8217030e0964070832d064e25ec2a28168884b0e2c156437992e6026c1bc437d92e6020c1bcc2170ad6203216fc20304d90a0e00f801d002e0a0a12ec5cb12e5041e4f287c90b6e327c5e784df177e2b8c1ad82fd06f22f2c5ed8bef0392164c36d8bc917ae167460c873717d6300460a82df062e32ac31786330c420b1c1bd8d0306d20dac40482fb0afe0f4c0d3801f003a337c2678dd11a4a13846df82db04ba0c4c6788537194e0df442c8cc112d618ec23d83890fd2083c1618cb30e3632ec67486430c8e0f9c21283510ba617043988107161d11ee4f287c90b6e327c5e784df177e2b8c1ad82fd06f22f2c5ed8bef0392164c36d8bc917ae167460c873717d6300460a82df062e32ac31786330c420b1c16d8313194e330431d837b04ba33c442c896b06fa340c1b4836b10120bec1e981a719be133c6e88d2509c236fc58687310b82174c1a8858519ae33a4321864707ce1092141c54d0d5d041e4b982fb07a61d6c141855f020e043419c4425993e32cc1a6861b19a218746738cf919fa34346838d1d1a3234ac6948371096a1d143a686531ada1c0c0aa8d6704ce358c01a8425064d0dee68983a71a290d6e00f801d164a2c8c09d812d12d6193c4b6425d9a0627943e485b7193e07245718737179e337c26f8bbf1a4a0bf41bc85930db62f2c5e48bdb17ae2fbc2ce8beb183230042cf8c15062e0b6c6558313194e33043fe8cb313ca34943e485b709be0da41b5880905f6069c26784e11b7e131426d834d193e1cdc5e78bbf03922b8c17e85930db62f245eb8beb1802305416d8313194e32ec6818cdf06f22f2c5ed8bef0b3a30642cf8317195618bc31982cb058e330431d84b70c8e0f9c32983d31ba233446738cf71a0e346469484b50e9a35b40aa82ad0e06099c6b38d63084a0c9c1ad857f07a621641c5809b042e1d5412e435b806a25aa12ec77b1019069e26f84c504ba069c26d896f100225ec1ab83610c510d5e4b9856b064b116c50e8606850725cc304845b0daa1a4a12ec4c509be0c9426f84c5010615dc4b9860b0c2625b412e82b7023604744d1897084bb131426f8577010627944b9860b0c262f3c39b8575034e01e4128824904822f8c10981870b9615ac12e860115f225ac308860f0f9221341e9828301d50c9629e896b0c0225ca169ccc706b63322167ccc906ae331a141c9e50f92337c4b985cb181a09045f18bcf09be2efc5708b0f02060de45e58bdb17de069c5c08083164607240cf86db17922f5c2ce8c190b3e0c5c39b8beb1802305416d8313195a1cc42e085d306a232a466084c50aea01e442682cf0b0a335c674862f0c660b2c2c3863b042615ac0c3824904a2344c2bb84cf1ba234942708dbf09b625ec6ca854508f60a0c68183250f9233c429b87e9049209443c5897910aa0df41bd897b05ce127416987f1065d0c9625b864719f60f9c6858d1d1a560dc43a2865306490a0e3e4884d181a2f8c5df8ae1161e2c8c4b68cdf1ba234944ba8cef10aa327c411828309750c96659861b19a6339c67b8d071a3234a425a874d1ada095c19286250c3e18746638cc906ae0d6c4c342cf87a6327c42a831f07150a0e689810306f22f2c5ed8bef170207240cf86db17922f5c2ce8c190b3e0c5c5f58c01182a0b6c1898cad0c5e18cc16585870e6217042e983511952330431d84b70b0a335c6748cfb0c920f9c6ca897b05ce0d343928cd10506340c6738d0b19ee17bc68e8d071a5634641b88d290e8a12d4329874d1ada095c19286250c3e18744b88b97037e2ea416748258c4a0c92411c96d00aa25c223dc96f12da25cc13486930da6175c4b8827700aa12ea12ec9730c0225ac305896d0c261844307896f12f6151423d8cef19e20df41bd80eb04ba0bec3ce872505060cba12ec2690d2609ec36983870bae008c12e447b9a26303426f8bbf13ca25cc3098ae10c162c3c081837917962f6c5f78b8112de180457c8b230392067c36d8bc917ae167460c859f062e2fac6008c1505b60c4c656862f0c660b2c2c387310b82174c1a88ca9198218ec3e48cdf096e133c6e88d2509c236fc4bd8d9508f632a436987d30f3a32cc38d8c9f069a186c65d8ce919a6187467d8ce70c9233dc1f38d0d0c46347468c8d2b1a520dc425a87450e9a194c6b68257064a1894681861e88f725c42a282fb12da136c02a811d09760f7413b89870bae125c3bd425d84ee12ea12bcd690e05069e26284df034e209403c821304b6208a0d3c9e50f92131426f82571092209c26f84c513ca095c3e485b7109211ec4ba880905f6136c03c82510492084c12e897b0a8a1c94253832b034e162a413c57f0429209629e882392d6)))) (q (q (ReplayFast.packedGroup 6 0xfda331c6d50bc6198a38accb3195232ec38a41b984be1d1c0dc484b97ee214c5fc47c982ba1c5a2d7c5af095d17de42c87b10bed13fe27c84ff130d17de2fb886d10951cc63d8886d0a7d1c5e28c891b08551be63e4885b0df1095e42d82568e07216c38146cd90b61f2438b46af909e1b34398461d8f921872322c7c90c8912de3e484b6833f1b340cf42d98f921b3442786af05b1001e366884f000d1306366884f09811356366884f09a9162636685888b071b34427858286231b3418841038d9a040a27dc84f09f518be427862e8017213c0058bcd17c1119e42d8466895f216c257486f8f92339a435c84f17951c664278bc88def1f2467444f592fa13d44e884ec8d471c64351462b90b618ac37b4219848a2f8a0dcc96f02ae06e405b821890cf300c5e785c090cb246c04889748643213c366858909f61c0419048638496261a430c159018a09aa030c09500c2200a42ec97d0f76136a42dcdd11286374a3e4ccdd0f92337a1f1cbf10b390f6e4b685590c1a0f6c1f184bc90af09dc30443a98a0a25f428c83a9146a1742429c25310a3093c135484f977e2f0436cc6d912e5210621989c1085d20fe2a6821a807b00f42a8483b8fae35f23f2c3d10fc920de1e883308d2b0ab4146419d833a1a522e9c5d306a11f6e135803b0fb520d6156883480871644021896e906b14142194833855a0cba198c03b06612046366896d161e04ac18846ed902628b440846cf92f60ffc2a482ec8c2f09a43f386168c9b0b9c19c414782aa051a17ec6cd05fa1932366cae101862b8a327cbd917d61bb2301c6cd0d9e09a2124c37f04921c922bdc9750af628a430142fd85fa040c3278b0e905f25d442a84ea905b129c245436d8342068c1b6482b8dce1242155c26b05560fa2414c2db18023052391c96b01ce03b41e9872280f70e3403d839485b71abc16d43518d5e0d422cfc6af0b3d18de357863685971abc16540078d5e001a413c3d112e914b63cf852c8df31abc5ee861317de0b2c35a86f88f6f1f143db482392f60fe4404c49f0bdd201e17a84ca900b330438d43bd92fa1eec1de47fd92fa1f142ec47f382b6115c21846b5980a16742d586b482f705f40bd84308fe3000c2ac4405880a25ea3f4cba90d822eaa376c24518010b7e0de82df0bd1140e28185548d13331c66480f10dd913be4bd8689139213ba3e8c3cd0dba1f4a30cc61913fa17a228bc3d310aa145a002c00504d9171e06d80dd064d08c62e382308c4f0e6431385dd07691f2e146849d050702d4219413781160a0a09ac135026e13844bd84910939038e04580e28f370dfc19f477592f205dc222423d848608f44c3475f82f211123aac09d06ed1d3612f85d686830d044d2833e8e8b015419c472b92d6048c12e46db8db617b2379c6830bd91b6e0bc868308891b2e4be87cf0bb1176e28c85050bb51abe611825f184106560ca8b97173d11666c284591b0d03fe10980ff04291aae048825b04262734108469990aa0f4c3de814907191a26203849080a3067402846718f460ad2333c05507c20ce2331c5bd0b59194e4078a2710211946135854d011e01de03b805f830e0cb405d40398072017c0e546439706154c4b78bb3176a07645ca82fe8c6b1dd407a86168c631f2c1dc46298122084a313c39904da1e2440c46258f8a21b4421462197ee093c5fc46138c6a18c45fb8bf917de274c5f145df90aa1eec42745cd92fa173c50f85d48067030c303402f806625bc139802f04d201042e643e78ad21caa1b9c3e70bbd0c4e1b985de85b70b6c18942af855e2eda0cac1951771177e3a2865286471d146b64317862e1aac1918cb08b970c5c6564263862e32aa12fc25f12de098c3aa896a8a631d8c2984411802610422e1c96b024a1e8c07545938f761eb2195c7b50655161e314897a8b0325d428a86668aff148c3af4051817e01421fec3fd0de511ee314897a85df0bbc33142ed92f60bb434442b5801a0ad2207c2f308f50b8e20782e28aeb1f443cd445988f211622b5c69912e5157e366866d0d3617b216bc09305ad154e31685928a7f21642fb88488a6f189c4b54533926e175226dc9210ba1131649d85d0881710242058266896b24dc4bc447b88121bc21b8cd2b06e10d9e1b38269041e2062212c053005d104620886f087831ed449d8814870719c42f6437d9256177a195c9210d961eda174c3e107810a2e42c83828187030c145896a823725b408d89a30239069e1f38650804725c44f287c9034e211417d802312de136c38e42d38a7e25e2167c2cf05a6261a0d3c4df098a069c011896f137a01dc1e9857f0fe6137c26281a7004625bc4de857f042e0924128814f10be21644ba836b070e0ba401b897b0a8a1504253872506550dee1bd85a912e9015e02b897086f321b4424437792da046c4d284ba865b01bc039821684bb25ac04582c882d33464041c74d1a5212d2035c747064900ae5d485331755008e26d802312f60d5c1b086288047137c262807713ca1f240118849056e069c0aa84db12f615142a0802b011601bc041896a805725ec03b8849056e085c03982510492020c39282c90c5201ac42282fb0aa600ac0b4418780f6026c10b41698266099a041c97312f61d1c4038a1d08b60d84314407780ee020c10b40e1900a169a011c97b0046136c1b08628804b) (ReplayFast.packedGroup 6 0x200410d811b0846107c12983b70a761c4c29581c30d06112a016c4dd027a0bec24285c5076e021403e821d016608b407c826b005a03b209ec8cf12da2364039827104de09dc300896b0186138c26984e10a82151402a84dd02be13743dd893b10aa1b5c300896b0c1e184427184c9075a0cac15b83b70a56238c3418713027a214c00186268657184430783ad0dae18044b5833909020b0c45b846702c2140a0afc9790cd209ac0af83dd022212f403e85f30896042c0e186ce82bf19a44b688d904de01543d2897912da0e243d7811d097a08b422540dd85de0a8c4ec82a901ba020413381a10b0d0376061860112d625b417786d709c6132426984e10a82151426e8267010a01f406e827701f20f9a06ec0c30c0225ac4b682ef04ce01f42f3808512760b9c02a87bb01ba030c300896b12da0bbc133807d0bce184430787b712760b9c36b80550f760eb4195806501b60b4415b8631101e1f4c16188e306821e6c126824681bb25e4334838906fe1f6c16882c90f32057c12c80dd101d0f9e2eb825f0591037625e867081b7096417381290712037406d815b07ce11cc21846cf808e099a334c8dd12f1120636b860f0c220eb449c8339027218044b5861101860b0c085846704ce1f4c0d186830de6011c3898851052101ce36788550c0225ac30786110186138c26484d30a821514467896d00aa1eec3db80730cd20bec24083b705a208743e888ea8cd31b3c46785450a82134c26484e301861844307860112d625b403982b111b2183c4b680550186180427184c909a615042a287d112f223744bc893b10aa1b5c4b584d312da01543dd838904d60b4425d8003056e0f741db85e7102a14ac4078399058619a41a0844d0db6017425e88f50e4523ae1c487f312f1087609c8145067501ce49d88550dae25b402a87bb0116048c30684bb056e0f741db85e700e614ac40782c311c625e422684bd083e096410e48e3875a0cac14886f291bb05b422b844a8f6f1b5c32f87b68e47096439147d18c0225ac3078611075a0cac3e8815b0a7a02dc05681ca8fa32154300896b0c1e030c4b687bb071209ac16887d10975236e11f80c68fa3000c15b83b70bce14ac33fc8550c1e18443dd83ad126e0ee41da87d1073219fc09e48d9827205141a048d5919e25b427184c909c21b5c1ab86070e8e1d044b582a305520bbc26e806592d61e8c133807d00ca02cc1c482c891a7016c16848d186c2131a39cc739119a131a467c60b0e5d23360d08266818f056c29e405380a6031a465c5d1146a173a464c607141a175a463c743118b1804303487b92fa21dc065465b9802167a327c10305fa2c3c43d8af888ef170432782db0b9632fc66a886b1a1634741b887d70e0635f46b3865b0106142468c82f11a0e16bc67b837510de363465d847719521cdc2e948c38bca1c42408c96b15f22042460ccd50c8922ae10c84c10b56174a348c96f04b61a42167c6890d760b3a2e6ccb3069a22aa288c97d0dae24e406585d1080a1f221e4c65f0b990c0e28883c885e30c0c17842e981820ba2410c5cb197d159e001839883fb07f42b346a190421a82346c68f0d1a09a245fccb3195232ec1a6886e917b184430787d30d1e1de43be48bb8186182c395896c917300dc2ab48af81860de23dbc91b0f6d1ffe3ff82da914f040c17f486399aa21aa417c50b0122085a37bc323104a095a2dec5bd10151bd65e78bd70b6a229a338c2c308990a1e499828689ab1bd4437435184f61f4a10ccbcf09aa174c10c83508c0b21544178a010c09092604e87cc848f092412387248cc717e4331463797ee2fe40e688628c6b0044009867088cf1e740c88634862f18dc18b42cb85960c5a163c2cb058d0c0e23383028c8b1bdc322489f8dee33f2435c6f719f50abe157886a832b0654435459f9836167a38ccbb50e311be600586f889eb13d44be456384be158a403c89f12e516562ca89728f330adc436879906791046403897a801f003c208471f87c21c7a0ffc6d903fd21ee4578972870721ec1c148578186215a268c6d310f61a0c268486181362182327c64f10cd15564b6874f0aaa261a355c50b0d5522de0fc8085042522ce15d829a8b070e2416844af9a0e347468c8371095d020604c808086a3160c1a8447788ee3612458cd031a0d21ce1b88d190626020c191825689eb14141c384f48c3b001c30e862110e513ee27d85b4895f020c4584105895e35d408246438c861c62458cd6706461c0a457c5f50eb6227a456c2770bad1b1e13881148b2b1d6c2ca442f864635f21c1c6c7070510a621789ed0851216e64f8cb3069a216a455ccbb10dd229e433824518012296061830091471d3c07348a19832167a44fc6c50e86182244ec0631005225e5d987188ea30d143a8486f99a221ba444c08b06fd221e0fb81f904cd0ede15b83b7109911de23b8d8690fb08544de821690f313ec5ec487589f61702439c7370d1121c6668886f19ed0d4e663835319911c5638a886e8d531bdc2338cfb0606342c1788d1d0d5212ba433cbd917c61ffc5f5886685b7305416d4081810217fa315c7d708f335f46c683750c5511de23b847904d50e0e341838285df013c05f82ee8aab09bc16845038de61f4a1ebc26107ae140a003c007069a18721e4c3c90aa9216e30d861c8f9b1f344b6484f82aa)) (q (ReplayFast.packedGroup 6 0x1d1c1ff89d90ef6116c50e8606805b0ffc02b896d12d60a8c01687a30342161a016c05712da1b5406682a312d60bbc44383ff13b21dec15485410a8a141c02a802d01ca0334151805712da25ac177888707fe27643bd82a90daa15042a28055099e250c0518011010a020403e85e7021a0c14184853f06fe02942cd815b02f6250c15487b100ae25b41ab836f0b0620e41dc410d86861e6414a40e587e204340428069022a047413b81250712056c3d2896b060a0c2405280e5049a175c362853c821b0a8c4b6896b05de0ffc13380a302e60ca2052c3050289028e151896d12d60bbc44382a907fe015413381a1028e213c0aa810d0216141c1ff896d00aa05cc42782c502f2059c166832d0712029413b811b0bce028c1a78576821b059c1a18389063d0336151805712da25ac1ff80cd0f4606842c340cd87fe03342c340db88a2114c33840cd8daa015c4b6896b07fe141c2a285490a820a8c177888713b21dec2b98431005a0fc415b82ad19de0aa46df81a104ce09e40428069019a0434182830901b60394308880c821b25b402a896b1b2a065c5c082b70a923494283833f058608ec4b6805512d636540cb8b8107ba152469285410a8a0ffc12b8443021a09c4326425792d625b4334838905920ddc12c81c3070508ee4bc893f021a194c25f86fd0e0e0e242eb815b04ad033602b86d50a8a15044b5896d07ba0ffc01685730a0e0a8c177888707e20684133806908de16a468182ad19de303458781030c5a06540058af90256067c2fb8bdd0c2615242188c9f058e0d340cb8b810d5e2f645f8859d1142098c31e84b70c8e02146ca82b70f6234946df83af019a11b42d48d03196632fc66a886b1a1634741b883130982327c2d48d0308fe04140418d191a0e33dc2e68ca705b6219c138835f02ee08ea260c9791ae6044c32a8d630c55095e3a0874a821b24fc2d48d03069a327c6068b0f020618b40ca8af912da25ac095819f0bee2f743578bd917e216744508263196632fc66a886b1a1634740058613058e18f425b864706e20c4c15b87b117c6219c16d8ca7021a33dc6838d1901060c8c12b88250c3e216c23a81250712212c14085d30c4e1fa45cb84c088eb25b44b5812b15f2303458782c906ee097c13b81bf0bae2ea45cb86c504310e0e25e844a81b70a8c4b582ef110e0aa44ec85410a8a141c1ff830506120d2c29f831f028a166c49f8389049a036c0ad84730a7a0e0c3ee836688df36146c3846f08ea19c2082c3230e06195c6b385091ac60bc4089810488db0aa44ec896b0a82151428383ff00ae25b4184853f063e166c08980da886325b41ee82b7055227644b587b100aa16dc18c85350c1e03ec1c4852b02b619a4268843108da11cc3384573854625ac1ff84cf128615cc3d181a10b0d15ce1ff85730342161a2b9c3ff054625ac15482ef0ae60c7c15b8055052a0cfa18fc3050612039a18cc319063e039a126c251049a09aa36dc6b705b91b561ff89d9092119c64b6874f130e09bc1bb466388ba198a326c4bf0c9a08ea337c66f0bc1198e23185548c9b04942a645f785321c0444b458381861f4c268853e849325b4199824906fd15ce07d83890352099c0d081f70ec1156e6ca83748a7f25e44b5854113e215141828309028a039c28d838902da118c2254535861621541db833c89ab18043d886630a5a1472251c4d10c1e14ac089446182da112a21fc5350ae5107e3868a1d0e1d0dbe28d811312f10a56161810b0ca6099c2f381a983f201f20a2c96b06120d2445141138f62134445e405780ae25ac08985490e61044e016805712d605140d4811307fe0bd41b7873883530ffc2fb82fb13b212420a2c50707fe17d43a381450a921cc20a2c4ed083e1d6c0a28361098d051636c8460821b0ccc66384d4820f04e40a2833e80ef022c03b405787fe015c2a482e702190406063826a80af1ec4173810110da101c4bc860b0e62033442483d30eb6179449f856b00ae194c1dc86d5020e1b3c349827303520c241ab8557052a02142cd405780ae01542ad4427832e20b2080c2e702021dec4ec441f83ee07e42e24101894621b4080810d89222762072c25f0e8e0392080c75b1a4a182c016845b019a14fc42485b706ae19c43a08af907a60bf4316871d032a2e0414c810d0b2a1bfc37e880f0586083c326833f020e0c240d481010b0504365f18d030b523654659834d193e30342a085451b7e141c15182ad0552161c67781a30342099c04288b7043602cc213841f0fb6358c6c280230d76094437c83f10e4a35cc6ba843f067d0406080810d01cd1b3e161833e8c071d0430186068ce31b643ad856a8947015402b860b10da0a5214bc4a7052d0f5e25183d68533154c14c87188b07182c3ad85950dfa156a14ac75b052900b601683fe8a070adc2984481875a1df2227c96d0156160a1f3c8550a560eda196c96d027a160a016c02d05ce1dec4ec402d805a0b9c4ec84908657056c29e80c5086105ce0d081f702e6213a129c96d071209ac08d80030bce113c40e86ec82bf179c161880e827b04e40a2834281bb25b4091875480e723a4248402d919e25b427084e311aa1804061896b01ba235436b860112d6183c06184e30992134c27088cf12da01543dd885500e609dc2eb825f0e8224ec016896d04e209dc0458123065a) (q (ReplayFast.packedGroup 6 0x1962ca896d07be017c30387b110aa183c2eb82770066065c02a832307be017c30386010b2a25b401681a30632141c03284a312f10c8e1ec83b707ce1eac337431989be221c000800f0fa613444bc405f87be120c6df85410a8a1654283802d04be1d1c4b58417059e0f7c6068595161e040c0cb8b8105321d1c57c896d12d604ac35786f505b615243d88bcf0c5a06545ed8bd717e2167445085cb196632fc38d862f0c260c5c31d864510aa16a46df841704be06840d18d250a821514681864706320e1c677886b1a1634741b8831300be128c126405f8342068c1c38cef099e32cc4b58d950a9234942a0854512da141c1ff89790cd2017c65d8ca9064625ac0cb8b8112da015406188bb0f3604cc15e80a5071202140348474864716dc011837f0f310c663a3825f12da141c016806512f2215439e874904be015426884a30ad60e143ae833905860e82167c0a7048e14f410d815b111109360d0896d00aa15ac1c2827701e303c419c40658342068c02a800f00ca008400f831881e30f6409987a280bf25e46ba866908fe195428482f10b5e0dd46c68d7d0646020c68c8d0719ee21bc1a980f1059e1a241c4824d0116017a20bcc0d179e2c3c081862d032a2f6c0cb8b8105322f5c5f8859d11421d1c57c896d12d604ac35786f505b6172c39e874904be18bc30983171b2a120c0d185491a4a15042a280550a0e0ffc01681f509be221c6818be300020a6c160800f0b5217044bc893f09a21f4c2b582770eba2e5c1d08c9f078e029c1a68347194e18dc199863d100a174c65985cd0f9a191442d889f0bce191c67c8d0b0dda341c68e80251a320dc416c808306261bda1d0c979127e1ec43c085b70e4221a43cc868d094a178c1d0856f0dda1fac4548161048e08421efc3ff093a12421ecc115067201a409980a487af236c24e80a706960d1403b41ad90da06b21e4c97d127617521e3c49706930d2405343c18a820f5a1dec4cf05350e5e41c811287070f1c1b682e886f30d241a382470ce213f43ee4247868a0d2c123429392f2198c149436f8a1602441e88387072d07164a1851b102a179c33841ad835a07121afc1970cd6074a1aac05104cd07365fb8bf9039a212c12583550eed0d3e3d880e4848f093412341c384de25e40918129024a1564373848f086a070c0ad844906870af41c4432d90de22fc1a980f10653212c2e9431f84e216e218cc2bd0f350c1640f8318859b1fac40942438d06157a109c7250ad20cba016c2e7005907964be86d1077901de2a6807704d5077e49b8578828f07c40a3414d811602ea023c97d12360f22016c02d12fa1ed402384050e65011e023877b13b104f64be86d7098904e61618652808f011c016896b0e8e25f430086d70c0d019e0ef826a80a7053409c404780ce00b44be87b5027a24dc18282a913b20a8c10984050806106420b841b0baa15e436c88db0a7a09042a6837f009a0794023896d05de1e8c1c4805304cd084e016813d00ce0a8c4ec82a912fa1ed449b8305059a051c109802d12fa182c397421392da015417787a304ce027c25f838911b61b5c0b84053813e12fa023c6d90a7a153402688db04820dfc36789370f6a13cc3f08047010a084c130831f0db2236c120837f04860cf41ec83df0479011e052826700a622bc023431f8c160de2166c1f3059904f6016897d0f6a04f42028732827b00b44be87b5027a24ec182413d80ce04f418f896d05de0154016897d0f6a0a8c2b881470f46099c04f84bf0712236c49d85190dae174218fc02d12fa182c39743098c1621b4184431990360e642c6843e827304e422343098a56177a182c97d0da2136a166c0a50bdd0b1604f80a4852b065c411425d92fa1ed424c413d829a04e409e423d930e08f412c821684af02d4108413d92f205dc2244067805a25f436b893b0ffa1014166802d12fa24ec36b82a3047625b43fe840500ce02f4052847a80cf019c016897d12761b5c3da85d112360ab467782a313b20aa411d896d0a321ff42028be3027a0f8415b89d9055225f436b88550e3e122406186110c1e0c6422f88ea827b161c0d087a3193e25b41f08d25056e04ac1a6897d12761b5c42e8bcf161e040c316819517b62fbc31786130f6a174448d8d630a321ff420285a91a0636f460682c7027a21641e987e115f20f040cf85e70bba17dc5eb86b517d62284131863d04ae0a0400e86210fe611646008d7305b6329c6ca8cc10529095e4b683890fb60ddc162872a827b30344b683e11a4a0adc095834d161e040c316819512fa24ec36b87b50ba2246c6b185a91a0636f41c284890c22183c57c845f1b2a067c4bc8d750bee11fc65986f880cf00b44be893b0dae1ed42e8891b04ae08ec28c885d0ffa101409e82a313b225b402a8405110622142c387d3014a1dcc19687cd00ce0caa09ec97913b20aa44b68055027a1fcc36485d70712097c18f825d06860b0c12942cd92d61804342847a858b09dc3a64295896e191c0d386550a121c6c3544257805a25f449d86d70ffa10144ec8490847725f436b859482f722b408a413d827a09dc196844f09061fca0b9c00310a5051613883ce823b16fc2b585e70b4d04360cb880881cb21b430585b6819b182c362875b0d1502960d188cc814712a42f7402d85ce00b202bc0af0172073a016c02d0c02) (ReplayFast.packedGroup 6 0x8640f58252801f327c053834d06fe0d2c653863d024607340f588050c8a003c14d80c3114a191c6b9854b04ee069c65982cf0f9a0924271807517c636fc1b78cef08ed01761ff802d0a0e001c10184830856210405a811312da08c4089896d07ba0adc1ff802d0a0e001c10184830856058442080b51b2a15042a28b0f020618b40ca8bcf17b6065c5c0829917ae2fc42ce812b077a2be435786f50b3e303416d85cb0016184c18b81a30f6216a46818361023a34946b188550b6e213465980c30c1e32fc295863b0e36191432381a702fe0adc01683ff0346141c2f381bf01f6179c06183dd056e00b41ff81a306c2141c16182c10682017444381cd02a605d412c826b097a261c001897902fa19fc1f8405d86820a6c0a980a5039a0214135805d01d906fe10c865282ff06a406d817f014a25e413b8271037e0a6c16082bb0bae205c26b825f04321a0c3d485eb11761c4c0fd822e82ff25b41bb820702fd08c6053837f06660a6c0e6422f8ace09aa10cc943127624fc1f88979001e221a103c46b071106fe6598ca719762f3c138826f037e2f8c25e8ba9172e17044bc8219065a1bcc30d889f110a18746858dbf19f212ba101c3ff093a12420f5c96d0e56097c03e41cd8342068c05281c5910e1e8c04041c18a0e25b41ff82d10712056c21680b9015e072a0bfc50712da0ffc0d483770ce2029414d82bb0712056c239842c827319cc1d9411d8a92132c089896d0a920e0a089c60b0eb615aa03ec96d00aa22b41684073867a017e09f8338800f0ffc00383610b0d00ae42a856b108a16dc13b852b056e04740918530804b25ac2de83ec800f0ffc23d8025000e231c4b587410c0e183c2eb8189119200cc2a08545125a19e41ff802d0346065c241802b111a2244445865f0d1e06f42f085e90f6216442cb837d00e600b40038741004a23240d183ff118e25ac303860f031200ac34781a10bae09dc3d8888d090619e40cb85e10b22165c1be85e9040e25e40de865f112225b402a8033125a141c18c875d00be0e1c1fe83f1014a250c291807d0bce04e415b83e703d2044a09cc2d1024e04e2039c3c7014e0c9c1a383d109d60e6428383190d6e01ca089c70f044e1a8a02fc6050db612e2015c02b005a00942418007118e25ac0538347078e065c0d187411192175c0c48607006615042a2892d07fe141c191831900be239446f8895113201cc307875d0eae13440898397127e0b741b340738342068c3d889790eba1d5c16e81c112da01541c3836f07e205fc03981c4838313ac2bd839d0dd20a1a039c2b70aa9017e3d8892d0cf21d040de85e10bd216442cb832707a2017c3bc877f0fa6157c0f5823104d9017e49688a90d4213ac40e82de8057065c00387410bae24b433c878111ce11f445485e9040e065c2f48235040606f442a8781125a1ec4350839905be08bc46b839f09ad00961ff849d0921001e1ff847b00e615241ef896b0a82151402f8507005a120c00384e309c221dc43f888112f21f4c007854b014a0b3c13c87e2800f01cc6068bcf0a920f7c57c82fd0c5a06545ed8595161e25ac4b6812b033e17dc5eb8bf10b3a22840cb8b810d5e1bd416d85cb005a0ffc0d187b10b52340c6ca84830c5e184c18b80551a4a15042a2805f11262244447888d1b7e001c03983df12d616544b687b1032e015402f8893111a215401583ff12d606844b681a31a0616a46068bcf15f20bf4316819517b62c3c095819f0bee2f5c5f8859d1142065c5c086af0dea0b6c2e5862f0c260c5c2a487b1196632fc31d871b0c8a191c4478891076221546df8d9500aa34942a085450a0e097c012825f005a25ac0d187b1111e22441d880550a0e030c307861106321a3c059897911760b241a1879a804b15ac4248721070a093413b879906721f3409f81cd0586179c1d082bf12f21a3c2d6802503ea106410d402b8066175c30385e104ee1eac1db83d905a2049c1a94007993e0d34653863d100a191432381c1014e091c5fb834d193e16a4681896d02562c3c6068507179e097c3a482cf07ea07d411b823904ca2f8c0158b971966173400382d9113e33e44128d0b1a0e105a0e0c607037a178430786110b220c9c16a859707a216642a781c104fa0b5a20cc22307e1009665985a90d5e340c5f1893f0b822e5c40985d3004a1fbc45f800719de227c67c861f0c46342c41284179a3e21ca1d0c96d110e1e8c469407387fe1274248405f8a0e0ffc016805f0952239c47288df00e617bc2a2854103460f7c4b580a7048e16544b6805507ea00cc2eb860704ee0c64167853d04b2171c210815b0e4a0b441d084ba87eb029c283825f0e7a0b3c26f8319110e15ac14d82c1001e09dc3ae833312f20b743e6893f0bce1bb202fc32307fe017c23d43df8e8e23121dec6010d090c8e3dd891b0f71031e161833880cb0dfc12380c680bf0f7c2a085450b2a25b402a850707fe00b40d1848300be00cc2eb860704ee18044b58319077a0f7c2ca896d00be181c300896b0f62183c2eb82770066065c02a885500ca09641918352877b0f1c05382cf048e0d1c12c85c70a7a261c16884bb0842056c1d0c33306fe01d404c83f5077a02921a9c02d07fe068c300896b0632141c1f88139094625e209cc9430a921ec42a08545001e146c052872503521e643b585e70271))))) (q (q (q (ReplayFast.packedGroup 6 0x9d405c402f800e1ed44be402388ae0dfc1988558801f25f41d681de800f0ffc24e877b000e25ac30087470649001e1ff800708f500264b682d100be0e22003c0070d8a00bc4b6802d0012127405380070db2141c007827107ae236c1bf80dd01a20354193400f8342068c00785a91a060e1c6778009193e30340cb8b8103920654005802f161e040c14c8bdd0c260b1c1a68bcf17ae2fc42ce88a104c618f425b8647005a127405383450696212c1e0850712da04ac1b68d250f7e0d1c1e38361000e0ffc5f186d70da62fac6df8c0105b6329c402886b1a1634741b8831300b60c9406186010fa62be400086af014a170403485d30b0a21bc67b8d071a32020c0328545099e19c42378d95004604141bc87711072135a032c49d07fe124202dc96d00aa12740d086d904be0b3c13a83e501e100be004802d06c2001c36283c10a0e182c24e86d907fe0d5c16785450921003e004802d06c2001c0078009005a001c1b086c5005d003e362896d093a029c007825f0782141c1a2834b0db20ffc36b86d3064a13b43e985450002091c0e68100805f182c1ab800f8782141c24e86d907fe0b3c2a286d709d90026007800906da1efc42a80070e5214b4422400f80120db40d0834f12da01543df8361000e0ffc0168507001e017c19c81330f4602941ec806904ee09d405c811b08b6128c1c489790cd2146c26781c2801f215415b852d1099002600386c5000e00bc004896d00b60ffc283800f0f62215415b852d1099016e3d283ff0342068c1b0800912da141c36c86d70da60c9427687d30a8a150400080db00c90026004834e805f141c003872910aa0ffc3d8800f0a5a2112007c6d90a921b5c27640098a0e1b641ff854909da1b7436f8308800f0ffc00483ff001e001c06184b10b0d001e00383ff08f500264b583bd0b0d001e283805b001e002408983610e82175c13b896d00aa0f641f283bd000e0ffc016802f093a1244219854108d611c43a7405b801e002408983610e82175c13b896d00aa0f641f2800707fe00b4071800f077a001c016802f87fe1274215820d04160b22004c00f0e820ffc24e877b00660024016849d014e0d2c1a283ff0ef60f1c0078741022625b402a8007005e0024016849d014e0d1c1a283ff0ef60f1c0078741022625b402a80070bae09dc02d834706960d1424e896d00aa0ffc1f283330536029408e87cb09fe076c05781ca80b70b4409383890f9613fc2a28490805f124c2a285410bae231c13b802f01ea04e41c4829b066601f2017c34712da015427c84ff0ce21d3c079837f00b6076c017842881e701bc07982c8827325b4177805501ea0a3408e80a104cd02be05780a9085104764b6838904d602641bb40f580b610b4058802f8152074a015c283085500260078741023a044c4b680550312002406184b10c0e1a6c07a802a80130ffc00381130a0e00bc09c85e70012161a071c1270252038c1c440098a0e003c23e8741022625b402a800707fe00b40cb83610bae01f413b812702521ec419c805f05860e24140815b01c610ac004854505c212a44a18305102504e64b68055005a1f3413a805f017100be089896d0a0e003c23e88550e82047402a800707fe00b415b83dd07ca1ec41c2884d0186183c086879d0a561a4c13d866d0bae09dc09f85e7005e00b41ff8507034608643ae8757102a0b7447085e90d6e0c12017c0a3037a04e401783990432205209fc50712da01541ff81a90976049c07183891166029413380ed814600ba071c15b085610b423986e6801f003c1ff847a81b7071413340b992da1f3408d826f025204941c4815b085610b401186e680bf017c3d2405b817202bc0e9402388e6060c0c0847107120534135400f8a0e044c4b6800707fe00b41b083bd001e036c01180db001e044c4b681a306c2141c02a8855049a1e9419c80c3026604fc1ec80a5110e09dc04280690bae046c12f805a804712743e58841014e054c1bf838903d6030c011849081b706840d1800f070e33bc0898b0f020618b40ca8bcf17b6065c5c0829917ae2fc42ce896d02560ef457c86af0dea167c60682db0b96002c30983170b52340c08e8d25000e358c076811312da0f941ee82b70342068c007838719de2c3c081862d032a2f3c5ed819717020a645eb8bf10b3a04ac1de8af90d5e1bd42cf8c0d05b6172c0058613062e00b41ff87b10b52340c283811d1a4a001c6b185b7196636540618cbf0c761c6c322886b0c8e342c0d38d1d06e21f5c0be85410906138426f88411b7e0cac36680db022201a40528133068205d431b85d30b822f8c06e837e81b725b41f283dd08de036c32b80e282fb0ffc24e849081db327c1a68ca70c7a2014322886b0c8e173468581a719ee347468383711a321f5c0418d6701da13846ca8dbf0e0503b61ff849d0921038e6b9847880bb0eb4379400f82262c3c081862d032a2f3c5ed819717020a645eb8bf10b3a25b409583bd15f21abc37a859f181a0b6c2e5800b0c260c5c01683ff034606842d48d0306c2141c08e8d2500aa001c6b182030a8a15042418d95108210ac05a805d001e01741ff802d0a0e001c10184830856210405a811312da0ef41b087a502a60e2407680c30a960c541bf830f01c503b64b687a502a60e2402a833905860ffc0d187b1077a141c0e0811904ee) (ReplayFast.packedGroup 6 0xf7c1e8896a837f25cc1ef896b01220e320c3c56b0c1e1f4c34986f2820b25c415b8799066a14c4186807a80c725c402a827704be1d0439380b3030e085c424826b071206142d387990bce0d640318987047a072c1258104837b05fc4b784e1099225cc15081bd0e8e06cc4b541bd82fe0a843e284e1099215244f881b312de0a84000897312d618040de890f096614740e0838d07a6211417d81be8383024c38285ac837f1bc425a41bd8dae25ca0d9c09107a20e32044c08909ba0e4a0bfc9f1013225c201ec4a7002e006401e417d87960e420bdc8d90f6605440a0834082a7182413b8530829b096c314413f87a60e4209cc5c506a90266173871c80ff026403f4131923a197c4874113923a044a097c71f0e89044e3e28766820b05e4387410184b6153403b81570a7903d60ae855c81e725c402a831e81c3038430440f192ea1f541c7407992ea026c3ea807881c718b44b88b97173e17da06acbd717e21ad2037c06f00ea0e3a03cc09b00f20e3a065c007021a25ba064c02512e102e64be87bb0b9d02be1e282e8810b25b404f86c680bf021402f408392da2c3c095858880e300341c380890bfd019e5d48bab12e21b84033406992fa1b5c3ac406592de097c0ae81b280b71b5c03e404792fa24dc3fe403592da156425e804904de04bc168402f8db215aa016c93b077e204c0bc82c30889001e1738006804b0b9c003402392da25e430682d1024a0e242ac82bd0be5001e003897d00462484017813c8047001c011840507f2032c4bc4023804600944b58747093a1dec1924025800e016c01a896d00aa008c4be8773008e0094032802d093a029c0348cb3000e016c01a896d00aa008c4be8773008e01941a68c9f04ba358c2d48d0302562f3c3178b0f020618b40ca8bdb0c261eec6928dbd005a0adc1c2828b0a2e2be46ca8b810d5e303414c86f5058e2f5c16d864117e2167465388a10b9a098c4028645113e191c68581a71a3a0dc43eb87031ace020c68c8d0719ee33bc3fb813c80d30ce4124815b00e101964be893712da1eec39088550e3e0f3419c87cd1196003c16185e7059a16b2023c023008e0094003897d006a008c3b987bb005a01940128979000e25f401a896d00461dcc02a805b0c2a1c7c19c87cd057e027c052849d0a75019624e877b093a029c4bc896d00aa25f436b813d0a96146448d83d70fe608ac1248774808f25ac3a3849d0ef60c92012c00712fa00d44b68023179e18bc58781030c5a06545ed861300b61eec6928dbd005a2f8c36b8bef004a327c1a6849d008e21ec28888cb1ac62e0438b8d950b0e0a640ad8685181a1ad44b58af9172e2284163812b014e0c84131834b068a0dfc37a85c10c7a212c1bd82db0ba6329c2c2880510de191444f8649034e216c67c8d0d1a3a0dc43eb87031ace020c68c8d031a0d011e24e877b000e25f436b8069196625e423f8d75004a12741a68c9f000e25f436b8be3006a25b40118773161e040c316819500b61eec6928dbd005a340c2d4813d127605c448d87c9008e358c5c0806505320e143fb8d9519de303437c406987be25aa012c00712fa1b5c01a896d00461dcc02a805b0f761c8438f83390586009401a896d00b6008c003897d0c2a1c7c42a85290f761b5c3b9802d027a146448d804700ca13544b5402592f2032c49c845f1196221401287cd0bce16b43f5881280cb25b402a8339057e002405e87a30ad602941ae404782b6115c2164023800e008c20283f9019625e2011c60112d6184430780c3006a25b4003897d0f7600b424e804704e2037403286110c1e25f4057860112d6030c4b6827101ba015424e897d0f7625e4034884108aa115c011838900121e6c1d784bf057e0b1429d4065814e0d2c1bf815b0e2e0f241d6865f00ca25e2023c00700b618444be87bb0c1e1b5c22f897908fe12740168047108211545f1834d006a2c3c081862d12da18044b5812b15f2067c2fb8d25196618444be87bb0c1e1b5c22f8d75008e358c5e781030c5a06545ed8bd717e216743008af912d618bc3098dbd1a0616a409e87c9170236543578c0d0dea170445082db062e172c3208cbf19aa191432381a70caa142417885af06ea36346be87d706e23474685886b113e33bc45f80910f420ca2057c3ad001e11943c5846680d325f43dd891b027901962ac8840806b016c305800712fa1eec01687310c4a21b44b58849093a165c01a80650d3a1a6c3bd840507f216cc4bc8279126e17543f0836680cb001c11d405b80b60194034896d00aa001c4be877306c20f842c3840108060324306853080d3016c034896b0e8e0c92034c065000e25f402d896d0ee60f8402a8069018200b4004849d02b601c64be87b5019604f4202871680d325b402a800712fa1dcc1f080c105a2049409380690f6a00b44bc83f907b61b5c09e893b02e2246c216815b001101a624d854304c20c0a032c05b000e1cbc4be405b800e016c20283f9019625e202fc15d0f25016e003897d00b6032c44288830fa5016e305800712fa1b5c4b683e100aa030c016897900be001c4be80c3005e04f448d8519127625e44b683e100aa00b403282c3057a20f440785e700b61f32032c66712d9017e4b587470bf217f424e877b092205ec03e85430a8e01c44be87b5027a011c28c884107d204bc09884bc80b7)) (q (ReplayFast.packedGroup 6 0xeb4018812901f203dc07d8293004500c630883ad12f21b5c300896b0c16030c018870f041605e40f480e9089614ac1e583af006900b602786110dae179c1d68049056e203c01682c30ebe1c3a024c611075a1b5c09885e70c0225ac30580c3009225e409480f7024a0a4c39f404980621c44387827702f20b440a180490081013e0de87b90b2619b437289150a5609a4388870f0e5a1d5c0bc8045056e20c41cf828500b604b409382b102bd01161dc880f05861112018c611075a1d0430580c3005a0adc02d836108f500b64bc880f044e0b0c35187f1089900a626e817f12de25cc01280290f8a05fc4b784e10992138c4b9854913e200c403c88ff0292011402789f10a9215142a084d3099213840bf87c5005200c403c88ff11f6026c4b9896f008a052427180630b8a01540bd80a302f6015430880c30c1e0eb42f78669071200b406d82d1045a046a06dc7b3083a112a051c773022a14c404b81c4809f25ac1f686010a5e1e441de80db0ee60bec0278187084614ea04bc2a500dd018e2418485014a0d84152838f071a10cc0b28063080a025a031c3d303021e9402a81750aaa00cc03188a4813725cc4b780450292220443f88770fa625e43b9809b0146121405282bf025d028e2e2812f02f60afc0e2409b92de1dcc0a4897312d61e441de82fb0f4a0c2c0c34045812602441f6403182fe25bc022803109921f1427085490136028c242836102a625ac0d9810b025d028e0228031099205840bf896f0cf2138c3b980290f8a15240e98149009d026e264816102fe25bc33c84e30ee600a43e28549014a074c0a4804f8b8a0732022c16109921a52020c97904d61564230403192e6183c308865f011100a60bf896f12e600944ba80890a9225cc0bf896f0f8a0adc01285b70c1e184427083ad12f203ac133804f0a9225cc3e282b70b6e183c30883ad12f200c40f481e311f627c40bf896f004a25d434d86dd0c0225ac06184e10992134c2718545034605142e2866901460114212817b071209ac02085e104be1d0439386bb0e2625ac048865d105e03a401482550796026a075c975054a103a04dc6e70bdd00c64b985490f8a0adc2db860112d6183c30580c309c2132426985410a8a27c43e9852b07ce00041d783b712ea099c052804f03d623ec43f8883044225e4018804f12ea0adc2db860112d6024404d826f02120eca04dc3af056e16dc06186010722026c0b18185020a1b9c07e80eb0bdd00c60ed81fb02da19840b184bd0be6050440c83a707de09ac373803103c210ca0fdc97912d6112c25e81630cc107ae2a489730f8a0adc2db860f07ce02244ba41e18702170a0efc7c10975076e13781270f8212ea075c02901d5074e36b8972839b015429885770229061e4b9838f071a061c1e983b70eda1c7a0e2c7a304ce013c227408992e602240bf896f13e21b5c4b983df06c2161a044c1c512da06f40b0893b011107160bf896f12e6182c39741bd82fe25bc4b9807912da182c397415f885a1ecc1c6818102bd061e4b8811500aa01d42984183885610b41c684950306057e1e58986829325cc30585b70c7e15aa082c2b7075e0edc2db8699076602ac343826a80f324ec03c40e192d60a8415387a304d60e243c3407980f20054044c4dd12d6024417383d109921a543e284e109c625cc2a085450dae243c48d891d071a14f4150824712e21e9417782b704ce0d040af863480f325cc36b817f12de00543e284e10992138c06480790a9205fc4b789730e8e12cc13b83df06c21f1427084c9020a121c3e2817f13e202244b9896f0e8e12cc13b83df06c225c402a8531056e038203cc695011e01e410a891d1276243a082c9710c02122442282b705f61e3a036c33300d9036e4b986010a5e16ec40540a184e2037204ac2ad0f9500560ad8187012a25ac04881bd020a00540bf896f09c213244b989f10dae0b9c1e8838d02920e240e2896b0712024413b897100aa0bbc05080db0f461e1c13541c58ad6030c075856306361dec2eb41c3823205440a0833b00aa25c208cc97312d61f1426989f1071225c4016c0c312761b5c02a811b0bce01d4135800305a2046411682770e1607b428786ed005a1e1434187d28383000c2874187812a25ac048810509c21324078412d908a183c3e987850c2d025604a81bd020a1f140bf84e1099215244f8896f12e61d1c30086d7064a15ac4b8836104ee015415c80e1056e061c2d0812d011e03c20c3c3d30722023c173818681c325cc4b786010e8e0c941b0858b093902560bf896f12e61d1c2a48601037a1f142a289f10dae0c9449d856b12e20d8413b81bf012a09ac1738763056e058c0f0858b03820e942b4409592e61d1c300809500ea0e9c07081c192e618043fa88151032083c2f1851c837f01540a8814105ce0cfa0a9c9730c0214bc1ef86df0b4502a605480b1039504b62818488822b01544b981150f9a045c061896b0e8e217c1de858f0b4204b40a941bd82fe25bc4b9896d0c161cba0c3c0a906fe0cf2082c17f12de25cc0038970819303244b9401582fe25bc00a8973004a25c200ac2a1037a23e400a8001002605fc4b784e112e627c42e286f112f2061c4f88013002a1714270829b058206f447c88f300021f140bf896f099225cc13b81bf06c21a4c3bd81050bc6203a0dfc1bf12e6) (q (ReplayFast.packedGroup 6 0x11a0dbc51511b506d649b87b5121d06ce5f78c04825f25ec173812e807b1594253803d0ea209aa0d6c96d0eb617940d641b18eb617940f6419d853e22ca0ccc9750122142c03f418f92fa1b740234187908e28b44224043880a011c021410f893a124a082c3ad021d03d61738971025a23444b740eb85661174231874e81730ef44b94065808e25e2021c3f912f100de17384ca801f010c4ba87bb030e12744b881f103e60e4c0fa89730c161b64007897112e6010c0038974801f25bc39d819712d6216405c857104e600dc0d880650d2e0bdc007829512e1003e0078978817325bc0f881f307261b6415180f501ee0a544bc404381d61eec4b9860b008621b40ba404381d6061c156849d12e207c40f9839303ea25cc36c87530086041420285b301721f9433287f70ff611044b7410592e60414003896e81d7061c4b9860b01d61014082872f12dd03ae0c3897103ea1b640c784010d8608140cc80eb02661b2c4a180470ee9063e4b9860b0db2063c156849d03e207cc1c981f50ae209cc3f2896b0a5e10dc49d85d8833325cc1e8896b077a161a0c7c1870a2a07d436c896f0cf6011c4bc418d92de129c0ea81b4831712741f5418783ea25cc3e28048830b1014246418392e6182c2b540f78a32145428389750f7603da0bfc97b0b8a131a0bec1f50a79000e2e48003013505e64b781970d2104f628c8505027905d61e187d882c71b640b1410f926e043c50d85d882c7139c2ec40d38a920bd40b140cf819e034c1c6417192f604bc0b2c00712dd058e1b280ae81f3148c07c415f8c0e18244b8827700aa0ae41b0819912dd0576283817112f9054e1578ba9032a07245c18b8113962eaa0a8c2e7042503e607c897c80bb062c02e41498e8606e2065c0cb12f5051e39c897a828b063c24040a1814225b2086c10d12f501c60fc807080cb1d1c032413187be25ca097c42712f504b617382968253180445d403186d600c204cc09912f5046e2018146818f0adc0634119864a25ca08ac8c912e5014617c80508137026c689410f8a6625f2085c18d032225f449b85008213006c00b8066820f09c43b48680820b057425682e481ff25ec26389c9092103f624e829c80ff01fc4ba40fb8c0625ca07cc5270afe28cc2ec40f7919625f2075c975055a1432074c19705f6131a06dc6930c0503264b784a7007e0f442a882e70be21e34150819c815b25e42f989c50891028e00483ff0d3d026e68a837b0d4d02264ba82ad0b0101fe150838c80f30bd43334063824614da02cc1d100b20ae2024c04912f9016e03d889d0729013e4be87c5009304f45198732808b246c05c404192f6068420a81b6806b25ec24e83ff092100c604381fc805312744194025811e21f2011c0a9042202dc05681ca801305fc4b78973001225b4305872e801300244b8401584d60aa41f4400982fe25bc4b98009004a25d2004c17f12de13842648973001218044b583d101220ab4012838c801305fc4b784e1099225cc01483d1012200d426e802907a20bbc0bf896f09c213244b9800904f2099c15080250719002601884dd001200a41e880890992134c4f88015004600c401483d1011223fc0bf896f0992138c4b9869d0312181c12f80b30b3600ec0df826a80470eb432f8979012a0ab424e802305560bac01d85c2806b00941c8403180520f440bf896f12e6009427084c900f60ab2014c96b0029008e24e856d065e0a7443b8151008100562a484e102fe25bc3e2808913e223fc064801512e60ef424e85ef0726137200ac8ff04f2147411282ad108a0f4c33b40098f8a05fc4b78549005209e400480150f8a152400485b7056e25cc0bf896f000e1dcc01480130022003427084c909c6021c3d1807f0dae1cbc02a8023096205fc4b7872f09c21324242836102f60d5c1d040238a62113c34c85a0802b25ac29785a2801300a413c87c509c2134c271897313e2184430080c312d60ad403f8087127607f42f386d7002a002415b810f101e089c40a82c307ba008c4f8854912e605fc4b787c5004a138426484d309c615042a281c7006200d40de829103de00b4127826d0f7a0e3c001884d04d60bec08340238e1e05e4011804504d100d61d68979097a1132018c2590496085a016c28f052207bc0e08852801300544b9802909c218044b5808703fa138c06182b50bce00240bc822d07e61c9c39689730c0225ac30580c302fe25bc27084c909c6001c02a805b005a02a43cb402d8712070c0164009802a25cc01484e10c0225ac04381fd09c6030c15a85e70c1605fc4b784c913e200c401184a107e609dc02a82b90906121419580088063138c4b9860112d600a406182b50bce24ec30882790f8a134c4f88269008a138c01489730c0225ac0bf896f000e20e4418801509c2021c061807f0c16184413c84c909a615042a289f104d21e142ba8031075a25e40a1844b0cd204640be803480631f1427084c909a6138c4b985410a8a15244f881bd025a058414882b101fe060a016c21d071d008e0f481dd037900564b9802909c21524300896b010e07f436b84e301860ad42f3893b00fe182c30882790f8a05fc4b784c909a615042a289f10e820a24098802d12e6184427180290c0225ac49d84e1010e07f43e2827901860ad42f3807f0c1605fc4b784d30a8215144f88161002a) (ReplayFast.packedGroup 6 0x16ba124cdbf0a11091e6df85ae845f0adc13b85a48127024c2d6406587fe0192112c22f12e907de1128978829707dc0a541c7838e07060dc81c0846b0adc168420d97c630345cb88aa833f067c44b41fb8c16030c06e40db8312036a038c6c50bf601c409841838c161d6c2b541138a4209d40fd4087814209aa01bc97b009e075401b8979080e161c4b7803712f2044c17781a1000e25d41718387014a021a089c04f03aa25bc0c1896c806f044c4be81d5041a044c4be803713e2161a106c96f0e82134410682ef000e25d4089897d03420e1c1b081190fa600040528086841b25bc0c1896c83e7083411a41a997c616ac0f941838d8a1d6c0c140058d721fa4002406792f60fe40d44005800a019a0fec97503ee0e1c0fe417192f60b9c0b840af85ea02ba121c03102710906368897c82271b4408940438d8a010a11eccf110c508ee3d1811c80e31a6c03842318186181a043c97507a2021c11140fd904208c203dcca7047500a64ba82ad046a00a407e807b1005010e4bd80b912f6010c2c3423b83da07ba11cc97b08161c7211bc97b07fe0432114c229028908d64ba82ad0a0a0e52111c975055a14141c6421f8446087c08b41c38ab2070a118c34d10c5019620283f900c908be048863880870ffc021422d803e007400b825f0e821d1c03b896a83bb329c0ee422b92f2111c4f78448840f25ec3bd89f1040d089e0628256834b06944b841d792de065c25381d6804b090401241ef83de32cc65d411f92da027c02a8389017a047a053c345014d06fe1b081be83870fe442041b983721c645cb81c283a713ec41481d3043b091410e422588120afc22240718a5601c20b2c97b01320592110c22112e5080e29181f504050886349806a843b2f8c43a421992e6182c292420d906a00ac37d41f397d6196a081c1030e322e5c45341d9838221e40ec8b80827f18bc09f41f183e625f20cfc0ef033d07be66b886a838b172c0e241ed8b9633020efc263038907761318cc083b7300c2cf41d398060b6a0cac19517b507460ca8bdc838f1abc2da41c18d5e2f620dcc2fd0aa506d617e862c8207040c2a941b385ce07b20d5c1a50bad0416082897c821f0b9c087414b8342052a0d4c20d12f505ee0f8897082e700740e94163838225ca0a9c1b912f90116022897c806f00dc4bd406380c625aa0a2c1db12f903a6202816281c70a544bd4079981a2e5c0a98be300f2193c16580e301d104fe30981dd059503a607488a081df040c316400b981a0b1c09f800b01de184c5ed8bcf028a05cc4b9875b0d8a060a0b9c64f0c850516587810301c504fe5cb815281eb2f8c2d581b2814f0aa405340ef80162f7430940e997ba2fbc35a40a3871203ba03ccbe3001618cc30985ab179e2f6a038c85f0c02061a02ec61912dd00460088070801b0034300896a801b25ec1ff8009001a01e407a8971014625bc3078611075a03a4268800d12f600241ff807901ea25c43078611075a03a436e80a312de234402e897b0012003403c80f507fe25c406c897502c2141434a40e98c221f4c0e882fb01d21f4a07ac61105f617140a2835080f325ec1ff8009001a01e4000813f12e101e64bd83ff001203d43078611075a1f1415889370fa611943b2807911360a340b0805c827f0b9c052810e81b31a7c0b2407f8122142c03f408585a20adc0ef407f83ee1e5203cc5190bb606d44ba402d92da0154042400d92e209e430883ad001a25d43da87a70a3224dc3d6805f12de001c4bd400d843209e4008800d126e030c1c3802d05f606ac1d6860b0f8a20e44b680310dae1e9c28c807f056a179c31883b5044e1f4c3f6868304420fcc387817b0e5a071c2f681ef00f20a42016c2790c220eb43e287a70a3200b43e981450ff2003400883870562021c1e8838c80f305cc136402d805a0adc13c8611075a1f14305896d00621e9c28c86d712f6003400883870432004c49b80c30d0608840d488870bce0fcc387897104ee1cb402a82d10bda1acc0b0829110a622dc0a6821d12de001c06c402d84f218441d687c50c1625b401887a70a321b5c4bd8087001a00441c38219002624dc061822505861e2c3e98683044206a444385e7076a0fcc38789710fda1cb403c85ed109a00b409f42258f8a00340088387126e030c40785e7035108864bd83ff12f6090c4b78539032e25c202fc013001a221c02f4219801225ea10ac2770ad50646003897482cf25c40f3897104e21a920a5c14b02ce10541fb4145832210f40a242138bca21b4407420d893e065c2d8420b86c20f3a103c361091507660ec8970840b1f3c4be42038a16076c004840709ed07ee1f282e081d300040a3407f80fe25ec4b981fb12f6138c27380e912e107ee4b7800712e101fe4b881fb12d625d404881f909c613a427384cd05f601fc0a341e383c625d2044c97507a202220fec97503c6221a03fc82700fd07ee27184e70db207dc0fc897112f602e40bf41f3830a01120f8c055076501ae4b9860100d507b6156849d07f200ac1f4837f106d07ae4bd82e709dd05f60ab817c83c70f440cc41e19276230a0eec0d51141076e27889f107e107564bd812f13e202620e9c017003e19420e8c78b0c2d07364bc82bd08aa02b20e2c63b196632fa0e1c2fd05fd07063008806837f25c40bb857c837b01d425d41b990ee)))) (q (q (ReplayFast.packedGroup 6 0x25cc4b8804281af25cc000897081ab32cc07e40cd89560d2205dc18b12f5010e4b58042805b02ec066802d0d79033e4bd896f032e04b445c818c813f20ec05d402d805a358a033c6ad00ce16a40674097836a01ac0e880970e02027a067ccf110e101be0d2806f12e503366c7855a817736342ad40af9b2a0922056cd95049902a64608252814f12dc12940a59182191a04fc1c107c5025e43c83e2812b097c303406d80da25ca00cc0d7003102360c18972810b02144b589730c0201b44b8808503aa25ba042c035009e25ca038c04d0f3501ae081897080d325f403485d8806700cc4be406994661742033c8b104a9017639b8070800b06d45e78195170206e406a8bd712de01a432d800506b6071a01ac03500ce25f41fd897100ba05944b9406792e200d4035806712e201ac4b9803500ba25ac300843b05f6038a035c96f12e625c402e800712f5017601a897500ba25bc4b5806b006a25ec1fc858680d70d840354083811e09441d180ba80fb12740e14079979e2e040dc8bd712de071c188807880db1d1c036897a80f320a439b8bcf03a620a4038c6b1000901be36b859480db0b9c24e8207023101a65e78068806b00d4173897a806b25c401a897d12d625ec0ea849d07fe25bc3bd806a80d313ec01b40478d9e203a01ac9730dae00d44bc897112d6011c202897b0172161a01ac035001225ea01ac97b05ce00d202ec5150cf500de32d821d03b500ce43b8068805b11fc1694029869620da00ec96d161e04ac0e3401981be08d43fa4001800225ec173801912f60004003896f05ce08da00cc1e5080a032a00bc7070e12203a001c2770bad0006000897b00ca0ffc1204001800225bc4bd819708f5000600186d1000201944bd40018002000c3688741022a11ea000c0030da21f143a08975006e000400b83a912f60194173849d014e25b44ba82ad07a200ac2b6877b07120234118819e802f25ec00186d100ca1d0400b8277035611ea00bc96d006e25e44ba82ad00061b444bd8065093a1f1409e843308aa00ac1c483d10e820b9c0d9877b011a08c41c5807506ed000600180010da225ec0328189002e12c423d40178f8a183c00b400192f6000c3688065003a25d423d80370e8225b4368806500aa25e40df8107046203740e6817706be06240af860f0002029408f8029003202a2000c97902ee000415f8269015a19b42ac816700b900a6368874112da01544bc81bf046201940e68107005a047c04f83e507ba05bc22b83770a3e02b4093833710550076001897b0da20194014803308f6000c49d86d10f8a25ec00485d10ffa25b409181890e82069425881ab003a08c4307827700020ddc13485e703d21bac20f4033800625ec3688065021e00a4001897b0da201943a0801d05e61274248402980061f144ba8037027a25e40d9897a803b06ac13b8032802f0034082400392f6000c4be83ff019a161a001c97d006e25ec1ff89750a0a000c1e8809505ce00a41b58369014a11ea001c97d12f6000c1ff8586800700dc4ba897d12f625b4001803104e20ffc0578505034606840d280a5070e13d42e28001054a120c0ce802b002e25ec0d28741032e00dc4ba897d12da000c01880a5054a0ffc28281a3034213d4241842b02c2017401583870b8a06741c4867504e201540f3801d0db205140b38233097e1f34067806c803b06944b68231097e059c1198228802f09ac04681fb0ede03ec3cf8186800725ec001801712fa0ffc2c34017856e1b144b6897b12fa00dc4ba8741034606840d28071070e08c403e812503e5000e131893f0d8a25b44ba874100060234091801704ee215c2eb856b02c6062434d87e70fa61e2c16483b909ae179c1d382090175005e3a0897d12f61b14001807112da048c13f801f003a005c02a826307fe02bc4ba806f06d201e2037c0030e8225f44bd86c500e225b4091827f003e007400b805504c60ffc05789750a0a01e400082f3054a0b043d9806f074e0ddc06180db0f8e135a03cc96d02f61b140c4874100f21f1c3e187e70d2609ec118811d04ce17140764079927e1b144b687410b6e183c061811d06ee02142f387890f16064c13686930fa61b0413d866d02720172038c96d024625d428281a3034206940d58387046209dc1bb80970067068400f801d002e25b411d80a48007000c4bd897d12ea0dac1b480a507fe161a001c6c512f625f41ff8741000609dc0d58586800725ec4be83ff04ba161c4b68125021200646788b0f01de04ac057897b00e22be408181d101ea2e5c04181d9035201e413281c5096e098c49f86c51a4a1d0401b8d63032e06945c08033041a36541bb8ca91a06179c0f681ef04a6064c0d380030d5a0dc438a8cf71a0e095a12ec97d12f600dc0f9425782d2359c12b86e306ea091c12e82f083e70ffc4ba850507a2127415681f284c725ec4be83ff12ea098c1b58369014a11ea132cc0d0ffd098e4be897504ca023413140a98ab209ac05580a9090610e2132c03712ea25f44bd89790a0a06ca131c97507a2088a0cfc2630715040e0818701033d098e03a826306ed02be4be80af12f615240668410815f25d44be836512da25ec2a480ae84c709dc2eb425d88d2196412e847f1ae504561b0811484bb1f5c32b42578fae35fa12acd0d1a3d094e685864a849b36f4284424b9b7a) (q (ReplayFast.packedGroup 6 0x11ec4b6811501ca003c116401b806a25ec019807f12f605dc00d808f006a03e40a1801f080a0f440228974806725e4011808f093a0aa401980350e76001c4bd40338e6a01940ac8840804700d44bd83d112ea001c39d401f806a050c0298405008a010c28c8023071605640a084468037007c00d82a900f9009601c816b022a0162010c1590e6900664b8801912f625cc052401992f600d4027808100aa0bbc4b982e7013e001c4ba80190066013a00cc735093a046c28a8099002a0084014836300321b64012805b0ef6210401587d306021bbc3838076803300d4173849d005215344b9827100aa000403981b701b6096401e838904d6020c0fd839b0146039400c40a3806a1e0c0a880d10145029601a82ad03221cea00cc0190f99028e1f28120807b026401e402185ce008400f81410f3500ce4b980810065027e01a873a809f00d44b9897b009e001c39d404f8b0200d64b9804f0069026601683aa802300b40084057805a015a013c02d004d01460168050808300b40204033805a00ca049c02d03e1023e0168152808b00b40224015805a0052018c02d0061003e016800e804b00b4012404f805a013a024c02d0091016e016805a804700b40114085805a1ff200cc02d003102060168204802f00b400b407f805a015a036c02d0819010e2e7802d92e600b44b58601010201b44b7402d80fe25d40218091010a25ec1ff8507093a0ab40fe82e707a2088c014802d070d02164bd897103460ffc2c3408192f625c41ff809880ff25c44bd83ff05ce032c4b9406f83be077403740099a0e0dc41898169001100b61c581550a7a218421a4009885e1964016800880ef0ed406386ec80df340c037407381220ab4014883e80e31cec01a404b86e20dcc025406f814a02a42d4823c8097358c4bc8d7508fe012a030ccf11a06029a02fc96f04b6053c0cd404b8caa027c004402f85ce00ba004c009009602b2006c00d0069017628380f712f9005600a818e80b7005c085400985e2092c0048246802300444be4027804e25f2028c93b12f9012e00480ae808301bc4be40318f8a25f2012c0e912f9008e432897c80331c7c4be4017910625f200ac88512f90026004897a80271e8c051400d8246049400a4009801a00244b980118dae24ec3e28016801302144b8800912e600444ba82e707fe0362008c97100120104008896f12e2065c00480190026104c0bf4019802225bc4b880010272017a008c2e712e225cc36b80d3011a001c3e2802300aa24ec01282b701220bbc1e881fd00ba0e1c11287a304ce0204153856104f2004407085e70222088400c820f101d00964b889730dae0234003809100460154039838905de0f440fe805d070e08943d1826701020b442b180dd01c1005e4b6860b00ed003600b806b12de25cc006800712e1003600b807112f201ac4b78973010a00344ba80d30e5e25b200bc9730012005c4ba817112e1005e0048971002e25cc0388979001a00940b8850b0f8a24dc173896b004e1b5c342812f098e25bc272856b01e21c1c047809306fe08843cc83b8802f00244b9807112f20034012897102e2142c3e2893705ce25ac01886d70d0a01444b6827100aa00f40bd804b108605d44b9812f098e122c4b784e5002e016c05840518e5e04bc4b7404b856e1e640308116808f1e64030822e807b01542f3809d06fe1e640234031804e25ca012c973006201c44bc800d004a1cbc4b74031809625d44b8896d01e600c41e882ef01550096173804303ea012c4ba850b00fe25cc012803d0826090c3ef896c807b010c0fa804b12ea142c01286ab12e2065c4b98009092606bc3ef803c809725c44b9800905ce001c4b783ff01fd00f64b7896d00a2010c12d81f512e601c44bc800d0012142c0b9882f00fe15940188243070e03242ab85c5033a1c7c27b803d0712012c10f402587a20092055c0ab04cd009612d802480b70c1c02d4071816625d41018135080e00241b582e700e102ce059896f12e6001c4b840b3801207aa021c0d70085005e36b80170ad502c617d82c3068102ae09a819880ef25b40d881ac80e3051c4b8406b92e601ac4b8403d8a9a096c0be8076804b009401e406b80d607544be406b8dae019417a810c801f003c4be406992da2c3c095806a80bb25d41c381e280af1f144be402f80e209aa013c97100470004011897a800300040214023810a00bc4b680550dae024402e850b0012009c0a5800900aa02f405f80c30b8a155c01180ff12dd009e05880230c0200344bc816d080e044c059825f04c2096401384d9015601a2013c979080e05b428581f7089602d4062846308ba03ac02b853d07aa039c01388868167089c059844a8163052c004850b12de096c0ab814d032e22dc273817e815702c405b853c80d3073c0e583610005008e36b8773004602ac1b0809480bb1f1449d86d700d21764202815b0d8500be06f805d006a25ec4b585f50eb61b5c05c81530a2a0024076802f03f2033a076c1490431017600086d701221d6c305805d0a2a03b4077896f02ae084412781e081df1b5c04640ed847e08440ab808d12dd02ce26184d90165037e4bc816d0dae24ec3e282130586115c1158449080a176202ec25f0c1100de5e7865b00ba00da06ec2770965017e283805e81b702441308513042d000600089728087) (ReplayFast.packedGroup 4 0x1fc024873b093a2f3c4bc80e301761fcc3bd8b81034202e4020813b181a072457c896d161e2044034801d00f206540068097027e00dc0e280030f4604cc0098d03001e0dec0174003806a25e439d8007006a25b424e897501220f4415687870ac61cd40e18055000606f200cc03512f61cec0038088802703540038cf0801f1ab4025800700c1002e01a806d12f6019439d82ed0776001c044400580da0012004c035093a075c003834b014a20dc4ba4005806200d400d800112f6001402f801f00e20b9c4b784a7032e024c4ba83d102f2055c0eb826b0116096c01f81290e3a1024009896d030a01ac33e8101001e21b42db400592f60014003802712e9001601a897b000e25d4048801b000a030c30587a1010d001601a801b027625ec003897507a233c4173834d003e05dc00082451a0601fc6598005006a08544bd800712ea0f44048801f02ee00ec026820b012a00a4012896c800b09ac04d827f181a15ac046896d161e047c05082ef0032015404e813702be030411c8d75008e1d1c69285b717022be44088c9f00f20014005806f0d7e01ec03388710011007e4bc808f003d00a6098859a803f25e401a873b12f6001c01a805d12f612744ba805701120ab4032802b05ce12441dd8029006a25ec03283d100ba1cec00d826b0032))) (q (ReplayFast.packedGroup 2 0xd40018015000a01440368085002e1f4c005897b00ca01fc02480010e7612744ba809107a20ab4361801110821cd40aa818100aa00242c3877b04d6218437780b9012a0c0403a80630436011c05e800d0b6e135c10080cd116a0c740dd400d805a07fa001c0350032002c692805100da00040ae897b00ca) (q (ReplayFast.packedGroup 1 0x401a897b00da019403f80490e7612741548841000e008c010400185ce00d4028806d02ba25ec032807f00921cec24e800712ea0004156802a8003) (ReplayFast.packedGroup 0 0x4b9897112f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088040000080400000000000000040200040a0000420000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088040000080400000000000000040200040a0000420000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088040000080400000000000000040200040a0000420000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 58, 77, 79, 86, 101, 110, 174, 183, 206, 215, 219, 234, 250] 0x4000400088040000080400000000000000040200040a0000420000000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 55 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 54) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 54 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j8.mp hpred)

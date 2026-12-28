import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b232462889)) (.fork (leaf 0x1b616c2981b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19e27c4780f) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1da1b43284d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1de3ac578ab)) (leaf 0x10d1a7)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e234467891)) (.fork (leaf 0xea1a432845) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xde13c1780f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc8589310)) (leaf 0x1722dc5a8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1be17c2d84f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x87)) (.fork (leaf 0x1ae2644b893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ba3544e85d)) (.fork (leaf 0xee1cc29833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xb8569236)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3646a895)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xea1942a845)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x20220430841) (leaf 0x141852))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x124898)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(bitC h 18 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 47 [45, 39, 111] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1b633c6588b)) (.fork (leaf 0xfa1742d855) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x13a2644a893) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1021c437831) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc728e3)) (leaf 0x1d62bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b6354698c3)) (.fork (leaf 0xee1a433863) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1021e43b839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x122894)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1de33c4784f)) (.fork (leaf 0xd619431823) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1b22844c889) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc157b2f4)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ec3686b) (leaf 0x134838))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023f44087d)) (.fork (leaf 0x14227c48821) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e638c69873)) (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1ea3545a875)) (.fork (leaf 0x14224447889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x11762726c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1be35c678c7)) (leaf 0x1d62bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e234466891)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ba2744d81d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1dc39867) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x121812)) (leaf 0x1722dc54839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de33c6588f)) (.fork (leaf 0x10218428821) (leaf 0x12c828))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x6a054)) (.fork (leaf 0x1ae27c4b817) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xbd5732e4)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea35462855)) (.fork (leaf 0xe21a433829) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4e891) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3ac678af)) (.fork (leaf 0x15224444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdb5af24a)) (leaf 0x17e2ec4f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da374688cd)) (.fork (leaf 0xba1542681d) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61d439863) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xb4561234)) (leaf 0x15e29c4782f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b635c69853)) (.fork (leaf 0xce18c23827) (leaf 0x106605262))) (.fork (.fork (leaf 0x9611421803) (leaf 0x720dc1a833)) (.fork (leaf 0x14227c4d897) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1d638c6586b)) (.fork (leaf 0xf61cc3585b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb215429845) (leaf 0x123896)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1c61cc33863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1d6394718a3)) (.fork (leaf 0xfa1d439835) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xc4d82302)) (leaf 0x1ee2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xa212422809) (leaf 0x17e2dc4f897)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f23d4798e5)) (.fork (leaf 0x10f18d) (leaf 0x145683286))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe05b924c)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 13 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b633c668cb)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x11018f) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3382f) (leaf 0x115623444))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc5b8b3)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ca1a432845) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xea1541a815)) (.fork (leaf 0x1ba2844e89b) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da39462865)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe214427811) (leaf 0xca58d240)) (leaf 0x1822e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1be3446784f)) (.fork (leaf 0x1be17c2781f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x5b036)) (.fork (leaf 0x16e27c4b893) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1e61ec39863) (leaf 0x124e42274))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0xba56d236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ea3746a895)) (.fork (leaf 0xd219c32849) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca13424845) (leaf 0xbe16c2784b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x14624c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xd95ab248)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 90] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [104, 111, 39] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ba1742d84d) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x10ea1b)) (.fork (leaf 0x1aa2744a893) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61dc3a873) (leaf 0x138840))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xb255d2b8)) (leaf 0x1d62ec5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e635469893)) (.fork (leaf 0xee1a433847) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee19c1b827)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1de3ac7186b)) (.fork (leaf 0xfa1ec3985b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xd619c31843) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846c8d1)) (.fork (leaf 0xf21d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xc357f23c)) (leaf 0x1ea2f45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0x110619430))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822844e821) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xdf5b724c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 46 [45, 38, 110] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d63346584b)) (.fork (leaf 0xc21742d855) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1a224446889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xde19c2782f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1422741081d)) (.fork (leaf 0x1422744681d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239464869)) (.fork (leaf 0xfe1dc33837) (leaf 0x13666527e))) (.fork (.fork (leaf 0xe214426811) (leaf 0xce595242)) (leaf 0x1722d454839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1de33c6388f)) (.fork (leaf 0xce19431843) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2102202402803004)) (.fork (leaf 0x1b22644b889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xbf57723a)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434867) (leaf 0x10de14266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f899) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1922a444809) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xdc5b1360)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(prev h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xc217c2d84f) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x2023fc60881)) (.fork (leaf 0x1aa2744a815) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746689d)) (.fork (leaf 0xf61dc39863) (leaf 0x1398c2))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xb6565234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1722dc1c837)) (.fork (leaf 0x13e25c4781f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xd5da4246)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1c2344678c9)) (.fork (leaf 0x1ca19431825) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x13a2340e80d)) (.fork (leaf 0x17627c4d893) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xea1cc2a835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc6d8623e)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x12781e)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 6 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1f23646b8d5)) (.fork (leaf 0xe21bc35867) (leaf 0x114e22442))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1161a7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1a233c48851)) (.fork (leaf 0x1ca1d434865) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xba1540e815)) (.fork (leaf 0x1422744d895) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ca38c62865)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x120890)) (leaf 0x1f22e45b8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c6388f)) (.fork (leaf 0x1be17c2d81f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x4f01e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e61dc39833) (leaf 0x13a844))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xb956b236)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3646a895)) (.fork (leaf 0xe21a433865) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422843) (leaf 0xa213c2684b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1da3ac668ad)) (.fork (leaf 0x14622c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd85a9248)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(bitC h 18 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d633c6584b)) (.fork (leaf 0xfa1742d84d) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x2023e47b8f5)) (.fork (leaf 0x1aa2644a893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1c23746d89d)) (.fork (leaf 0xf61dc3a873) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x10614b) (leaf 0xb155b2b4)) (leaf 0x1d62ec558a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b635469893)) (.fork (leaf 0xde1a433847) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021e42c839) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xd159b244)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xe619431823) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11620c05803)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x116a2b)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ec35863) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x101147) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1422744c821) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x12689c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [52, 55, 35] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d636c668cb)) (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1a224447889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668cb)) (leaf 0x1d62ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233448851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xbe16c0f81b)) (.fork (leaf 0x17a2844e895) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ee1dc39867) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xcd593242)) (leaf 0x1722dc4c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19e32c4784f)) (.fork (leaf 0xd619c32863) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x73066)) (.fork (leaf 0x13225c4a889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11d80a)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ea3544a855)) (.fork (leaf 0xf21a433849) (leaf 0x10d613266))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f89d) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023c4778d1)) (.fork (leaf 0x15226444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1742a81d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x2023fc778df)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xb5563234)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e635c69893)) (.fork (leaf 0xee19c23827) (leaf 0x107607262))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xee1cc1b833)) (.fork (leaf 0x13e26c4781f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d632c5586b)) (.fork (leaf 0x1021f43685d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1a233c66891)) (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0xea1cc32835) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11f88e)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19e27c4888f) (leaf 0x145e84286))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0xe0dba24c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 13 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x11518f) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23646b859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1368bc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1da394668c5)) (leaf 0x1d22e454889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1c234466891)) (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13e25c0f817)) (.fork (leaf 0x13a26c4681d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ea39462865)) (.fork (leaf 0xf21dc39867) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcb58f240)) (leaf 0x1822e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3446784f)) (.fork (leaf 0x1021842e851) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x6604c)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1e61ec39853) (leaf 0x125643484))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xbc5712e0)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0x1d21a433865) (leaf 0x1338b6))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1a233c2884f)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23bc758cf)) (.fork (leaf 0x18628c41803) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12581a)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 7 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ba344668c5)) (.fork (leaf 0x1ba1742d81d) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x2023f47a8bd)) (.fork (leaf 0x16a25449815) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1e61ec3a873) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb355f2bc)) (leaf 0x15e2ac4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xd219c23827) (leaf 0x105e04262))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1de3ac5586b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x1408d0))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xd2d9e33a)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xe619c31843) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d439865) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ee3646b897)) (.fork (leaf 0xe21b43582d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x15629c51883) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x144e82286))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xdfdb824c)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d633c658c3)) (.fork (leaf 0xc21742d81d) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x340580a012223846010) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x1378be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d62ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x7a0d416825)) (.fork (leaf 0x17a2844e81d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3b4758ab)) (.fork (leaf 0x106a0b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xcf597242)) (leaf 0x17e2f45d8ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1de37c6788f)) (.fork (leaf 0xe61ac32863) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22644a889) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc05792f0)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a433829) (leaf 0x10e615266))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023c440871)) (.fork (leaf 0x1822844f891) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13623445883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xdcdb2362)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfe17c2d84f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x85)) (.fork (leaf 0x13e2644b893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ba3546689d)) (.fork (leaf 0x1e61ec3b873) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11b806)) (leaf 0x360300588ae1582a048030)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ba35469855)) (.fork (leaf 0x398370680ce18823026) (leaf 0x10960b414))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xba15426845)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x2022043f841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd65a5348)) (leaf 0x3783f0600bd1682b04e03c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1c234467891)) (.fork (leaf 0xda1a432845) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17627c4d88b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xc758730c)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x17a2ec568ab)) (leaf 0x16e2bc53827))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x144858))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xe25bd24e)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 91] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 10 7 (by decide))⟩,(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0xf616c2581b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e2bc4780f) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1b42682d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1722dc5a8b3)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1e234467851)) (.fork (leaf 0xea1a432825) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x7a0d40e815)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x120810)) (leaf 0x1722dc5a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1de344678c7)) (.fork (leaf 0xfe17c2d81f) (leaf 0x12b826))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x4e01c)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1e61dc39853) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xb8d6a236)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3646a855)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xca13422843) (leaf 0xde19c27847)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xd7da8248)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d633c6588b)) (.fork (leaf 0xba16c2a81d) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x112a23)) (.fork (leaf 0x16a2644a893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xb0d5a2b2)) (leaf 0x1d62bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1bc34867) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x17a2744681d) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1021e434839) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd0d9a244)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe619431843) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1b22e44c889) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x11e80c)) (leaf 0x17a2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e638c59873)) (.fork (leaf 0x19a2344580d) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x12681c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 102, 6] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d6334658c3)) (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x16224447889) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac2782f) (leaf 0x11762744c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1a233c668cb)) (leaf 0x1762b45588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e234466851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1422744a88d) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1e23a4728a9)) (.fork (leaf 0xee1cc33837) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x121892)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x6b056)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xbdd742e6)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1aa3144a855)) (.fork (leaf 0x1d21c434867) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1822844f89d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de33c5786f)) (.fork (leaf 0x19224444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdbdb024a)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ba1742a84d) (leaf 0x12a824))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ba36c6685d)) (.fork (leaf 0xea1cc29833) (leaf 0x11f637270))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e635c698c3)) (.fork (leaf 0xee1bc33847) (leaf 0x106e06262))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1cc1a833)) (.fork (leaf 0x13e26c4b88f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1d638c5586b)) (.fork (leaf 0x102a03) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd45a1246)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e2344678cd)) (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1e6394718c3)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11f80e)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1be35c4f897)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xe05b9370)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(prev h 13 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d633c668cb)) (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x11218f) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1bc35867) (leaf 0x13683c))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ba354668c5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1a233464851)) (.fork (leaf 0x1ca1d436865) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17a2744d895) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1da39452865)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcad8e240)) (leaf 0x1822e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3446788f)) (.fork (leaf 0x1021842f851) (leaf 0xf15db256))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x5d03a)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xf61cc29833) (leaf 0x125643274))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xbbd702de)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0xd219c32829) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x18624c41803) (leaf 0x13e675282))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd9dac248)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 7 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1742d81d) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x110a1f)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf61d439833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb2d5e2ba)) (leaf 0x15a2ac4682d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b635c698c3)) (.fork (leaf 0xee1a433827) (leaf 0x105603262))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x620bc1682b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1de3ac658ab)) (.fork (leaf 0xfa1ec3585b) (leaf 0x140850))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xd259d338)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xd619c31823) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d439835) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc357f2fc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b235c63897)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e821) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2744680d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xdf5b736c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b633c658c3)) (.fork (leaf 0xc21742d84d) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x13783e))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1be36c6b8d3)) (leaf 0x1762bc5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239454869)) (.fork (leaf 0x1ee1dc33837) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xced96242)) (leaf 0x1722d44c839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1de33c6384f)) (.fork (leaf 0xce19431823) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x610a212422843084)) (.fork (leaf 0x1722644a889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xbfd782ee)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d21a433849) (leaf 0x10de14426))) (.fork (.fork (leaf 0xce12423843) (leaf 0xee1cc33863)) (.fork (leaf 0x14227c4c821) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11e23445883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x102159) (leaf 0xdcdb224a)) (leaf 0x1c631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 12 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xc217c2d81f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xee0e41b833) (leaf 0x5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xf61dc39833) (leaf 0x12163b272))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xb6d66234)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x20230440841)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd5da4346)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1a233c64851)) (.fork (leaf 0xea1b434865) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e63ac71863)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc758723e)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xe21b43282d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd216424809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x12789e)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 59] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 6 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x19e334658c3)) (.fork (leaf 0x1b616c2581b) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x10d18f) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3384f) (leaf 0x11562326a))) (.fork (.fork (leaf 0xb613425843) (leaf 0x17e2ec5b8b3)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1c2344668c9)) (.fork (leaf 0xd219422825) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x13a2540e815)) (.fork (leaf 0x1422744d88d) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ca38c52865)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xc9d8c240)) (leaf 0x1722dc5a839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1be3446788f)) (.fork (leaf 0xfe17c2781f) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x5702e)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf61cc31833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xb9d6c236)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3646a855)) (.fork (leaf 0xf21a433865) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xba16c2684b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1da3ac6686d)) (.fork (leaf 0x18622c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd8daa248)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1d636c658c3)) (.fork (leaf 0xba16c2681d) (leaf 0x1298a2))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16a2744a893) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xee1d439833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb1d5c2b6)) (leaf 0x1d62ec5588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1a433827) (leaf 0x131832))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xde19c17827)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xe61ac33863) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d893) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a835)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1d61ec3582b) (leaf 0x110619268))) (.fork (.fork (leaf 0x105147) (leaf 0x1da3345688d)) (.fork (leaf 0x14227448821) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19a2b44888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xdedb624c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d63346588b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6989b)) (.fork (leaf 0xfe1bc3382f) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1b235c6a8d3)) (leaf 0x1762bc558a3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x17a2844e88d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f23a472869)) (.fork (leaf 0x1ee1dc39837) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcdd94242)) (leaf 0x1f22e45b839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1be33c6384f)) (.fork (leaf 0xe619c32863) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x79072)) (.fork (leaf 0x1422644b889) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x11d88a)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21a433829) (leaf 0x10d613424))) (.fork (.fork (leaf 0x102145) (leaf 0xd219c32863)) (.fork (leaf 0x14227c4e821) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444809) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xdc5b124a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1ba1742a81d) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x139842))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xb5d64234)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1e635c69853)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1328b4))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1722d41c835)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0xd55a3246)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1a233c66851)) (.fork (leaf 0xda19431845) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba1340e80d)) (.fork (leaf 0x1762744d81b) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ea1d439865) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc658523e)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xfa1b43582d) (leaf 0x13583a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x14227c4e89b)) (.fork (leaf 0x16e2a4538a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xe0dba372)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 6 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 13 7 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x128820))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x12223c46889) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c64859)) (.fork (leaf 0xde1ac3382f) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1ea3946a8c5)) (leaf 0x1762bc568ab)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1c234466851)) (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ca31452865)) (.fork (leaf 0xf21dc33837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc214426849) (leaf 0xcbd9031e)) (leaf 0x1f22e45b8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1a233c4784f)) (.fork (leaf 0x1021842c851) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x6704e)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c237c6789f)) (.fork (leaf 0x1e61ec39833) (leaf 0x125e44274))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbcd722e2)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ea35462895)) (.fork (leaf 0xe21a433849) (leaf 0x10c611266))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e899) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x13224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12589a)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 7 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1a23346284d)) (.fork (leaf 0xc21742681d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1aa25449815) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc31833) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x11a804)) (leaf 0x17e2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b635c69893)) (.fork (leaf 0xee19c31847) (leaf 0x105e04406))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1622bc1882f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d638c658ab)) (.fork (leaf 0xfe1ec3585b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x123816)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a233c668c9)) (.fork (leaf 0xe619c31823) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d6394718c3)) (.fork (leaf 0xfa1d439855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xc4581300)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0xfa1b435865) (leaf 0x11161b268))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x10e18d) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xdfdb836e)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 5 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 13 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c678cb)) (.fork (leaf 0xba16c2a84d) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1da3ac728e3)) (leaf 0x1762bc5582b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1a433863) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x17a2744a81d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021e43b869) (leaf 0x13766727e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x122814)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1de37c6784f)) (.fork (leaf 0xd619431843) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x640a813024043084)) (.fork (leaf 0x1722844c889) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xe21a432829) (leaf 0x10e615428))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844f891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15623c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xbe16c2781f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x7)) (.fork (leaf 0x16e2644b893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546685d)) (.fork (leaf 0x1e61dc39863) (leaf 0x12263d272))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xb7d68236)) (leaf 0x10e1b1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1aa34c62855)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xca12422843) (leaf 0xda19426845)) (.fork (leaf 0x17e27c4781f) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x20220438841) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x124818)) (leaf 0x10e1bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1c234467851)) (.fork (leaf 0xda1a432825) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239471865)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0xc214427849) (leaf 0xc7d8830e)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xda1942682d) (leaf 0x11462126a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x17e2ec578ab)) (leaf 0x34c398570a814e28843026))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e27c4780f) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe2dbe24e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 2 2 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xace333861e856315e42af42af87822b041e142ad948e144c0ec42ab9cea133473b42a99d72162475d42a7949a20dc589883485473b240ca8eca85431d7c3ae817684eb22d413a429f8d1e1a6c363429b9492294c45682591436052c3bc813102f50a563608af70d850a4e095817a84ef1d6c3ac817684eb22cc0bb41df83be291a139c87110e6298a130c261149904a6094817a84e3125c560849884df293c4328b1310c509b638a8a4a84d7293c1358ac306d509ae1b78a4e84d31d5452b4267887e293a132ca490ca6294a131c55d14ad0986403825f8fc220da12eca4f02f6095c3f9886a84b7124c24d8079099205e2127c311049d052e479814b11f109665248a1b0ee507660ec8a4684af21d4437817a84ab2884524425192060942129c3ab075a05d2128c90702f5093e1848174849b16543bc424b8232046c0bc4249913222740bb424790d2293a122c3a3073e05d2121ca430862090604580e08137290c218809b01c108fe1d483a702e908f61ba837b02f108ee7758efa83a307446a1422b83a23502114c1d11a7d089e0e88d3c844b074469d41a183423172111c1a118b508860d08c58843f068462b421d834231520d5c1ab189d086e0d58c4c843306ac62542178356312210ac1ab188d06be0d78c30842706bc6174211835e30b2106c1af185508260d78c288407002c610420183922f220fdc1c9178d07e60e48bc483ef07245e141f582062e9a0d9c1b3172d07be0d98b94838b07145c441cb838a2e1a0d4cb79039606a45b541ed83962d9a0f0ca410dfd075620f840c83a71b7436f8a6283a334dc0008d38839f075452341c792ee25e40bb402d949a0ce4016834083632e7c5d0809c835f30940c08c268357310c622817182e21bf45244171948e05c452a41a798662a8461a41a198a20614629419d8cee292a082cc11181e2f8c54c8be481df2fe4077400b8016302c5fc819b001606b40e48c0b020a2ee45e48bdb001607240818c0b020a30345f88bf317c62f945eb8bc7039e2eda0cdcbcd152e2f3a082cbf9175e2a345d8400b83a204140e48bcb035a2ef40e38bad03662e740d0819d034e06ac0d7819b00163be477b8b2c8017002c59d419b83362d220d7c1af16a506ae0d58b60834f069c5b8419d833a2e020d0c1b1171d04160e481ad020606cc0e28bdf17c22f3c5e48bb917762ec45d48b971712074c0d481a116d22dac5b28b59020a2d5a0e9cb7916ea1aca0e8c1c9035a040c5fa8bf717c62f940e68bdb17922eec0e7cba7173e2a1c5d041cd97ca2f8c5e68a93179d072e0e58b5502fa2d5a0e5c1a116b107265df8183178106b608181c71755040e0e481cb035a06a40d08b7b16fa2dd45b48b6b16ca2d640818b56839707145c541c983662e620e3c1c7038a06c45c641c783662e6a0e2cb8300062e120d9cb9102fe2e4a0d8c19d035a2dfa0cec1a7033a2dba0d3c1ab034e2d7a0d5c1af03562d420d7c1af03623bdc77a8b2a8363002c59c41af83362d1a0d6c19d03522db20cec1a7033a2d720d3c1ab034e2d3a0d5c1ab035a3bd47798b28835b002c59b41ab83362d120d4c19d03422d6a0cec1a7033a2d320d3c1a703523bcc7788b268353002c59a41a783362d0a0d0c19d169606840d38eef1dda2c8a0d3c00b166106860cd8b3e833b06740d08ef11dde2c920d0c00b166506765a0819b947e2cf2005ca3b165d00260048ae3001506660048ae1001506560048adf0015064e0048add0015061e0048ad50015001e0048abb001500160028a73000d06160028a71000d060e0028a6f000d000e0028a6d000d00060008a6b000506060008a69000505fe0008a67000505f60008a65000505ee5208a3d14bd05e651f8a3b14b905de51e8a4114b505d651d8a3f14b105ce0058a39001105be51a800a82db28bc0054169945a002a0b3c9d50015058e4b3800a82c31ffc003414b8ffa001a0a3c7d700150516386800682871c2c00341318e12001a097c707000d04b637680028257198c00341298cc2001a093c65f000d049632d80068247195c00341178c36001a08ac619000d044e30b800682231854003410f8c22001a086c60f000d042e2ef8002820b177400141038bb6000a07ec0070bb2001207bc0070bae0012078c0070baa0012076c0070ba2001206ec0070b9e001206dc0030b96000206cc0030b8e000206ac0030b860002069c5b9001102f62d280088177148400440b98a3e002205bc44d001102d617d800481670be400240b185ee0012057c2f5000902b6179800481570bc400240a985de0012053c2ed00090296175800481470ba400240a1856e000204cc2b50001021e158800081070abc000407f8552002203ec187000901ee0c1800480f30604002407782fe001203ac17d000901c60bc800480df0514000406d82860002035c0bb000901a605c800480cf02dc0024065816a0012031c0b300090186058800480bf02ac002405b80fa000202cc077000101360388004806f01bc002402f80da0012016c06b000900ae0338004805301940024027805a0002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x87c10b820d1871072e1f18c62836307dc1ec81b103de072c0f683f884cf205440c880b04ce102a294c17f0c4a187a293c17f0c5e187a0ccc199146102060bf8089010105260c0845b02a20522138c4cb04e10ae600082c308b20ae2004c009146d0ace0bf82b283130614265816503c6055c0c4452583722a740dd452394ae1584569855c8297052c52945218ac2295a28fc55914ad14562b18a56896f12dc52a45118ef62922285c7771491141e3bc8a488a0b1dd4524450180021f7227ac19313ad13c60ca8a2689df218c52744ed833216da072c0e5148513a63d38a4a89cf060c33244e591f6294a270c8f514a507860b881e089bf000415c44d9800618720c3c18712d5135e41f8a4c89ab20f452644d390da293a268c86b149d133e4338a4e898706040a44453830e114a260c17f0101037e06f8a4281d303a452140e181c2290a071c0e31485039e0738a4286730ce4526403182fa00c20edc1db148d0cde19b8a4c897312e452a44bf8982295225ec4bf14a912ee25e8a54896306140c441d783ae291a039c00300e50da61b48a4e86830d04526433f867e2932257c837149912b60cc8a30895720ec526437186e2293a1b3c367149d128647c8a52893f23cc529449793d6295a243c009146d12164f28a56890727b452b448193d2295a22fc9e714ad08462ad8a5683f305fc30f41c5899e135453040c58422031460c8c1b1822303c08281c5018a30646078c110dad0716521812117f22ffc5f481c503372f340658bce818b117c0fc8bf9033607e45fc848108be03140e28beb17a207dc1ec81b103de072c1fc81ed16c629e45b2448183f22fe422f8a4317ca2fa406281c483372f8c5f4819b038903165e680c5179d11fe6fe83231bfd11ee5258aff0f4d11de06780cd02e911ce2168927081d11ae6488737192511a652180c3023e038a1fcc3f916ed07e60fc8c0285530aa475f446185523af222fc1f9180906c60d88ba287b30f645d9445190722932227ce991d36146c52a444d84662a8c11b437d9b560df46d643b782fe0e8c1db444b99c21e1c67144499bfa24246ff4447907a17ac0218a428677293419c80ab0675111639d81f302f611060028178887b34740fa8d1a886b36ac43b8dac885f1dcc524442988162a4420a44079486038454780de876b095c1da817a83bb077452344018c5a189c521842301c10ffe166858709250ff6482890114c50db616484c9092d0b3e52180e914ee039212cc41908721052101ca490c9e09620fdc513031e13aa0faca4b0fa1073621f84410393193c36041af859e295a0d6c035036d06ae1b68a4e834f1c943938176834312ec52a4103949a202c4df883e81df2294450817681a336ac1c68dac8017069c1fe81a1035606cc62081af03f607d40058103035a07246108c0f18462f340e680ef179e2f346088c0f173e2e840688685148503be5d38bbb01de2f3c6088bb10d6103be5e48bb7178e2f745f880ef180d07d60fa8bd7040604145f641fb840604140fd8bf11812002c61143fd87c631a20d3cc7b18f20ff40d38c6a87fb06cc61e821b0446084e1f18c668367084c1fe81f9181206cc0fd8bf287fb307c0fc8c0317f230746088a9b181d07e60d98bef17da07340e2c1a917a506ce0d481f517b106a60fc83fd07fe06cc0e283f903510ffe0d88ba487fb0f645da43f987f22dcc3008b7487f3293c1fc8b750bfe2dca1fcca4716ea01745b940079a52001c69543f39ac600146b243f19ae20fc46b8830f1ae50fc652683f11ae20c6c6b943f1949e203c6b943ef9c620b5471943eb9d1e0cc474843e79db6066476e42019dc6002477241fb83ea2f7410083d9035a2ee20fac1fb07ce06c40fa43e787b22eda1f1cc5f0e52292a1f0ca5307c2355c6aa82e114a90f865278d550ff2355a1efc16503c607721eeca4703ce012c0ec43db99c20a1c67143d9975e09945d843d5981e304437386e502f50ee66d28db91b7636ac6d68d9f159a36521dbc08d01010ed63f3883e876724ec49b8a6287631e0c3c08256873b21e443e817a86df0dbc1ce439b873621dc526439d903e20942064399873a0e4c0bc439594ae279458c89ea872301ac0328230871f2c044db43818abe295a1bfc96f12e205da1b7c80b084e2932091c6c502460dae368817a86cb1ebc3d98a430082038a1b1c15503c606f21b0c04101d500f61258179007a03aa1afc81d104605da1acc4c9099605e20b6c163028e05b4531435388ea11cc0ba435189da13dc530434d949e0dc416a434b911622540bd41238d8a048c360433d94aa01c403e84bc866b025c070433384622a0c11a43318a02271c526427182ae09c2197c4cb02ae1262196c4c1154e12ea195c94712ae298a193c66b12410c9652587c70eaa1e9a191c913121e05ea18ec58707790c563c98a62862323dc529430986d6293a182cc9719590c0e4ac892085fb190c3bc42fb95d61b2a168c45705a10be647e8af511f5077e52381df154e076217bc27310710bd675181931d490bce3da8a4a85e3103c567840a85df373c6f142ed9c7a061c71f42d79d8a0b5a15bc2b714990bae4ae8a5285d32b442b042e78efa2922172c45d0ab50b8e527851306d50a8e1518ece85af0a8c76642d592c6294a168c5730ac50b3e2b18ab30ab10ade428884b10710ad634586950d8d)) (q (ReplayFast.packedGroup 6 0x1bf63ca817a8df70cc437646f9996e32fa37bc0350c251bd60ad822e8de313d453146ef99c21e5467146ed82b61262375c507026210ba004c9cf00111ba63f085008dcf147452346e586320c4c0ba44cf8bea133a35bc6b702ed1b7e52a8e670556166c7368e7b0cc91b766a282d31a8d1af616281748d770d6425d46b7800205d2359ce25086e389a358c647094204ac2834663898e198a357ca1b0c9e080c09885068d531dfc35446ad95ce1352355cc11181e04dc09e81788d531e1453146a79bea382a347ce0b1c391a2e02a85ec821b044c08686c28d1309442504687949e095c0bd87f309a51a16211840c8cef1fa4255467187a205e2333ce990a3a3a6a332c3f907de0a8c2a3821305ae088a331c4c514c1198608881170d85197e3fa87e312de140232ec78302f5195632a8a548cb71044564840c8cb3114458584aa8253294c32784a1029604a436346578f06141a32ac4c50a1212f2329c7830c8e141a328c95d0c9e17f436046278c4e07e20e9c9c303a519060a281430a210456257811509ad18ee36786450d8d18e62bc82108c6313cc0fd462f8c9607e2316c2c302e9188606380c902e9187e4e689b9136d187652684f900820ce230dc0c70192177230cc9cf090d185e4e689bb136d1856521803b027a038a309c1b9153e06fa308c33b0c1f175c0dc45c384ae1e3c2e1460d828204fc530460b95fa13a2304c1ff03fa1722303c6430d9e1b32302c29109d1180e22d845902e917ee01a833488e325ec52b847114a917de0a7816b098517ce52180c70bc117c63f18500876b0ed4526449183ce00fc292433594860a3419a43ff82b613fc16683ff15ae12422f7c2c109bd17b601a80c9031a00c2168c2d114ad17a652b857903fe0e022f3c579011a0ef22f1ca570aea07f410845e194860a3404480e08bbf1f0c3d484e885330a6427445dd88de11b40ba45db89fe056c0da8aab036d17660df85d783c6079c0bc45d5812e0ef22e9ca4d059a13fc19c432d865a29522e8c2910649173e01f81e70375173652b89fd12da117a2e5c67903f1172618f832102e9171e5728a43008616f407080968b8b25cc4ba81768b8709cc3c482568b8325cc2dfc7f50a0116f62198933149916ee3878a4a8127024c2dcc285045916de52180e9150a038a2daca43026e16ce04880e4844f393471482268b5f380c70a45a79bae37ca2d2cdd71bd9168e6d88dc68aa3001c6cd45439b0a366a1f8cd851b41089611283f08a83339c67d453f99ce340229cc44519a114de65d8cd08a6b32ec66b43e387c632b2104c209191114ce6378c888a630824641443d98de320a1f9c3f30a8638121f9c3e10a8237ba1f0c3e10a7e37621f0c2170a72372210bc1ef087a36ca0f7c00707e63672003c3e103de085c0038d4c87c30f846c341ef8a6207bc29b8d128a6314bc29a8cfc8a5f14ac2998ce88a5711142988cd2888b11142978cbc888b0f8c2958cae87c708741f18c98843b082410e8c84841308541048c7087d71ce40f8844487cf28a43df42f594521cfa0d4c1a90aa1072e0d48bff03960fac60b4215835208541f38c0085530bd4154454985ea15221fcc3f90a9116867398e808b3f39c4740459d9ce639fa2cdce711cfd16667298e628b2f394c73045959c4208aa2c9cdfb1c21163e6fc8e108b1337ec70745839bf2383a2c0cdcf1bc915fe6d38dbc8aef36a46de45639b5236fa2b0c2211b21074668381d08abf34240e8455d99ba33ca2adccdf19e9156665a8cc68017002c65245538016328a2a8cbff042906a62a881a917a915465e88bea84033b4c10042239da2080210dced31dad084e7688ed6818b031464641ed818a322a005c0c50016323a0d9c1ed18e503162a882130446086c06281b3187d15460f68c768a9707b463a42019daa0802151cec705450aa675b82a88a933ad415444619d6611822a3ceb108c10bd674682f487f33a2c17a43ef9d0e0fe21ecce8507b108ae717822a845338b411442ed9c560bb41f78e3685db0bb472145439bd615066ea853f9b8a14e66d7843d9b320fce1f08d828443354c110421f9aa2087a10ccd4f04310fc66a5821687c3001c1f883f31a920f846ac43f387e6359a1f8c3f11ae9074668c81d0841b345c10641f79a2a07da112cd1103dd001e29b8225000e343c21e8d1e800f001c696453799f214d66728533999e14c665c852f995614ae64a83e3990208761048c6c842b30540e5420987d60f8c10e8215186e304c10443e387c631821f5cbfd07cf2f445f341b196ca06c211dcb630361080611d820107ce3b82100c2011dd108ee11d83eb07ce3b7a1f5c2011dcd0bd617a8ea107d63a5a17ac2f51d550fe61fc8e9f07d63a521fcc2f51d510f661ec8e9d07d63a4a1ecc2f51d4d08ae11583ef1c7508ae1768e46845308a41f78e3884530bb47224227844e0fbc71a422785da3902110c221044e0f846b0422787e635ba110c3f11af9087e10f822107c2357a110c3f31ad9087e1f88d7a8433086410f83e11ab9087e1f98d6a84330fc46bc4217842e08641f08d5a84330fcc6b4421787e235da0e8c1d1042e10f46934217800e34d2106c22b041a10f4692420d800e34ca0fbc22903ee10f469141f7800e34c20f7c22703de10f469041ef800e34ba0f6c1ed0442031461d821883db0f8c63241cb8396) (q (ReplayFast.packedGroup 6 0x47e236811e8cf722bc33d45f1917217c244fc7430c4618fc0fc41a983522922004c95b0011196632c8a4c8c17182c52548538e9218f431185ca8a67152c29945b38b66290a414c74310a5209e414882702ed22563f689bf095d222e50084809113286c24048878e96117a1a9ca5706a60842441c05506cd21fe2f284d490fb056c11642f985f2294a43cc7ed149921b670e822890d7071c24248698bba1caa433ca57113628043a2874e90cb294c44d8a1b0941216e44d885a90c7226c52b485d941a12b242dc1c710af28043fcc7450ff1118e231846502e9214e31582fe833b10fc20b40cb81960674521444f889e165a428cd811b11213e40a8a4c908f03040c6875887170e1c1c58a608bff08741f183050e0e31f202ec05d0bfe291a420ce07107f1efc70c82ec907b1d4c3a88176907737f41eb8dfe80cf008400f86ab148619b2030c06100cd20e63278a528d1f37d43478228871736ac1c58dac906f0dfc1cbc7e50a010e1e6d68dab070e0e5c41aca4f086a29321cdcdab159a36b21c5c39b0716293a2d7c5af044d20ce41381a680cf019c118483194961f043d584e8901f256449589208c4f202c19889b6837f06fc53d81bc8637141c57d850a861f1d0c326862681cf039c521413b86360c3c527880f149904d6331813502760d62417c0b102f120b61ac882b845e018c11a48259492332c2258cd519d51dc65218be50ee11e2673d83ee87730ee43c443df87be291a0e0c03b03ce0702054c4b7015212f22fdca430846290c06485fa9047292408786eb02510e9e45588af02ed0bfe45781c58c9a07e208fc3a705820bfc395411d823a047c0e2824a903333c46658cd490230bf4377817a85c30b8452a42938dd6141c1498310817f02fc0608174901b1eec72e48058a26073a401cabd0781200652a850f096d136e26d8a548fff1a0c34081768fef0b2c3fb47fd8b7a249c1e047fb8eaa1fe650d89ee8fef0f1454283be8fdf1f1c21742e380ae0b8a3f5c4f90fcd1dce3b9800302f11f9e02081b68fbf27fc4f745f192e617c20eeca4703b629f40ee47dd829e1f6e146822e8be320442f847d98fee12da1c4c38914c11f5e2de892707791f460ab84cb09391b3e6ca8a4f1b6a36dc21a8d810a851b2638e8a468cf719ec31741f381c2018407141f19922324c0f881f302f10dae367836a80eb06dc03a81b88d8b1b1457886c88f9f047408f8a608c0302d40bc42e594ae15cc172405d80ba180452745e980ce0184116423f94ae08fc23a85e906a508fe52b85790a4214540fe823e8bd308fc2f442e18ff20b845274771820a08543b88bf88dbf15e41de46b3948e05940f181da8ccb24e44a18a628367057463f8a4718d61c1c0d98c87193508ee11d86de8b2b08ec332444f8d661652113c44f0d66089a1ecc23b07b10bb635982ec8a9705742a542258dba0892003c15d0dba06c40038da084331b7410c452f82ba06c42978d00843f1b7410f45618dba15820f6c15d03d91f360ae81b2841306c40ae8208818b057406243e183621b740ae83e11bd907be0ae86dd036207ba2a8c1b102ba1b742a8453982ba06c429c452b82ba06c429542178362057436e82171b8d14c60d8815d0a611f2e0d8815d0a5e33ea1f1c15d03620f8a10ec15d0362087210ac15d03620852082c15d03620412222c15d0362111466b4559801615621fcc23b07f10aa611d82a88a9308ec2a443ef84760fba2ccc44f0b31165e227859684531acc114422b8d66388c11547bf889e393a3ddc44f1ca119ce337867302ed1ee63378673038d1ece0bc835905961252073c0e714ea03922edc041051a176a3d3cce1050a338a3d1c307061a05d23d0ca570eaa286c242479f88460aba336cc110dae303a0cdcbcd179e066c3368a4286f339d43b98e7686ef0ddc1bc8a608f332544490478f847a0b741b847118b0e1c423c4cd97149e36e46dd877d86fa367c3bccd7f1b111ce66da8db706fa35fc2a1470f8546151c16b877883531f1c3a981a88ccf201c406817689bb137452a4553937e26da005c15d0aa6002c3838c7c801707b4005444f9c9211c4725423b889e293c52a8e9b0cce1ce20d8c77d03621c3c52185eb04751df6526823b008a06c2359ce271c4a1acc3bdc43314851de676c82008eef19ec32481f88eeb056c0db4773933626640bd451d8a3a143c4db47719822048460746538ca62922029c0530eb11dae4b689ee8ed3286c51085148eb300d4018410f8d8e043c360474f94ae286c24046579492190c32b46d38da61b54531474d82f617d409147478d9e190c363404980660124018473f8a1e13aa37dc9bf0df51cee52684d509ae17ac19881b685671924159473993a2291a39bca4d138e11420ccc9c303311cce162872a82c311440b084ae8e570b7c26f4433928a10cc5264729807200c214ac64f052919de52682570cee05ea390c17103b51c6e526825702f61fa426b46ad8d5a135a38cc38302f1002650c80088e2f294c50d864f093d1c4e73d8e7d055639947344711812e1bd217ecce10f22338a0e5ca4904ae0ec417e41a98c9210ba082c1a9020a072a387c23b008606c2386cdb50e1736246cf470981ca00ac0704707992207ac649470582f2175c01d86128d63294c3588a4882bb30d40ae8c328e0729540d08ac309791bfe0ba80870925) (ReplayFast.packedGroup 6 0x2692292c0390a4927a63dd800510210d2e660834a93cf1c7452549d7901a3abc4eb49e583ee330467f834b9996209466a834a93c337c442049df93fa27ba4edccff03ed021604284c093b32f8c5218bf90cda14e24ebce6d1cf61c361f7870e867f0cfc5264571851e15c21a0c70d13490cfe1a08a7b067d27564c3817893a715d40ad84ff08c6124a4e5c4ff0e990ed612b83b49393179422849c794aa292c287871d148d0a2e33f8959138506e614581b893671fb44df89b2938b01b424949c3924e205449049c182ee26ee32588a68aa315440f785a313730df46bf49b38de626424d8c5430b45259e52684270671221e52b8a01110d25960e3839492c3257432786c692af054c26147e58ea61f92386cd97149e29346c0837d0e1924761af85be8fcb193446447518ea21d4c1af883d06fe21ea2dfc7e512de16fa43dc7e50b7d203e49e87ed095d053e0fe814e8e73365c5278d8b1b3e1ce23a3c961090d18ee44b863a856718a415946cb85221ed44c340f181ee03c41b586cb15d61d1a3ddcce112b6338a3b8caf30d951b7641389551241053e0a784c28c73295c1d08638876b19642f283b48067207c4074031806600c22ffc5510b45091e527824715d6134a2b3c87b02f5011e0238a4a8a8f295c2b3858d0a290fce2a382d6847724743b8422792ce0bb411d41b192ae24742ff415d92ca24744ab87bb044e1b740d8815d07e638524d4c967047516564b385948b4725942d1400792ae24743dd80068a5f24744ab852e8b0325942c042ef92ca0bba104c91d04110f864b2891d12ae1eec1f04551923a255c2a84539923a255c29c452b923a255c2954531923a14c23e5c91d12ae1f2a1f1c91d12ae0f8a10ec91d0439041648e8104860b255c182444592ae2474222455992ae1562005c957001632d466442a392ce0a8a16bc96705ad26964b28dca9347255c659499f92ae32c24cdc9651b9918ee40f863a9333056c2ba849c85f70bec3634997949e25742fa8686808f2954287871d148d00c60238030931f103454a84148cbb1e0432e498b82a2130a4c4c03900a11d360ad85750925102e23b840a8c7724ac33a87988c3b19a44ae863b0e99085e52684270c3907be4ab8965123a07bc2d18969042d1c3e4b385490e1d261e0aa81bf00f608d24c1c71d148d0d2e6768cb70a6d060e0c1834a92ff1a8c25747e7937e293419889c10fcd25ee52b88a30b9914fe29f81f691c301044b9475d8eba25e4470497594ae27fc443497382a202d627f81b680fb02d403e8178806f01a401b882e8917122c24683bc92d7293427f833689bb056c26e49699b2a0e6c6cb49679d821b9c76149659b820e946e1496399b620624afc1710dce1c0a171c2e3149d256e142828102f11c8e3918191148d255e65387571951253e52b8573074208423abca4b0eae2922172ca570b620e841724947805e05e24a2c80d1cd9208640d882102ed15062a0822492830b342b9849a927f15d411a49379486024421880e6881f10fc061840e926710fc0618412925b05dc1d38500925324c42198414923f24745fc866d0439085648e82150ee124765e680cb179d246e3df8da28ddb13cc37649198846030c20849179026205c0bb4869847a09ec1bb4215842a19b220dc41b10d124560bc82cb04b5242e521811b11f111ee52587af08f50e666d583991b59240e0fb8ceb19fd24060a8849280cb0ef403283c483ef1eec0fb42258f760892106c7bb0419157e3dd855e83a31eec0e841ef8f7607ba2a8c7bb0aa1085e3dd82168da727c4369480f8cd6203a067c66b12622482028c0cf00a200c247ec5690ade07a247dc56f09d923e6521803b0b6d0ee66d283b891ef056426584988df333bc40c844b0df113762c3822e89b7136c26e8178910b36ac4428dac8ee713743b946518ca21f4a2b8c57109d923d66d58dad01a21c62479c00502f51dce26d877291e3023c075407980f2126a476c0170022094a475c0170022094a474cdab069636b2473ca4f0a32015c1b348e5834e292a471c519149d238652b88b109091eee68682911a1503163dd80c511be321a062c0c5193d237e6488c9318fe2abc63e451b8a36295246ec5b111b70e8434248d98db61b840bd407f845e01fc11848d78e3a292a46ac64f021d1c7e38f8a4a8ffb249c2de87fd015a0ef2120ca4302ea188412048d185b6137a467c6790cfa05da465ca4f00ae10fc1b341e983d2079453048c98c5207e2462ca53093e2c5c270402d949a107c166802c917f382c436880c917331ac2998c9b193a1c1c63e843c90af0c0442b48b78f8e19a436342e185c2294a458c8b714a521a62128a6090af107c20a429592ba0a5211bc235151208da2cccce10502338a241c9fd0905156e2ad8cd91995120e52b845f1612120a2cbc6790cfa071a0cdcbf903360412115c22b0b310866115859683ef07dc10c41ed83da327a3ddc0c5194116663dd859885db1eec72f422185da380c70d421f843e1b741108d92906f087c6c747bf843e3632176c2ed0f7d08a670f82288dcf294c5108a488a37146c52789d30dcd1cce00a886881b7036c41b439f86260e7c39945d59136215a060c5870ba9014e06080528d5f1abc524465f9026197a2efc5df1495170645985c0914f1d2431585ca8bef062c2fb4447888e2932423c051108d)))) (q (q (ReplayFast.packedGroup 6 0x293c52487e50b7e1c941af42618bfa1f4c14a40b989c602e20cace5b1cd239f41f782a90436080416b83d9055639e208ecd7f01a502e652480b91496294c08e8a010ff225dc215411d8aea31ac1308be5042a14cc5218eaf0172112c4e58195149e10d44058d9519ee295408e82ab08ae39544cd8d7f1496294c224851b1d061f34062800b0936132473384cb099a1aac38e8a4718fe1b3c3838345198a33042ad8cdb10320a8c502857f0f7e368c6dc85810f8e051c145895d0856384c3fa824704de0ec435a8bf9088a33ac4ed8d891b3e280c5178589089e166c1fc821b04020fcc1f78e7b1cda20344368e0b1bee37742d185430a8214e466543b190e61f1c3a085df09d21ec41fe83b104e6282450b84f084c302e4212419594aa292c28c871d148d051e50f874681a70fc450189a5086a365c2a140b995a616a452a811d0556115c72a899b1396292c28d8a5301a632dc315815b0aea0cc405c8a0d0936129425184a70992399c265814714aa292c28c871d148d051e5278d950c4e1c9c391871d029e291c1f28d7f19ee31ac3e680c50016330c2ad82a3086a15fc63f8c87148e1c1c1a28cbf19b6206450287bf1b4636e42c0880b089224f431d8e1314921f940d381c70fc20984131811509ae332c3ab886f19aa204467589db1b12367c5018a2f0b12113c2cd81470d9e08545f186690f8e06520a3c63b1c2624f421a880b1afe112474187e5034e071c3f08eaf022a135c1fc8ccb10de086c29b8811040215041f9854307de168c73d8ddd028d0f96521828d0e0a023c2f4822d04f6298420e80e70806137c31041958d4613a20a3ce6d1bee22fa08eca4914a6295452589cb13361c745238519149e1c9c28d819b146a202c22b8aa70e46053c521828d0a1205fc56985a90fda26fc06987510c9a257433c87c70b9614a429384e9028e05fc5218ad30b521fb4061811d07ca10dc42381150e8605d438d80e911a218920a3c10f0d821b1c343805d028e06140ca8a4307ca0fa421b87590f7a1d0c0ba80e911a228ca0cac1950806188446884df05c21394460874301be04dc38241959486038407287430086183449d88c10cb206544228273143e23fa51bc681145928ce09b81788c4b061412542db996e332c112411d82fe290c04e862501c2039401a80430f9e05d432c858d04ae061408e824b05b60cb24cdca551336294c52589cb14661c742ed8a468c33287c30c4a358a36066c3f28a489467146c521819b0fca29224e5c9cb14862934525871d0bb6291a518c58d0ad6148a4e5ca4b149a294c52a899b0e3a291c28c8a4f123a1f94524486990d209e41bb491d8e4a24740d347e58cde1f922dfc7250b7e069c33987e49337115c4e543eb87d632423b9ce750ee639da3b5ca1b0ed51c361768e6d055639ec2d0870c8e570eac395455f82f60944273421f8abe087a0e8c1d1043d15862af8560854707442b0421b8546086a109c2a3042516064cd8580945f266c6f049a39336377a0f6c1ed1345031606289a2841b3414106499f993a267a119c23314990d8614883608ae315c45254a298ae2292a43dc89910f51d763ae8a568f7b290c01d813d01d1036e06c80da8e670044399450388aa063c279873e88b30a443de44259452292a1dac8a507690a5e2d48296873f140c212411b88b20e7a03ec06b00f9012e01d811b03ce012c039491987422462516c9270f3108be0ff8089045d28666088c0f14321aaa484c90905aa1282515c3a10846196a512c7c709d11fbe524864f0fdd0b6616c84de93130c344c4409f819a021604f80848f9706340c58174844b1f2c11249c395a6103a4c4c18d131124ae1d08a248a5f379c6f841d5874207520fbc52f03ed118e2ba846304211dc64aa89c282470dac3b881228deb15d437a474d88c61d3229ac3050a69215e1d08856864f20544aa83268dbb24ac33586dc837706f453a81ba836706cc4cf48b99172267a4d2cdb71349066e4df87250e4e245c0cd4a298cd21f1c2b849a9901a26a2443c47108ae221a513c681104d289620f8412944720fc11582268e531e8c39447c392da154a31fcc11181e18fc355449b89362a7c24a456d8f8613a2215c8a7034d0a5e27e856d08560a5c27648a78c92229a374c725034e245c37448c9919205da510c18511e928762258ccc9433001446c4a1587aa15424fcc05901c106e60f281b8910b0bb473645679b5636b444285668d8b17d436246cf98d6291c63f870713f10e6e4d2839b0d9d28466cf8a02941b15f42638494940f153c296822e91c7146c4b685530e3a202c471419b86fe26da05ac0410169014e0cd821500a62f8a09cc139026912c614084b0940b340c10644db9cea136c73b45718e821ebc27444258b5210942b8499988ae0d644cc493f82b624fa471c8e3148d0136026882e868b326c4cf4339868a0ce2241ca5712da120a315c4570e990fae1f58c92876b18ac1da4a039b6a269231fc18511b10d161a283368a5318fc29449fb8f9a03144d18cc51492258c41e8cc1047627e621e830493eb1f1c283477783fa07fc0ba423b84760aca3a1c043008212ba1dac7430eed08ce49e83b4846308c454e823293e70c146604461860a14da078c64301e10b5e23082d693db362c6cf49eb9b6a26946ed40bb817202ec0de43839b560e0c6d647398e72) (q (ReplayFast.packedGroup 6 0x14bc7064911937e0e3a23dca4b0cd211ea1f0c90d1222298a12ac2551436147a0aec3e10b5e05742248dd294032954500817885770aec468425b82f20b2412d4a419c1220fa3efc74b0fbd01c652381790bae01c40ee4063812a018c1184a3f948e175c0bc816503b928f624881789477290c0f185d7049628e604880e6946f022c0734a35815205e2519c08b02e928b652587a90f8213a2401c5d703b91c7e38f8a4680c701ac40180629127152c5238c7f190e224a510ccbf1492336c37c406380d6018c1df497f89e6056c2eb818f037518465218a4d008207cc308457d8afa25fa1a5c2150a96321c1a2834a8e1f0fbc3874a1d884606724a3c0a90bad21ee52b857508ae0842357ca490f8e1aba333c66710f521fe43a887e8a7f14ac29f4225999a0892221c0890e3110ee221843b03d11f4e22a83590dd91e2e3c585c28ef735fc3e9442d885a1dea400c467100112865298955094121f63d78587012a0a4443e41b78522056c0db481b8eaa121203ac61300ea251a193c931115a0c9a0ccc7b713ee06623ffca550c060cb2386c81b0ffd0c16733870d14a907de10a854b190e0d1421e8305069632dc0fb8cca941b1d5c30540db922e036c0bb468994a61bac3444a0985ba0da2500c35905ba12fa447c15909961252433c80914591f6e44788668e33056c3ed438d871a1c6203cc079092502160ba8777017e0212434c309014a0d9a397c17104050bde526880b05ed19060fa872e84ab095452945b9811e16e21c4c95507110ec6521828d07610e0e213825303390dd61ba837b07050f6e16e837506e50e260878128870b338467183db0f7609f41c28388828b05142d186408a4f18842064383914e21a2068ca030a4e0e0c06887bb0a8127ee524883d0fdd222652b8755111110e621c845293b3013c18449cb88ee104a445ca570e96222a4e0c621082525fe453822c92af0b5421f882290531a0441448f384922702356c6ad14991cbe0b8872f039d229e141827f02f117de0fe85f691271c1c1a2476d8eda2932433c89314c51416282850b160e29223b6c36706e6202443b84d6810307fc040474f811e03a2315c05d00ae1b02251c4f903f507263e381c88907065c0fe816b12ad104605180ab06d1102e21f840a87b3015c21f88cb10ee0dca1dcc96d0ff50b5e675820c85171e44479895a84df24f44bf40479496011c5298899113a069a05cc215084a2f92023c0470172120a023c76d0c56011c52a8519149e13fc3a740478eda011c28c8a54808f292c5298047113a22640d3404790ce011c1d0423b8f7e1042023c51b1496011c315833114a6219c13784ff0516384c5278a4d086a35fc52a82ab1caa1db46ca89b708e2112474187071996292463587cd018a002c6f384a30aea1d5473389770936064438e8727034e13242658c7f04761f9464386cf14860d141a5828d0e0a33dc66289fb041a276c3d3855b0ac21efc6c4857f0772367c2c08a030b0628bc2278df50b36382c436880d1cda39ec1f782a904260b5c1ec8e791cd2396441f8e071be237743e985410a6e32dc453428b949a293c145422381da1bcc11149c7937e202c4db462b8c56292c5298899113a069a4d2c82b02f1266e3348a289303010421380e2835b06340d6462b90ce2954137862a9277193c283490985c21ec4139824690cf295c241889b14a51d3e4058a4c8907292c52b8a490eaa1db452a8a530906219c50d874f0f42162c238897702b6126c26584c9034e06443f2864d14860a34382808f045a0a1428387c6920b006c00c801d0e0923fe6dc858091832f8c5218bf913b219b445f47c390161f0a45fc54108960b6a412c277025a080a29cc2db0a72209243cc4351b0120962258540903321e425747f9930212ba3e9ca4f1b2a10d44d843eb8dde1e9c1f547bd8e8603a2251c4570aea128c0d7476d8eda292a3ceca4d101608ca250c64f09410ce65278d9706fa2842122c2450671128e251849a8e570c4c3954775851a1dd23b8c7cf01c90b9e40880030f75086e32182e68403086c100476d8e3a291a3a8c4a116220c423a3c67f0ee11ad632486c08a7f14fc50e81f6860719fc18142299c0e08a20cec0c3033919e641b8da28c4b382411445bf944223a22d1caf505cd150e23b819c8a53256c11645279b2e293c6c580d31b3e35fc1be8a0284df271c1374217949a0c2c10b42238e8219743b642138426088a278c90504e5138e41289da899b304446c8c0e894f18d432384e6856318e456d82b0894b2b6c108444592de21ea215c105087910466d183fd9b72268a1f4cde70b490f961d08339883e263a158c3a1056109be525851b06720f94527880b0e3a291c0cd8a5314aa2a9c51b845711c602e41378a490e46053c39387510c9a0fa406580c301922894129879d12ba06bc12a882287d319341d084230af2025c208876912120f1a1f2ca550a32292c38e8a468763010421380e08673294c525833913fa25b43fd8a4886732924529826f14960ce4527891d01aa0ec452a80b90ea219340bf8a4d0e461c745238aa707ca032430d814f0c42094c3d184df096606ba1f2c28d084e0104070809d0b950ce61378a4d084e010427f83388763292c52983b1149a09bc213804109fe0ce21d8ca4f123a1f94524426f9496290c529826f14aa14644f38a4684df) (ReplayFast.packedGroup 6 0x338417e86ef0b321e9c1028207007a211c4c1403d818605d41298161084e0aec01e42eb99d6335465f81b30bfa0bac41c41ad827633dc4ed821517ca292c3348ccb14922f8c14681ff03fa2acc2d087570f46293454386a50d46224452381b3197e33546758ce105fa1bbc102825702c21cdc0d68776912308545f18be514921d5c5258669150e1a743e385fd14a61356327895d0d990586526880b04ae058439b84d5137e0b4c24946379492223410a8be50eae18dc5258669150d18de446821517ca1ebc52542238f5e18dc5078222911b22e452589e50e3a1b3a2e1c75709d10c562d485ad14c105ce439887102e60c542e1471b8e3629322ecca4d05fa1bbc38d42b7949e202c343416f8cea15c2088ca491496168415b871d03662794367821517ca19a43e38be30eee291c3ab8cf714522a1c4ed8cb705221edc3d586a50d3a1a8c65f8ccb19aa33ac6718ce10f2e1bbc17e86690f8e00044ce89ab034e23ac32481110082176418382ba82c3293422884af04ae0b4c3958a4e822329340b0845102f62234448811114c605bc366483990721b324e4c6e715050ade15b871d14950ade0d989e50d9e08545f28be3056e294a38dc25713921c6a15bca4b148e1a2c527895d0c9e00d433487c70eae2a1c0db869d0d4a1a8c4ce84ff056d2a661d082d0856f0adc3664a978e4a0e9a2d0c45714a9111e2d08446952b32dc65f8cf71492332c66a89db13d233aa549c5c90851176667087a7040a1762547cc8706891ad646786b502ed2a363d18a8b884e149a544ccf71409279667b89e48e1b1f2435443bb8d021a0c386892c81571b9452f4037806e092c05583ba83e70084011801d0ae626ea071ca430242039203ac0e303e601d2543ca4b0f8e13a24caccd919dd264e4c9899514c5284650b8a1f02d907de5278d95086a28420decc7f148e31ac0fb407b8dce05c40d4407780ee01ec0de4a85949e0b7c4734a8382e21fba16cc2d9148d24964928a6287131f1c327838893ef29243e3864f0dd52766523816b05b314640e742bd857a0b621e6cdfd079a37fa4deca4f047a14644ec878e929b08f416e81aa901f203c5264935812e15e409c44ad937a1edc49a89f709591b1e36a894d0d8d23f602e851b0e6a073a026c8fd009928f6163833e92f328f452b43e187c237fa0fbc70703ed02d60ad80b484bf24f412f462f916a18ba2e9c979038e09d43174137826e024406f457b949a10c402085d287a715ec1e983ba950329243aa87ee94ff078c30942bf857e0b6245bc2d5107222da53eca531bce11246f88e0b1c0e0c16436883f04560c121c9c8770726293253dc715149516865868450832b16840ca4a79881218420b3c4ef02ce134236dc6db0dc219da138c271144a29de010871082a7054c00b87770aea20aa53ac95d039129ce22b86630931129e32e8251094e05ea538c715149529be32789550f8e19fc363492d82ee1fd44964a3d92da28f249bca43023224da536ca530fe623123a8c75114a5299623f8003072d17162e28a5694a309d43fd42e98dce286c17445c58b8a28f64ff845e9473194c3434a3188461c42512c27113651cfe1908846849f13e4127873e899f293c43a84ce84ef294c52482771436208a3c7c78f02f116566ed8df70b26113c2cd8a510b29287641f83e987d2382240ec7570e9618f2252ca1b13bd111640e84448703295c252838093bf226c4b689de9377115c4d9c17906b228f24c0c171085d250e2fa84d8913b0e8450e483380ba17f435947119486092c51c817889af293453284d6808b0114526463d851a1c420abc15703c606ea024c04902e9188e311863d03f11cfe0c7873e8e7b1bbc52441ed83da324406287cd18d62ab4649473b948e07ac39e46cb8f5e1b2a36ec96f034d028641980a08a7f14fc0fb438386020e0a356c8970db90f8e356873a86970f8c1a540d181a2293a231c46314ad09be1378a4c844703f4111476b915a1daa43fc0cb14491e2e50789b281ab03540d3417382e61e2a400c80114a906de3da81b68333250c0cc414590fe29320a1c1430289219e44b88668fab2604521448388de120a158c2b114ad06560ca8a548f2b1c74525451f8e3a292a24bca3114ad0ba652b82e90a3d117e52b8497163a117a18dc31b1491168e52485a30a211a2e18c868a85171e5414541478faa051a395c46d0e551f9644e87e48ce322744dd43978ce237f2077c01d003207c2050c727034e1c9407783968133026405084b6935339544d4437180860382014c37100520d9a4bac96d12e9047608e8a4c9037206c52b484f830a11fa369c9f70da5128e536813b0946213a536c81f149d18e652b87770c7129ae2e488dc8b6704cc2d9463188ba18c2534c421083207a251ec2cb093519c66ff883b0ce11b2e3da86cb147923e616680c082730b041de4135949e0c5c5344133826a04e409983588b6723e42d9835894d3144c46545ab82d605d2276c5ab09d9299e08c85b291a30af44684a6595ca12aa4e5c2c509291d1e44b87469337266c5254775887e272a0dac28d02b61dd455581b48c8319040ebcaab03ad297e211893294b7296c52b46c1937e010452641218d820484366404d80ca01341e24a5d94ae22b452dc88916421e8252ccdf70b26113c2cd83f904020fcc1f78a519cf639b4406886d148b))) (q (ReplayFast.packedGroup 6 0x192478c41f0602150a475c43101160ef236fc6790dbd21766c4885c91d329243e348df8bf223ca1e4c2cd0ae6206403283c8917f27cc29a48bb888a23ca45cc7250fca092448e487180ce0e6242ec79110e116566e9859483a30e9c0e8446588ca240240cc2cd0ae60f121dec2cd0ae60ef2403c7b110b91efe40384f88b7722b40e8447b88f62f942dd8c6b04291df614389ee8dbf0ff43be87be8d8332dc41c44558b2216345304337859a0d0a167c45514a90b1e47b89148343025c36f40a5938e26dc52683310d820b1c2188337016602940d040e994860b3c07484370086206245bc9170a4104f636b813d14851b2652783690a321b22458c1e7009e01ca454c6f9196e28823bdcd890ef5225652b87770561224e0c781c08d430274350843691231724281488d94a6257438b41d192620742445cd8b07e106561768e6d032912e652a84b915b612ea320c9550cfe142e3e388d4879f162c1e743db8a32015c21f83da89f31f8c2e0431b8a0e0c6c320850a8923063c27c849089d713e4275483594ae09d452d456791d2159c526837d149d0e6647a839910691eae52b88b30f4115b647f884f0b010f2e33487ab0ad907a60f48a6907960f021d4c215075231aa440c3f101a61efc6ed8e6714b121c61fe87bf109f25a46cf41ab83562b241b445eb9486108c19a4487949e005c00a86e5090d01162f58044842b08541a2899f11be02aa197ca530c9e1f7212dc32f04b5073e0e78a4687930f242eb40e181c203ac33486d705f5212638e87150bb6291a423c54103e2118241cc5350ede199a060c423018120de5fc866d0a6120864a48923124120263838460900b255431547dd94a6257446246679996118224cc499157e1252300c94100f2180216bccd505ad11ae333817680b7016c4fc4105820a0d144cf88df08550e6e29989f318d611ac1cd47d78a9615663678be4873b15641ce4737801614dc2ad86f90e6d082638682088f7f36ec4d147999b7628ba2c0cdbb0b011e5e6dc8a2e822320dc0884791906e36923c7c7bf02211dee3df8da4841b33b4106476f99da276a062c0c5198514de0628cc48017031400541b1836214da299c1b11981085610a85328a9708542a54105820a14ca1c4c38914a51a963c78a4e8c6b005431a44e185aa138229fc82112590d2e1a5853e832f24e4352414d832e053232dc65b14a5149e18b852686e70dcc52342ad855a291a0cec3010339111e2238a4c82df05bc525416182c2295a12fc25f14991d6e21f88b68683299c52140d181a20d02377c97514ad05260c5814889cf191c27342b391520aca2c2c0110b09054e32487530b950366007815281ab036406a414382862922366c955074e24820f6c7150bb61e5452341d190121e6205cccf718fe07b45248ccb0d9a02e40e888930ddd0c3e45a830e873b156c1ce4737940a07421cec39d03a11bbe3778a048e1b04142a546f99492332c22589948ddf331466c86f88dc7292c367c7c713351b366658a49001615742ad844b196e330a2fbc3a10bed15ae0108023003a1b9c500452b82361882143c89b14a508d62b58287046905260b58148844b14ac11246a98ef62932347ce550b12113c34789a88d4b21c43718186886f290c21b80e4881f0c5c2074641948e07d40b886408d470c04495469d812e15e426cc1fd0fb9089645f822489a716645324443802a00343bb84428987092c26c447582a206ea195ca4d0956114416987d6815f02bc2494217949e09cc19584d282bf0b4c3f68216829b05340af84750985196e3278955093d0fa66e985a707d118d65218621146d139e31a8783120e139a1cdc707148d0ce619c839b140518de52381e9031e07722fec8b114ad15962bc85b108ce15920cec427033917de21888f88bcf295c45a8a5a8b0b00542c245a183fe1ddc2c2c2c313a50ace3ad82b289c3193c270431d811a0c721e7c9ff07010f261e783c903d113b62c2828f084213b2275c30b0b6213aa156c057055915de3c88a4883af295c44d888a839f075c0e745639b2e293c088857f13721efa293c13b060224445264521912a293226cc03b01d512c650d893a890f293c21f8a8482330464478443d91762482216ca4d008213e4213830b06750f8638e8a4a8753291c63e846b151d0e765108a04872710b432d4373831e201217ec6a90e1a1862175c7ab0f6e298a15dc84f072d081e1f08dfc840b0ea42f341eb88de17da0e1c1e302aa12c20d6c4230a4d05862ba84570a4104462b1857712d2368a01ec03d17f2041445c89e513ce1b3a01eca550e4600f2055c2150879014e1d080aa807b223431b8cb703fa07fc01e86e5035a293a01ec63719ee276c4468a4914961f1c10a8be50cd2332c65b8be30b421d5c01e89e7111a08545f18be50c6e29243ab8a4b0cd22a1c351869d0d4a1eac3db81ff03fa014c0ba82df19ee276c665828d196e044452381b300ae146465f86b319aa33ac6708ce305fa1bbc3d382050f2e05840f5851900ae0b7c08481c3150a0dcc0df81bb071a2934405873683d7077c1ee81eb152a232c3e385f509b221241ce88810d9a298c3b7848682c333dc4ed8ccb196e32fc66a8ceb0f4e291c28c805705be0b640ed810903ce07ac2eb8a8506e62a541c98942807b293c54386a50d3a1a8c1758a4914960a340ff81fd1566) (q (ReplayFast.packedGroup 6 0x43608b810c83972934524864f149e257432b81cb04ba0436086865881e715bc407869909cd020621183a1018607ac535863501e602021f4c05d03910f4e393865e860b07dc6ed40ed9ba6365c39c8ddb1bee29142c9830507d226c41c180ed1bce37c21a1c431059a0d0c11e837701220f4a32fc3a70cbe05da307c64d093d03b61f48e07136203b415d41c98cfe0722306ca530c02086a24eca4f135a26d424e44ef8d9e292224ec4ef0fea069a004c7c900110b4633887250d5905466e98eaf1bb637dc522859310da288c52487c714a6193c3a08a5705a2379c373824d1be227dc3c381511c0d0fc62fa86d109a905460c48a64805b295c0168059860e13fc166841f14ae0e842b98457129e0ef447a80590f461f2c0a883f109390b5e5248ccb08960b5a2ffca4d083e28f2016c3a109fe15cc16684570fa200b22e5c7e5034d165652784351b2a246c47f8e67055639547578d8903ee105c2ca84491bce1a3a2e2ccf709c516de39282490dd1125630a85b502f108ee1698494846735fc5268a4f1b2a10d411d42238f8e19a411180f1046516ae6c481f68adf088c11945698e821f1c14c447b88f606ca20bc797109e1e6219dca43149a010427f84170602109c19d45678042007c00c8a43018628c21bdc37b00950f6e1ed8a3e8a2b233c54342c3860e0b0a287c4ff126e2892122c24511290bf66ca8a4f0cf20bf2161c04109fe0b0c4b344eb8f8e1ad2024c6e5009111fe4bb81a68673362c6cf833888db21e42ff40a58a36147405283310c1d105e5218427008213fc470862100e90fc62e78358878b338c2bb8ce0876b008c010839881db0374076856681fb03dc07e85668707006400d839880db01b410d8a5285fb0ff443c885c85d329240368a5d14a5093e036821b14a5090652b874b0bce171210dca570e9625e209ecd7f023a0fc43cc41378cfe2a1a036c2e9148601b45248137149e28ac4808a530c9e1f1c52a875702161c9407d813c833b37c46fa8a450b260c147038905072d064e0a1878a827b0e8409e8763049904f60d785fb08da225209bca4905d21c5439681b317ca152c29b870718d631fc05589f312c62a2401e872514a613ac6e981371afe2174005855b043e0444177806d149a36246f3810b01f63abc3e3880b07422bac2fa819114aa1d5c09e8e83135a18040b686e705a104f66658a4d086a0e842fa8e1314aa1c1c5f28a430326376c08e8a031b3e115c6ca8519145620cc0618cf717f214e43558a1905ba132409e89f6832737d42c98a55148a37c418284570ae6381c3b489f708fd05b64fb8a38827b1b9c19641378e4a294c27583b114a903ee4ff8275077101b60368a4881431e0c10d406d85d219fc0368a55149e1464050875714861f1c14c819100ba042c39687250d66294c4aa864f0ed60e9c07d8a4f1486108c1d08a550a3210fc061890b0e220b742088369016215cc1e240fb90461b9c54c406d8bf201b452682e90cfe1d5c3e38815137e295439280fb0a361464287851d11c6066c4b7864914a6227c4cb8781049a2a6207dc67f00ba0ba439285f900da293452a8757150e294c3b583a70cbe069c39a86e7153101be5218423020203e40738a53013a0e9c33d865f034d01b6524806d05d201745218a4f0cfe010421887570f8e0a640c88a55023e1464085872d0e4a294c4aa864f074e090c0ce868b104629bc12086e7026e01bc4a381da80db290c218804114aa0ba43ab867f0e2a0644036846714921f1c14c805b049e1faa036ca4905d2295440f85f90e4a064403683a10cfe290c21880410eae01743e38243053205b44b6837f0c920bec09b8a530d9a19ec04e840101be24043b0824d0a2a15bc2b4813d0f8e2bac52a875701f6168c0c981710c1a145c17e416d85d21d5c33f87c7103e17e4392819100da2bac30f8a530c9e1b3453783a710461d5c50f8a1702da2a1a17ec833146904de09b8a4281f7058c32787c70eae2a1c3d882fd1422141a036c3a10cfe290c21880410eae1ae435f8a5301860a641d385b70136016c2e580fb01f20dfc20b87a300de01b40e787e7136d093e036824e8143244452480a112de294c41481a6814329544838a4f14860104174875700ba19fc3e381910532109c345805b14a602845218383018601bc3ea83e101f20b62050c6890bba0ed428c86e70142069c00085ab0fb11a263208688922329343a38a52920f0ed4529889712391a2632787c70e82255444b868890c329340208431059a15ec562896a833b0e840ce43b18742290c21881eb012e24d45218621076111be287846708dd215642a8861136d0ba61748a5492031d0443f48df815627ca44fc3a7113d1cd632682ff0ec20c6a174ca4905d1186e4b685d485d3115c529894f05d225b43ef88b51166069a275c44511bd11be0c784ea8487290c02087c70e82186c23781910532090c39485dc839f017428d8735039d1cc602e81710e62076a44fc89f02ed0e4e498839291f32b9433b48198eae1d2c4a7463185a60682300c3170b6218c21e4c41f079101e62b984ff059a107c40c88f5060201e411e8601007e0d0a0fdc31703f523de6e983fc848b005c00a87a3048920be50187988b7719d42dd433f92622054366406980d20aba016ca4d083e0b3447a8819005a20bc19f476b93fe1daa47ac2cd0ae6) (ReplayFast.packedGroup 6 0x1041b282430136050409f80850cf6142455386dd08aa029205cca4d137e197c0bf82ff0bba10043b086a1010a010c28385a30a361b6c50f8a17025e03cc13986f0809b29243a0872514a6293c40f867f0e4e1b341d381370f6228b40c885690c9e1f1c4a88423018602e40618a490e821c9439381370cfe06442b48a530c9e1f1c527871d12a2086c1d0842300820d94234809b01ea03e4090867b03be0ba41bf853f0cbe078c51d85ad080a0b4c02685fe817329344df865f10420bfc429809d08021d8435080e30086141c2d180f90bea19dc50f8a1702e204bc079827314c623f427a404b8e4a0f4a016c04b005a2954529821b03d614aa016ca531492012c061821b149e0544016874101961f1c4d38147135e06442018a870f621ea43d6829112ba142c23883a1084629542bd8573120a05b43738a1704e6091c170832d06b2122403240a19b120ec46bf405986ba0d54209404b94a6086c0258a2b005a25c44b784711492233c39384250ad206441bf817f0b5a16a4345842314aa046c0ba816b131614ec02c40859492193c3e3874114aa257453a8961021e20cc30a85b502f2001432e811680b316cc381404b949201640258a4c80b30204527880b0e3a31fc21a87411b2a00b44b68eaf12e225bc7098dd30e0e294c74180591afe33dc3eb80b9190e15fc1a282ef0a6e1be45028233119e1f1c4ae8a710e4e177c28a8569032231ac1bf89a70f62057c0a384cf02da27cc50b84e304e6362412381f711de376c3118de7033a061415b405994a617dc10d404b94a6028410d402d94922954529821b005a0e8421181eb03420b14310402d9ba61d04016804b14a6020410d8a7108f62fe43868cf70e6e016429b86f9140a158c1778ccb0d9e2f9463587271b2e384c1d084230e0e3a0c38e8c7f02be27cc27186df010a35fc0c8872501f63abc0768539051a06842bc8097078202b4355848d06c5055e6ed8539140603f431f4085805a294c10d8a2b14e216b42d4804106021c8c27f815703720d0a02cca49009600b40408a5312ba108c3e38085005a21840168a530102086c02583010082108c4df885514ea032c351834f00b1021652687270d9e26fc405855310aa1c944268a750d6a032c3f184ab00860cd202cc4ff066d012e0168a550a321a2c529821b0742108c061843f00ae297c189852703221acc0428a53043629243a080c308460d541a4804b0f8e193c367856700b21c42042c1eb051a068404b80850822130c51f405994aa146422b83590ad6260425c402d94a6086c01685a90b5a1c5402c80d7949a0e842bd84ff11d60f2418387a30f9611d202cca530102086c67b8a4f0e2a31ac3e68a49030214dc37c8a050e6e36547098dd30e0e26fc21a880b071e15fc39281910e4e31fc17780fb02be3abc4f984e305fa0164529821b1492295436783b080b335fc6c481f71bb60a3404b83a108463a0c24581571bce0672016c0590e2a294c52480d7005a0ee445a88b3034d00b6526802d14a9060663581b3042a1f140c040d7949a29544ff802c80b3035c38a8081149e271c4e88a4902a201620b3c03d0561057e2ac80aa82a3059c529405994a6020410d857307422954524815f070200f46e98c6b0f9a06cc29b86f915120bf4005855b043e04441778e131d061a1402c8d7f1b1207dc0a8418193362f920afc3b90e4a1c9c13a40d78e2a293c04089c7139a273c4e88a5304360e8452a83cf007a374c0d98c6b0f9a14dc37c8a8905fa002c2ad821f02220bbc5248a5304360e8452a83cf007a27fc7578a0b149e384c2118a991bce37d42c98181077a0164342898f0196035c0af418194a6020410d8a5514921d5c6e98e831afe36240fb8ddb148a37c4436822b044e20fc70382070efe1f04126864e82cf030c065890114ea1ebc036415f849e29d20a1c18b02d60772096ca4d1afe16aa086c3a1060e23ac546410b899e1a1a050c3a1084e025c1de408194a602042d8821a810318345298a4f1492042c096808112ba19c43e3864f141e1d0452a815f08de29344df880b0446093c361810d014229243e3874114a61bcc0a186dd1321028612e81cb0db202843738a1f142e05c440082e109a2059c13983b3100d04b652b8a1b03ad045e2d1824d02e202a2079ca4902861f244c940818186293c1d0836f021629545298a49149e057c2378a4d137e045c48c80f30101045e52680c3124e219c3a186750bd5042e5248a53021604b43e3811712aa19fc0e48a29049d04b618b8423081e227452e410b949e2924529810b0482042c5298a4f14aa11bc526880b074a19fc06586690cfa093c527895d14921f1c32786c311ba0c7c19084230e820c2c35a8181025a29ac2d180a10c6a1e04370825c874b294c5248a75084a093a120c2410bf219f453a430b949e13e444a410b8846292452980c3082a0e9409d830b149a10c412788e9021609041d089bf093a15c2218ca530436294c5248423018610541d284310616293409d8a55074224644df8081093b1a343488631095d0e964c788db074a296a218ca4f063e0c845248a5514a62574218849d061e2252218c41514a6086c48c808114a9105652a850306422924529831f14aa1d043b58894839b108c1d088db082a032c0e6411794a6086c21187c7062e294c1d088db082a032c367824f0399))))) (q (q (q (ReplayFast.packedGroup 6 0x36c345857302361ddc29140db9d5e35fc5268e131caa293c6ca8435123623fc2c1844f0b361c3c73d8e6d101a21b47058df50f2e07dc2b98d89007a148a02fca4900de1d04529806d084a1c9c0168a550c9e1f1c37389c9049a14ec4fb87870292062406d85190d1616b45698a5508ae0a5c211811b03e605d431a808b0982017c09981790976000c17082510e4a092418840db9492294c32786e700da19c452787dd0fea069a037ca5514921d04529806d00de21fc0638a9914aa294c524864f0f8e1d043b1824c80df01bc51540c78ce211fc2ea406f94aa294c03680db01662934527880b14a6257452a8a490c9e1f1c3a0806d0dce272412689f7118a29b404d87850f0e0b8432e851b139e273442c8189097202c426480c700dd036e54c8a490ce21c9c42d40c7949a293c405895d1492193c0e581d30d8502e63a080c710fe18843e582910f5a2382059ca710bb502c63e3866907e10296186824481431c7463f406d80da17dc526406d80da00b438a83a114aa115c03c8d7f03e6046c63587cd0e0e33dc6e98e5514a629243a087c7084a060429b86f9140a064438e8c7f02be27cc2718d890f2202c45fc80a10a5607f40a440a1949210945f2864f14aa046c22b86011d061a2c14b8cf70742108c51585ad01423abc50d854f0a7a26040a4870302ea04cc31a40a18f9a1cdc29b86f9140a1e3c1778ccb1492295428c82ab0e0e108c70980a51102365c29c8059014102c628c868b00ae03ca052c7cd0a6e1be4502891b0e6e1e3c1778ccb1492399c21589f309c621746c48a591102367c0ab40a18d56022619e818880db01b43678a48810302443a883d70f3d01b65f2854b00da33dc2d88e83005a29547338a4f086a36546e98a5314921d0438a895d0e4e11ec29b87370df215fc50282ef01421c9438e8089010209d43fa888c811331ac5f2870718fe237c04440a19ba6293c21a8d9517ca152c0368cf714921d0438a847b0e6e15fc17785370df228146358a530c9e25743e385b11d06295401681f30e0e399c4058423018628ec0c8871d18fe02ac4f98089143626040ee851b0137133c0b640898556374c7098e551d5e171417e80a1060a2962036c4ef1492295422b8819149e202c2b983a114a61da4036895d0f8e27dc32989ad099e0ada036ce8317ca152c005871518d6085429b855b005a295422b857314a60e843b4881903e61c1c52784351016365437c87250e3a1c9c63f80ab13e60b5c10f857f00da09d43e3895d0c9e26042838787031201bc04087f5093d0206529864f0f8e1c9c3928275119e09da036ca550ae60e847098a990702059c0368d7f0b2901be5298a4f12ba29243e3865313ee108c061891902121c44001816d039e0972036c4570ae60e8427f82cd00da250423284a905722a2a036c573059a0ca44e2810c809b08241a2404b938624ca016c02d14921092016c42314a607b4526802d0ce2012c40981a68097294c10d806f149207b4526802d0e821f1c338872706fe064c569804d0e8e193c03689bf00961a2c52a81a70b6e00043f881eb0c4227040ba82d50bc2022402180e70cb2236433084a680df29243e381ed149a294c016874700da012c10d824f03990136529821b00de2b4c025806d005a07b452687ed137e24cc49388150e860132037c04b00da2954529821b00de030c025843f005a07b4526806d08e6294c02b8a490fda26fc52a8519112e20a43b682e10e4a1c9c06d406f887e1a2c21481eb04a501b6040802d14a6292430d8eaf17ca152c005844b199615743a081ed149a26fc6bf8a5500961464224870704363a0c09d8ac903221c54392871d0e4e31ac63f81b3049202ac29b89f30df20b5c2b0878f0ce21d1c3e388bb11e60dfc06d8e131b2e1fc40c982e11236133467b84e31b1215b46cf806f008619640368057068e2fe46d58539140604f44d885891bba37dc53e406f884629540f585f30dc901b6359836903060e32026c0c30669012e0168a53149e111433881a6805b00b452486ce805b29241f087c7005a013433f8a530c9e20140c885690096255452a85190846086c359806d14aa146434583a10846030c21f8567121628fc24382dd08221b2405980b109720f0c0b58a3280db0724537806d080a0fdc20488690929012e025896f00de1d240d3406f9492012c4b8896f08e200b433f8a55009a14642118a53043615a40c8809b149a029428c871d0cfe06443e38a530c9e20142b4868b04360e840618567121628fc39381a700de05fc4ec81750dca0af2052ca7500da1024042404b805a013452980a50e92012c43040a5805a013421180a51492020438a867f14a629d42b4819110aa01b419889bf080a29e2052c02d01021c7433f8a5312aa01342118a55149202e42b48a4d137e012c42a867b013a0292079c6b301d902e62b38723017103b62b384230bae092c0a1863502e902e628c830106f60f6a052c64f0f8e19fc0e480c301c5026e529809b0812054204dc0410cfe1d04393856906fe026c17f404d94921b3c0168a490cfe06442b48a530c9e1f1c3a08a4f103e25442118a55043604dc3938a2d0f621c94366804d039229bc02e82e902c6101420487590172108c0168a53149229540268a6f010219fc2b48191149e25440e482e9081216d410d85a900ba1d0409b8715103e) (q (ReplayFast.packedGroup 6 0x158c48d82ef14a6379c3278245062a1c541c383cd18d60ff42c182150d4e32fc10c8cd5120636246cf8a031bb637c4114805b0346091c72c407f94921f1c52b83a10236025433485870a3203ec2d485ad00fe1d5c4f387770b86064402a887d050a0a0c2d181e90e4103ee52b83a10236025422b85870a3218e443d822701f6151c02a818d0eae279c2c889c903d2076a03fca570b5a16a41d0815b012a115c2c38497072201fc1e08419049f0c5427d8a72848f384c420424594ae0e8443d80fb0eae0932121ca431496090c3348a490eaa1f1c192887d050a12c4529424394aa074452587270e4a294c52487c70eaa0d642c3864f143609d44c0850702da070c4d9424186ea08c2119ca4b0cd20c942e8819110561b2a111ca4b0cd213fc3ab85a1150e064401c81b683e3168401c84ff0cd21684111818d036d068e5258669126220544aa8921115622bc0d3416f8cd21c9c0d382a1034505766bf8a4d1b2e293c65b85af1bfa37fc41d83d1122607c42df816f02b903f65fc8d97149e230407e4227851e13f421088fa84471d5c5438a4884432934409825e81a3365c3b7870b01a1085e01f88b0842713fc0ad81910b9d073665b853503990836102817481a703140a040799cce332c1558a571caa374c03c81f305de35fc0f88d8910ba11840a181b3089e376c04280d310da15040b786a6840f0174434411d81a6280c08e820705b504766bf8d891b3e04720c0c41f03010826169809d11a60efa0f7c43f08ee0bc208ec11d140621c411240fd996e2f8c52189b103de03f40c285991429081e0c280fd07a907be65b89b1076a0e0c1cc87bb00ce07ba0f6cbe3106e290a0efc58707fd075e47f856d06fa1de20e9c2b312c9074652581cf8e3a291a0e6c6670419068e314862e814b295c05283e4833f057c03a41939b2a293c23681ee81bb03dc06e8a4914a6286c13a86470d622c44149418b930a1fe20c1c2ab14a906061d1831c82df0f14269414d99963354524890307d620e209bc54b075102260448a548217293c4ae810a81af19e406b412988b6146430186e5110504861708a531436183a084c13d040104060fa862a81ff255446a40f59d060fba03ac13300e903b63b488228137399c2cf8a550266026c10940e790ee114a05cc7970172105a06bc8ff0ada02e621a885081370aac0c54091908201d610088850315017e6e98841148237f46ff883b0b4a0f4442386a880b739540a640478f921862016c02d00be294c3a38a4d084e255433f889714921d0438a87c70c9e0644168829909fe0104161897301720cec3ea861100ea293c090840507f61e8c00282c914aa01742fa805b008e221c32e82550635021672a8a551cce0aac0c1408189fe096a036c713030101a628c86b2805b017c5298a550cfe00b422b8a57115a022a016c05f0e2a01b4529802d115a108c3a58a550a3219fc524808b14361f1c32780850742260432d84a105c2064c35d402d9492294c327806d00be255433f87c70c56064438a8569005a295452b81f30a3205bc07a86b30846046c34583a10e0a03b4048806880db294c02f867f00da22b4040808b8e96292450d87c70c9e1e8444485070eca1c9c2e940818e2a0204524808580be19fc2b48191120902061d0802d0ae601b43a5805f14a622b45278a551492286c3e3864f0a0e02043c38189136501b603686e3149101b652a806d00be294c042809101ea079c07f81010322077a042c06d010a017c33f890b0ad22922042ca5300be108c524867f14de15a430a406d80be294c52a808b01222954527808b010a145c28d871514ae0a5c06b8a4f00be207c2118a5312aa19fc52a8a490e821f1c3278569028e026c03686e7142e0d641968a2d121204dc525409192aa19fc204881901f6292437387c70c8204244fb8a97025101a6048806901cd021602f842314ae19fc5298191149215a4042408b94ae030c52a8a4f005a15cc045851b00be207c21181f314a6255433f87110a1e06140c48a4d099e1c9439386870d9a0e9c32288530f3624bc0d38a490fea1d043e38147048e141c4398a17145a085a045c42314aa00b4061808b039a007c53b408b84e22a7c0cf81a30682101c1ac808b13961f2a0e6c9b300461c7451f416d88e2115c3d0414d829a1c4c1f7811702da08020e5c707151d072608b82008367050c6f8844f029206ca0dcca2705fe209a026c707009906ce2cd886d13ad067633a81d0832702441eb82ae83171e2408b418382a2275a0c0c20107de045a0b6c2a90b3e05441558e6482d73654527857f10f21e3a0a5c14b02f5059e3fa871682c7381c110415f85da16720abc2ed1cdd0546406859c829b203473741499bee38320a1cdf50b1d002e005855c8283002c2ad413f9d5a0fe209ecead07e504ce75783f8825f3abc2a441179d5e0fca087c09d03f10436335833e801b003439441098e4e292a07dca9914ad03e63a2876a81eb1c7452540f38796292a06dc1fd0299031e38e8a4a816713dc276406f842a14ca036c5670b6a0bea02fca5300be292452b8a1b0e96193c3e3850714ae1d2c3b3876308be165c543405f94aa294c036867100be069c00081eb0c41017e02f802d14aa115c529806d0892399c15580b31bce29240378a710b623a0c0638cf70fae1d0423d85370df2281439b8d7f0f1e) (ReplayFast.packedGroup 6 0x152c06982a3018a2884502878f107236243c8856d082e02dc2d88e831bce399c08e40b79bce050a059ca4d016e293c524805514aa0ac44b68a4b0166202c4e389cf0e4a185c52183a10af2040c52941158f8e19a452886d312c1040e3938755149a06644b689bf0f7e294413a8673034e27c4418864d0cca0bdc1398a6303f2040c4a58693041224340c340b78166292c52a82b100aa25b41d08a49149a26fc52180c7148e07ac05b880b138e2154392872710be213426b82d30fc61cac33981a709d605fc372843f081624a421e40b794a6290c02a8a4b14aa0ac405980c7148e02dc38a866d17c62fe40de8c7f1d06379c6bf8be30a9632dc06980c5039628842b08cbf0e0e07b40e6878f1b2e246c6c4856d14921d5402a84a51ba621740a18a4d14860c9c709871518d6332c67b8e67023902de15880c7148e07ac52688e3074215e43928a530e4e2934243847704ce0e4c02b8a4905621d544b689bf1436294413a89f1016e1b940bf808d076e069c11882650fc6140418d81150fe2059a05bca4914362934243847704ce0e4c02b843f0eaa06644df86690816232c135883112420b844a985f10fb6239426b84510c9a043c3f485e50636059c11840b39496290c5268a550166073c0f582b114a6015452787bf016e17240bf88e4816f292c52a8503039d02ce2338a53074215942c6859101660ac42bc850d062e031c52381eb031e06c405b85bb131e052c534816e816f291c18b843f026a121c17184b50a8602dc0b041b1948e063c33486e714921d543f7832713921f1c4fb80ef0ba2052c0a681e504fa1cc411b82310246055404a8440832b1c9c3664181808a111a08eca430cda2fe46cb8d7f17c6047407e8ddb0b4e16940a48625148205741158194823b35fc6c48d9f149a32dc5f1811d148505be14e82ac82cf15dc37e416182c2291a0a6c14d148d0586289805706e60a9431b40cd819a0eda0a6c1e7009e076a0a5c31704b20d440fd406f98d601bc65b814d037903ee07d8a5282530e7c2c284ff00fe04a41e487cb0a4904a627f807f059a1d32085c669150d021652582b3010a069a078c1ed1011015652a805503bd03761c188a707150216529895d1166059a03fc2cd030101e63af88b50909015602a81d11486295406e8a4b00f2294c526893d1016056c3348a490f8e295c22b895d0fca011c03f875701e62a1c3028191034e1edc3f088990fea0f8c27882f880f301e4529407f94921f9452b85750a461b9c19787f5034d01e66f38a4303a201545268d7f14aa03745258dd3196e2f8c2a580c501a6295c1d08cf705461c546358215144228143c782ef010a3a0c65f87270e0e115c1558e550e3a31fc05588391b1221747338725033a384c0d98ddb03ee01fc03c4085810a295a06eca53149629243e387550c9e290c02a80b10d5e257439387251492286c13a80dd029503be2588a48805700ac309408585ca16c4304850280c319a403040818da21b12030c7c701e1016e4fb810a80ab07445218a4f14aa021402d8a570aea115c5258a4902b60e7c24c84c5098e01542d682230e2a084c040839100c220ac144866306ee106c21c405594ae15d422b815b093207ac2c284ff149e07c443d8161075a094c25487cb00aa00341f6812880b7294c52181d114aa021402d80ef02de2922094ca4f060214641b3812900aa18b4249416f9496286c3aa872703a503be27f815b08ae0db4524857509fe056c11182328143006400d89bc810b294c52581d102de295c3838d7f149a016c5278be308921d1c3008e1319963a0c38a8c6b01de0e0c6cb8cf70a9632dc06282151442281448d80d30546158c47f8cbf19aa292c72a8de70b06113c042886d0d4e1e5c0688461014202aa077ca431496293c02d8a4d036210fc0e88a5514921f94077817d06320634473805105c2011439281a7049208844d086e881df074452a816f14ae06c40f582530322292c5278a5708ae07ac2ba851900ae10fc243877702ea027c077871d0d6506c6521805b149a05bc52b81d1149e292c3008d971afe33dc5f1854b196e031438a8c6b042a2884502891b01a60a8c2b18ccb197e335474187471c261124336870717f2247c0d8883901a236240eb84171caa1624227808510da379c35340ef86b203bc0bc416f94a6074452a8a4f0a3205bc02781e71492292c06387550f8e286c32781911302076a0b7c05b1486074452a8a4f149a1464524889b149619a40ad87e50eaa1f1c0b68a1b0ba2193c393816f038e1ba42c381d313020b843ec84b90a8a20b2077c4110935016e52a81df149e076452b81d103d218047418a5500b60e0c6cb8be30a9632dc0698d7f19ee0a8c2bf8de714a6293452181f31c2631ac52580ef00321c7452b83a119ee152c65b80c5042a28845028cbf08ae31fc055883900f107ce525881512aa033c45588af034d07a638a8a4a83b3074402d8a5514961c8c5278519009e006400e85d703b207d45248755018e076c0b8820314a5076606381d880b729540ef805a8347293c4a6817881f722b450d84a080b7295452781d11486292c121805b00fe294a02dcbe30a9632dc0698d7f1486074452a8a4d1496090c67b82a314ae115c2c38dd31b2e39540628359058e1f4c4dd81f309f63a0c2cc81650312070c13c88a71492332c3e38995140a))) (q (ReplayFast.packedGroup 6 0x3a0c0308dd30892016c6f38df080eb1f9439280dc80db217405b8ddb00f501866bf8a4717c6152c63f81cb196e03145108a891b2e246c6658cbf19aa33dc078876f1b12034420b8a49021a292c38a8c6b0e0e293c06982a30f1e075c05b8e131d06379c08e405f808e03540fe81ff0092293c3728a4700be121c0f7405f9496011c0248a4f148619a46bf8a4717c6152c63f81cb196e03145108a891b2e246c0868e8301a633dc151878f199632fc66a8a491c261d5c54380f10f6a1dbc0688c6b1b12075c20b8707016e03f46ee814910da08ac02f8047149201240868e8318fe291c6658cf71c2601543ab8a1b13be374c04f405f8136374c2248e6700b6379c6f84049949a015408689bf1d062f8c2a58cb701a635fc67b82a3148e31fc0e5804701aa03145108a890f1e332c5248ab31c26292c3ab8a431016399c03083a101e61c54635803d0e0e02ac6c484610f2215b402483a1149a202c4df81ff03fa1b9403681030eee1f2c3ba8051086601140c54049825a02e405b80491ba6376c0a4886d0456041c2248de71be2016c6fe8dff1076244c48783d10ee60b9c2cd805f00e9041e02d85a70d5215041e2873d0bb202c447c41038a32293439582df05a6041a04dc149016e21b41158e670122221404d40f3949a202c4b680090e4a187c08140618cd229344df8a4900c21f1c327895d01e62a1c50f8a1712c21edc34b829f05ed043652a8a47008e03540fe81ff0b622242030ca4d101626fc52480610f8e193c4ae8a8713ee0a7c38d40d594ae292402a8a4b14b622cc2f381a680f3295c06a8484808f290c0238a4b021a294c5248a570246295c50d80790f56069a091c7b912ee0c3c0d3410d80aa292c52480470e4a1c9c41a8a52800b1f1c334800506d6048c3ad8206820f0f6426b40dd916e293206acb21090103361da80dc81672924459882504e90256529866f061e292203dc6a71be221b4115805a808f011c52484251485016e42088850b3e04cc100811707de060c73d4049888a1f940d3404794a629340248a4f086a36545f1854b196e034c6bf80b319ee0a8c2bf80c51496073c02a85b10e3a31fc0e58a21140a246c47f8cbf1cce2954383880b1d062b4c2bc8a4300f6293c4ae8a4d14961c9c334880b137e11c44b6896f12e20dfc291864b0dce29244fd87150f8e02c441e80470a0e1bac27480f3134e07843db805b0e0205cc095879305ea135c0cb873b12fa1bc203dc715138e185c3928c6b015620e46c4812d082e29345258a4f0e4e043470989cf137e202c28e866919ee15e45248ccb0f8e193c0818095019a293c058864f016e25742bc8dd31bb60524436822b01aa1f1c3918669149a293c40589bf196e379c6f881070f8e01ec3a981dd049a18140f3828b127d041e0d387e309ae21bc42588110c0e017c1bc819e81ab115c13140cd852a1b1c42584d70fc61fa441e861d02ae2a1a04ac7e508d5012602a804914aa15e4238896d0a46292432780b314961f1c521896f12e219cc38a8c6b0b1a1b9c2d68ad3149a26fc391871d0e4e26bc4d381a7148e20f4086814702fe01ec0f58519150e27dc28386050dca1edc04a895d02e618ac26b81db05a61fa4534872b0eea187204ace13148e02cc2d68ad3012a052a024c04914a902462d38a1c809302445238a490166292c02487551486293402a85b10122332c56985790f8e03bc39280cd10161f0c30b89cf020503360598a4b14861d543e381910c9e286c4c0871518d629341938e130cd2174402a84a51ba61c1c63f85b11d0633dc2d68ad3012a027e5f1854b196e034c6bf82a3018a072c5108a050f1e0bbc65f80ab1072217405b8e671bce047204ac51903d6015c0ee848705b2041c06686e502ea1dd40288a69034a08d2048c71d149501b652689bf1016271c39280d5109a1c8c0ce84d705a61f8c39581a702fe1b940ba877500a210cc0c0404994961c7452480b314961f1c52186690b62293402a89bf012a26dc393804910aa213430b89cf09aa135c36a87e30fd220f41b5815709d101260598a43149a292c02a89bf0b6202543938725021a384c3918be30a9632dc0698d7f19ee0a8c0628a490e2a31ac10a8a21140a1e3c65f870718fe02ac41c8d890f2215b4665846119aa07ac7418ad301a2105c05b80491ba61fb422487e50492135c73386e905c2027c07e8ddd029221b411581830b36379c0998df1012101265f1854b196e034c6bf80b319ee0a8c0628a4314961c546358215144228143c78cbf0e0e31fc05588391b121e442b68ccb19aa11840688417016e19b428c81eb0b623a0c6ed806d00ae121c034814910da08ac0c18de71be201241cb884102be04cc100811707de39ec733888482af27dc50b82ea813f146402b88cb00d206ac372809f0719012623b83dd0092041c06641498a5e0522036cccb196e2f8c10a8cbf19aa35fc055846101a2376c2a580d3054603145108a050f1e20e46c487910ada105c05b8a4917f203f42d3814910da08ac0c18de70b4a29040ae815f1cb604cc0ab806c812b290c5248a4b0cd21c5463587c70a3207ac526813b102a202c40988171c2620f40d387230c0a05fc0a5843f00ae121c23b806910d201240bc809509b9052e6658cb717c6085465f8cd51afe02cc67b870718fe02ac23080d11486292452587e51ba6) (q (ReplayFast.packedGroup 6 0x14dc02f8425196e2884502839d149619a40228c6b043a01bc088803f1ba6379c01880b906fa034405283fd011a291c3838a5503d631fc2d685a90742107c529864f0af201543e38e6712ba02044b0862b0dae1c8c02d804f00921c8c01884090019012670980690d4e21b411580d5108237c44f58007199500166cb800513da27ac0a48df100e616940248cca80e7189411580d51482058c70983f701fe028415d406990760aec11e8216809f33844f48375042d00fe01f871d149500fe01880b906fa294c2248de719ee2f8c2a58a4300ca19b45fc804d0a6e017c2128cb7144228141ce8a4b008a31ac10e806f022201540348d970cf2022c0698e130b5a16a47338a4718fe034438389ed105e1a9c436822b01aa21046f8807f000a0124665400594aa1464018830100ca290c67083c50b321e9c1ba8005137a05e42eb875b009e00fc36b807281a3291c63f80d081af1c7452540d5910a167c04f8201022e060c05540d394961f9439286ac816f1a9c04f886d016e0802068c70705b502c64a28151016202ac0e440699496111403440b9949e019452180b904c2294a05cca470062295405c846f00bd02e65278a4300ca00bc1308a52816f25140558116800f0d2c1128d8b000d02c673d812e815739ec07a40a59b161e4204fce830265026e741813e812b23fc0a140918b02050a046c2ef0285022e47f858280ff280c6ee407586e2290a02ec58b131a08ea024c5510325011e0458a56808b1c54525403384de00c2017ca430dc600bc5278a531496290c02a8065001319a453a85f900121f1c3aa864f12ba25b41928725056a0454317835f0c3d00be52186e300ca00bc67b8048805f01940228be30a962fe4521866d009a14dc63f85310736258c0198a89005d00ce0198a5300aa32dc7098be30a9601945fc8a430cda013429b8c7f0a620e6c4b18a471d06365452780310156292c67b8c6b01622814383867905b60ce405c80b7008e374c2228074808f290c0328a470e0e31ac63f866d17f2399c0188be31bb60524436822b008e02441098ccb13d2064a022cbe30a962fe4521866d009a14dc63f85310736258c5238141008a017203aca4b00d31f9403a405d843e05aa022c707039900ce527881f00ca2564521866b00be295452583a10f8e15e4022806514861b8c5278031149619ac523803300be15e420f8a5503d601541d08a5314ea01742048723001901161c087570216294c327829f00890036006809a8067292c01988a51142069a032ca4900be0e840638a4714aa019402f803103d6047c03488f080cb01fc0188a5503be01945258a53143625b43ef88b51166069a03fc06500fe294c018805f00d2293c52a805503a2292c1f2813b083e01b40f5808d02fe081416985c111c901fe03f806514a6295407c81df006101fe032805512da0744527881f00be29540188a43149619d425687551062294c456807f0012254423789210c3e249203fc9f1142627ba034c51f148e017c521806514a6292403f8069012a00c42a68a4b0b5a1c54094409580fe290c0328a531492292c04a8a1b12da1f7c45981a680ff017c521806514920154525803114a601b43aa841f0a9a14b403f8001027202743928727034e19cc13a81c480ff074402f806514920154525803114aa07ac529806d131201fc0ba406580ca00c40ef8a54811b1e8c1f2406580be0e8452a803100ca017c2bc838113ce291c0468a43149629540188065014a294c31d805f0af20e0452489e7148e07f420f898901350236527811f13121dda032c06514862924371407b8e4e22e2032c0650e3a292a032ca55148e017c0f58579006216a42d68989011a295402f80ab08ae291c02f8a550062262420f83a103d6294c2bc807b013e07fc3bb87a30582234409c80650bae082c1078723037d027e5238a550062017c529807b074207ac2bc82630e4601fc04f408d949e121c28c8057087e0c043bb81750612023412040ab8e2a292a04fca471312107c3d18175058217bc4688065096612d4401409b8e4e1c940188a430cea026c1bf81770a7e0004169820c813705fc32688af0ea605d4087813880f729245258055148611143f281a680eb069c525406d850e25b44fe87fa80d3292c3f2872710b5018612486731191017e02f80551496294c52b896d1492179c3d581a680bf295401881df1496086c5294049996e291c5f1854b18fe072c65f81ed0091016e52385190d6604041ef404d809a04da028c49102f100be5278d9501ad00ae017802a806300c45218a490dc5011e442859f008e0142018c03114a5014609983ef0391012638386c0808f060c73d40318062292c5268815148619d449880458e4a0652018c9e714aa35fc5238be30a9631fc0e5804701aa32dc0628a21151201246cb891b149e14640fe81ff0dca043474180d319ee0a8c3c78ccb197e33545248e131496015452183a100be153c2d685a900b6232c243843f00ae0b746f3877708ee1dd41358433070a240c0eb871518d61c1c3e580ab08c201a4018805101a20e5c02280751ba6399c036405b9cce35fc5238be30a9631fc0e5804701aa32dc0628a21151201246cb891b199632fc66a8cf701e21dbc6c480d1082e292402f810d14961c54635870701fa37740a48a4f01a60a8c3c781d7016e384c436822b0a9e) (ReplayFast.packedGroup 6 0x115c52580050e3a291c01685750006155c38c8096800702fc52680031016292c38e8a47000a15d452a801109921bec524851d0eaa01a401480a7014600943fb4029949201a452584b902e2294c54040258172126a008c0bf149a292c001871d148e00b42ba880b0e2a001402a8a490eaa01a41468a55014a292c38e8a47005a1c540ad857514921d540348005051a29542658029011e20ac11685570a8a01ac00880b90f3d0046008851b14aa131c26580bf149a01bc52580030e3a291c016880b0e2a056c2ba8a4903d6001414687250e4e1c8c4ce89050e0a023c4158a07045a155c4ad807d0f3e0a1c012847d00b629240348a4b0002069c042809902e2294c3268504810b01bc002842909be0b54090405b81a6188401a80d701090096016815b0aea015414b8a5503d6292c0da80250376010c01a84290cb2034c16a843b1096016a052c6fb0e4e1c9428e8723120a029405f8a4d1496000c38e8a471016295401685750df614740ad8a4900d20014146808f105608b42ab8545050a01ac19684bd0f3e0b840b882870dd214143268a52814b05e42eb818907be184c14081f5006a033a014c005051a1c8c382401194aa132c05f8a4d14960044001871d148e00b438a815b0aea0014524875500d20a343138723007606d43828035011e034c116800112b6069c529864d13e9000e52a80d1000a01545258a490eaa293c06a800300521c745254029948e1a2c0f5851901a61b9412982df00ca294c01486af0149035652580d50e3a291a06bc5e90e9d035622b80d1000a0154527868b03d6146406982530dca0b7c15f8a4b14921f1c068815b000a15d41468755011205e44158545096e1cbc52940d1949600b438e8a46817f001452580bf0e2a176a05fc9e7148d02c66f3844913c101be52580b11492001414680ad03fa155c06880970aea108c06a809b0eee02fc037824b006a03aa058c0b1000a18f206ac00511da0b140d0403b807606d2069c05503d605d2068ca4b01a2293400280d30e2a176a069c71d148d03463a38a52819f144428381710c92053c35b40118022295400285b1016d02e64fe896d0ef902b6524875500d2294c45680ac8137026c1e040b7805a120c02a88908023004452540ad94a619fc05640118e3a291a007c00f00220c840d640b1809a0012057c12705f502b652489f7071101462ba8769149101064358a56805f292c0178063148d00e61f38458805f294c002802d051a063c0178a570082056c279857508ba18040e080ad149e254402880af04a6036c01c40af805e295c22e802d000a01542d885e311222952028ca49000a0c8439f83e90bd9010602088ab115e069a020c02f14ae16c45248005051a19fc52a81eb08ce11bc2518a4d137e010439f8253035e1b9c0618a4d12aa1f1c32780cf0cb6248417085bd0b8e04d404b857901c62114195404194ae29244aa87c70c9e0ac41d085790eae03b2017ca490eaa1f1c077802f115a0014016828d02b613cc16785871126010452e80970b62180437a822d0946293c2ab895b0ffa0c0a020c02d051a13cc0ad8893059e19fc056895b066608b40478a0d12fd00be524875500d2010432089550f8e00ba020ca4d000a109c020828d0186046453d828d031e293402881550fd50146526842d00a102b6279815b015e1bb2054c6810d060dfc5298725077501d626b8074814b0b54529864f04a22192050c44d045a162c3ab84808123024452b409b815a068203ac075095502460348a48811b22b452b402f9492294c456864f005d00c62ba8463006208ba040c93d086d01fe52b8069103501b6525806d11ae291a039c9c9097501be036871d148d00b6016800480db001414685870eaa1f1c002802d012e0564116828101de294a034ca1b14a500960028a55036a056c01286030dfd00760108023003a161c4d94065858a0302005c00b0282112c65b80c480c71c74525405f8186108c072405b800213aa02ac5750885013e3918905148d00b60168a4a809b292c016871d148d00be358829a804f20bc0138009005d0126354807e808b0c8c270403f917e199c3b7403981b205e2004c6a702921124004402f889e21b4017400d905e0254006844f1ba6166c22480b6806311e42478210805f25140a8809b01560422002c0051491003641789eb004e052400640099ba627aa002c031000a017c52a846f018e291a002c03900be0e84002806514aa00c45218a4b0dc600bc06387c70cd21d5438a810b00aa0c0452387270e4a0a442bc85190322294c3278a1b001209d44c0814d007e15540318987034608f4352835b069a18aa01fca551436193c4c08519074200fc2bc853d0a9e02a403189d4807f00fc42b8956807f193c4aa88228073290c3718055000a292c0368a52805f031c01740279bce0242002c0651486292c33480b914aa017c0028031023e294c01f82b10eae2a1c44a830103aa009c01c84ff036d00fe5258a6f149619a415888950eae05f4543869b0d2a1c940dc86cc800b00142d8805e801b113c43680b0800b035c01f8dd300be16b42d4803101720c046f38a5319ee2f8c2a58a4300ca19b45fc804d0a6e109465b8a21140a0e745258669008a31ac10e806f02221f1c1be8e6714aa291c63f80d10e0e02941fe808d000a33dc5f1854b148601943368bf9009a)))) (q (q (ReplayFast.packedGroup 6 0xa340ad85b90b4605c4116806b04f6193c2838a55004e17a400c80210afa015422b84d9003a000c4058817149e257c244872b0c4205d401a80a10e4a0182001c01d0fda26fc3ab8073000a0a34023801d0fda26fc52a84570f8e001454880cb007201442d683f5141a00c40278849148e037c00186550086293c53080e70955011e023809d0066109c1b0405f8e3a291c38a8006809f00743f281a6808300144248a4c80771a74029402b94a6379c0154029851a056c11c401f803e00142ba84570052293c0018a4b0e3a291a018c71d149500a600e8029149a007c525871d148e001c3f68a530152219a014c0051092292a00fc715149500360038a468007292c003802d00aa14640f5828d00061a2c3728ad3013e0b7c39982bf091a122401d802d02b61ffc044853b1349000e016800700aa07ac146868b0dca027c12982df0e66000c244800c800700140018030801b1d5c529851900d1001e0148a4908ae15d400e80050bb6293452980070082003402f818502ca132c44781c305a6013c52785190d16007c04f405f803a00b40148a53149600340028575000e0154146805f14921f9400081a680bf1f2c48289ba809f293449e880b0f3a051415380f70c66191c34c855e801b00a422b8575000e292c0068005051a056c00887b2801b0014016802908ae15d444785fb0045001e01483a1005a0014146815b005215d4047822d003200844ad882b0eae294c5248a4b00c6379c002802d0bb635fc014815b051a15d4415803d19ee332c65b8c6b0f9a03143d38995140a1dec047822d04f60064010895b0eae15f42f4806714a6399c5248073016e07ac22b801d14960aac72a8707013216b4066804f196e1f34062814105462654502878f018610243108bf91c261c7439287270002193c63f806117ca001c006404f80be10740758035013e000402787c680c71f1c327802680bf16b4039824e809f29242d181710caa0c5420e85cb01c900a65258005051a004400e8a4b000a02fc0168097051a292406a815b0b0e0e540148a4901aa0e54042802d051a025c1168285009d00a60428471045a00a4140804f809e069a02bc0810e85011e04087bc8083001419886fb00760d6201bc2ab00c5002641780088057022c04a844911ed008e34e80550d79007e52a82df097100765248a4b004600742b983a1000a00b402a863d012e0a3400f815b00ca1f2c3ab879f045a1ddc03580350bf6175c04e82f30c25008e38e8a46803b2924525871d0046021406a801d000a03041658a4b017e161c0ad828d012e291c016822d0022069c4ad804e8047292c03f87270f8e02cc529401d803a00142fe80230dde292a011c63d0eae024403c401d949617f400280bf14a629541d18097051a056c2c380230c0600745248093014e1f1c02380cf002214a2011c5fd000a294c14680970846008c01a80eb0056235c523826d006d00ae5258005051a056c2c3802b0bd200b438e8a4680571c8c2c3815b000a0a345258a5514f600ac3d9816d149100de0c68a7e804700e4524401f812e15e41d084230135006e52480d504d2006c0378481118e034200dc0230e2a292400d8a4f00da00142118a550a320a3404b858714a602b421f8057006e017c00f80ae806f293c12580371411008e38e8a468037006c529401f949a02d42ed871e8037023400d8a5b1491006e40f801b14aa00144a8808d124216f40ef8a4d1262008c0ef8a4d012e056c146802d149205b400f80c30081008e38e8a46803f161c38480e50bd200a200dca55103e00141468951011a24842de801b003e008c0ac871d0e2a21245238a4d03121c8c498804100ee09fc03880bb018613f428b80970ee1011602283c08027004c1d085790b6207f405240b7800a16c405b40ab8e3a291a013c6e70a0d003601380030019004638a80108143035c521409f805a034a02fc05f148502760858a4a80db01b452b40098012294a049c0d5103501ce14b80048017002c524406980e612fa01cc0690756292c1348039000901a60348005149609a401c4069800a188452a81eb0f2a291a031c94500bb166c04f80ab00ba080201cca4b0f8e035406580690eba018c54384811036182c523829102d202140d3802d0c92054c087869f02b6028421786eb0a0e07843c680390e0101a61d785fc809b0134002405d827a000c08b404194ae1c8c016828d00061c543938a4900d2206c3aa87c7090201042388597134229542c5804f0352054c324815b016a241404981250262027417d835904ae028402e84ab02260a2a056c0ad14ad03560348a56813f000c04f40b38166295a068c0fb14ad033e0778a56817f207452b40b980060e02058c0030c7102be1938a56814f165c52b40a580060d4a051c003047d026600181ae810b25dc52b40839166295a03ec8b514ad01be4518a5680b702c452940298b0e1eca012ca490c8602bc28340038aea00940108019000625dc4ee89e314960014014828d02b6023c116895b034e013e52487c70c92141a014ca4b005a1c74523402594960094016871d148d00965258715004a07fc2a2800312da11c4525800500b60a3452a8a4b0052013c008835880b71c74523404f865a126c04180a30f961c12014c28d14aa132c44781e3065a020c06987cb0ded0096002863c80231c74027400394aa) (q (ReplayFast.packedGroup 4 0x5c0298d95123600941468a4d101610d473380971c26000c00e83a1084600f429d870b081a0024043886d045600844df87ed00e6266427d87cf00ae03aa016ccf7002635fc0128c6b0f9a332c00582a3000a030c5fc81050a6e22a4502878f0196292452684351cce2954525800f0036384c001801d14a6379c4ae850b0ca227a45238c7f005a07ac383842b196e136c3108461007e15043bd888b00560024436822b00ba221402d811b0091009638a8a4a803f295400f8a4b004a1c545254025800e02aa008c28d0021007e525801d149200140648423006a0cd403d8a52802700144248a4a801f00bc2d883a1000a108c0078013131e0c7c22e80b080270e842d88005001e108c5258579012e004c05186e714aa02e45248a530eae07fc3e3895d0c9e27dc5498a6b0196142c012817b14da1fcc022401b8036295438e8a470e2a001a00dc01b003e295200dc01d00361e944bd4027803a1fb44df8005010203a43a1809d01d6109c01940219caa00da001c003003a294c431871d14aa291c01085cd0e2a001a010c2691491000e026800280331c7452340038aea294c524804114aa017c3e38005011e1c643ab828d02b616e42d181710c9e29540138457003a26fc3f68003102622644b78501136e146c3ec40038f8e001404787190eae) (ReplayFast.packedGroup 3 0x36542bf804d196e03145248005012e003c5258003003e005c4df8423005a0a34405801d0fda01d443a89e9132a281448d802b1bce15e41d0863d0046056c03989990eae1ddc00483c7045a13ec0138099017a16b43e7401981c2010c00c8a5312ba193c526880b003a26fc2908659117a230c46684e502a6210c36e89c68033001c00c40178af226ec011888e802b00b400f8a55000a025c2bc8a4b001e006c00183a10846012c02c835706261ddc00a8005051a003c0098a4d1016025c525801b003a108c4df87ed009a01d401d884d02fe066a00ac9bb067a00a2004ca550b2216340098d7f002a0014525800f0036))) (q (ReplayFast.packedGroup 2 0x340018a4b14aa146400284570d16027c000872b05be20f42448068801b1c9c525400b8e3a292a001ca4f0005002638e87150019000e52a84571496000c0088004800729545248005004a0a340078013012e292c211802d14a61f1c32780190026293421a8cf71afe009463587cd14aa332c00582a3002a) (q (ReplayFast.packedGroup 1 0x69a003c0c7148e00340038a54801b1c54525400180020352005c00100f100260008082800b000403e400384d200065258a550012002c5238a531492) (ReplayFast.packedGroup 0 0x1492001c52580030002002c52980050012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400084000000000000008008000000000000020086000000460200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400084000000000000008008000000000000020086000000460200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400084000000000000008008000000000000020086000000460200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 54, 58, 85, 86, 91, 101, 159, 171, 230, 235, 250] 0x400084000000000000008008000000000000020086000000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)

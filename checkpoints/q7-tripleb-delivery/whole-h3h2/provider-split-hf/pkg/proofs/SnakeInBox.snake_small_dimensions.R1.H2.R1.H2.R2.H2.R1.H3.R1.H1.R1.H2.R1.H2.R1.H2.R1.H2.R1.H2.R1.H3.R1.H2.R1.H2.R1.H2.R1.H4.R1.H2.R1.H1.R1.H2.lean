import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439833) (leaf 0x126645274))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0xc3d802fe)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2102202402803004)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x12e82c)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f63cc59873)) (.fork (leaf 0x19226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdf5b736c)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023f44087d)) (.fork (leaf 0x14227448821) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xda19422825) (leaf 0x134838)) (leaf 0x1ae354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xd2d9e33a)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x7e0dc17827)) (.fork (leaf 0x13e26c4781f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x131832)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x2023e4748b9)) (.fork (leaf 0x12e25449883) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xeadce252)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 13 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0xfa1d432855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xcb58f240)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xff5f725e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x19a2b44680d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x2b3))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11462126a)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd95ab248)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x151872))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x109e0c416)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x2023e478881)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xf1ddc256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xbc5712e0)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x11fe38270)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 7 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 22 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1de3a473867)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xc758730c)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfc5f13e0)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xe25bd24e)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x17e2dc4f897)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x11161b434)) (leaf 0x1e635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xee1cc1b833)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x107607262)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x110a1f)) (.fork (leaf 0x16a2744c895) (leaf 0x14d693524))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0xee5d5254)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11b806)) (leaf 0x1da2c4568ab)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1388c0)) (leaf 0x1b235c64859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 14 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 17 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 88, 118] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcf597242)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xba16c0e81b)) (.fork (leaf 0x14227c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x1025fd260)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224447889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xe75c738c)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x116e2626c)) (leaf 0x1b235c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x18622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b1360)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1c22844f899) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12266)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x5702e)) (.fork (leaf 0x1422644b889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xf5de4258)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xc05792f0)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x12363f272)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 12 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13b846))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11f88e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x13e2744d81b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xfb5ef3dc)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15623c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xe05b9370)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1be33c4f88f)) (.fork (leaf 0x15629c51883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x110619430)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1021e43b869) (leaf 0x13666527e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xd4da2246)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e27c4b88f) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1de344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1aa2644a893) (leaf 0x14c691520))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xecdd2254)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xb5563234)) (leaf 0x3543a85d0ae1582ac5102a)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x11b62f26e)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 21 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 13 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 1 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 117, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ee39c53867)) (.fork (leaf 0xf21dc39867) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xcd593242)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbe15c0f817)) (.fork (leaf 0x14227c4d897) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e27c4788b) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xe65c5250)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x1be35c678c7)) (.fork (leaf 0x1111a7) (leaf 0x2bb))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11562326a)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3d479873)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xdb5af24a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822844f89d) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ae0e41a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x85)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xf3de0258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12163b272)) (leaf 0x1ba3546689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 8 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d239c53867)) (.fork (leaf 0xea1cc32855) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x120890)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x15222414809)) (.fork (leaf 0x1ba2844e895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12f8ae)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x19a2744888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xe35bf37c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1aa34c4a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x114a27)) (.fork (leaf 0x1021f43a86d) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x124898)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xba15426845)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x16a2744a815) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x12b8a6)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xb956b236)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x11ee36270)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 95] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1e23a4738c9)) (.fork (leaf 0xee1cc33837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd159b244)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1422741081d)) (.fork (leaf 0x17e2844f81f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1be17c2d857) (leaf 0x1035ff260)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1298a2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb155b2b4)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x11862926c)) (leaf 0x1ee35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13224444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xdd5b3364)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xde1ac33863)) (.fork (leaf 0x1c22844e899) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x10de14266)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x6a054)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xf7de825a)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x11e88c)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x125643274)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 9 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 111] (by decide)),(inc h 23 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1e639c71863)) (.fork (leaf 0x1e61cc31833) (leaf 0x126e46274))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xc4d82302)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x2402803004003004)) (.fork (leaf 0x13e2744d88b) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xfadee25c)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1e634c59873)) (.fork (leaf 0x11e23445883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xdfdb836e)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ba3344e88d)) (.fork (leaf 0x15629451883) (leaf 0x15587a))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10fe18268)) (leaf 0x1ae35469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d239c64869)) (.fork (leaf 0x1ee1dc33857) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x123896)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0ec1682b)) (.fork (leaf 0x17e27c4d81f) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1a625449883) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12a824)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xb4561234)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [115, 121, 49] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 21 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 13 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c53867)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x121812)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xba1540e815)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xffdf825e)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ea3545a875)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x1288a0)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x2b7))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x114e2226a)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021fc3783f) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12581a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0xbe16c2784b)) (.fork (leaf 0x14227c4e899) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x10a60d418)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x2023e460881)) (.fork (leaf 0x16e27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12c828)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x139842)) (leaf 0x1c23746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 22 6 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 28 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d439865) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc8589310)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12222408809)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfcdf23e2)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xe2dbe37a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2a4528a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x111e1c436)) (leaf 0x1b235469895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x102a03) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x132834)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xeedd63aa)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb8569236)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x11e635270)) (leaf 0x1f23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 14 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x122894)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x14227c4781f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x102dfe260)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x14224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe7dc838e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1ee3cc738e3)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x11762744c)) (leaf 0x1b235c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63dc798d3)) (.fork (leaf 0x18624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xdcdb2362)) (leaf 0x1f62f45d8ab))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1c22844f891) (leaf 0x153876))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x10d613266)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x5b036)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12d8aa)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xc157b2f4)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x13a8c4)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 15 7 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc6d8623e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x11620c05803)) (.fork (leaf 0x1762744d88b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfbdf03de)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb615429843) (leaf 0xe0dba372)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ba3544e895)) (.fork (leaf 0x1662ac51883) (leaf 0x185703604))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x110e1a432)) (leaf 0x1e635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1da3345686d)) (.fork (leaf 0x1021e43b839) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xd55a3246)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1622b41882d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1aa2744a893) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0xeddd4254)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xb6565234)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11c63126e)) (leaf 0x1c23646b859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 121, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 1 6 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13065927a))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xce595242)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xee15c1b817)) (.fork (leaf 0x17e2844f897) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1308b0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x12223c46889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe6dc6250)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1a233c668cb)) (.fork (leaf 0x15229c52889) (leaf 0x2bf))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13683c)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63d479873)) (.fork (leaf 0x12622c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb035e)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xba16c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x152874))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1338b6)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x87)) (.fork (leaf 0x16e27c4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xf4de2258)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x12263d272)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 8 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 12 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 4 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1de39c71867)) (.fork (leaf 0x1ea1d439855) (leaf 0x12c651278))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0xca58d240)) (leaf 0x1e62dc59833))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x7a0b40e80d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfedf625e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xe3dc037e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x113e2026a)) (leaf 0x1ba3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023c4778e9)) (.fork (leaf 0x1021f43685d) (leaf 0x1408d0))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd85a9248)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xbe15c27847)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2644b893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf0dda256)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xba56d236)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11f637270)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(inc h 7 4 (by decide))⟩,(up h 89 [91, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 18 4 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e23a473869)) (.fork (leaf 0x1ee1dc39857) (leaf 0x133e604be))) (.fork (.fork (leaf 0x102145) (leaf 0xd1d9c336)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xda19416825)) (.fork (leaf 0x13e26c4b88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e00260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a22c448889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe9dcc252)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x118e2a26c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63cc71873)) (.fork (leaf 0x19224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xdedb624c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e891) (leaf 0x154878))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x10e615266)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x73066)) (.fork (leaf 0x1b22844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xf8dea25a)) (leaf 0x38c3986b0c818e30843046))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xc357f23c)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1021c436831) (leaf 0x125e44274)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 59 [57, 43, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(inc h 29 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 13 3 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 20 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 5 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x126645488))) (.fork (.fork (leaf 0x10213d) (leaf 0xc4581300)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x610a212422843084)) (.fork (leaf 0x13e2744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x12e8ac)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e638c69873)) (.fork (leaf 0x1922a444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdfdb824c)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023fc4087f)) (.fork (leaf 0x14e29451883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xea19422825) (leaf 0x1348b8)) (leaf 0x1e635c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1f23a473869)) (.fork (leaf 0xee19c2b837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x123816)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xde19c17827)) (.fork (leaf 0x1be2fc4f89b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842f85d) (leaf 0x1318b2)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x16625449883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11a804)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1378be)) (leaf 0x1f23646b8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 13 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [77, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ea1d432855) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xcbd9031e)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde13c1780f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f73ec)) (leaf 0x1da374668cb)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x13e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x128820)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ce2dc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x114621440)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x2023c4748b1)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd9dac248)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xda1ac2684b)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1518f2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x2023e470881)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x11fe3846e)) (leaf 0x1c23746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 7 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xc7d8830e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x18620c21803)) (.fork (leaf 0x17627c4d81b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfcdf225c)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xe2dbe24e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x111e1c268)) (leaf 0x1ba3646a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de39c6786f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1722dc1c837)) (.fork (leaf 0x17e27c4781f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x10760740c)) (leaf 0x1de33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1141fb)) (.fork (leaf 0x1aa2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xee5d53a8)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xb7d68236)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11de34270)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 7 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 17 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfe1dc39867) (leaf 0x13e84c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x122814)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1025fd3f8)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224447889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe7dc8250)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ee3cc6b8d3)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11762726c)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x14624c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xdcdb224a)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x20238440861)) (.fork (leaf 0x1822844f891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x5a034)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d82a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xc0d7a2f2)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13a844)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 15 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c718a7)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc658523e)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762744d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xe0dba24c)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x17a2d44e895)) (.fork (leaf 0x1c629c51883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x110e1a268)) (leaf 0x1e635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021e43b859) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xd4da2342)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xde1ac1782b)) (.fork (leaf 0x13e25c4781f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x1a233c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3f43f87e0fb1d43685d07a)) (.fork (leaf 0x16a2744a893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xed5d3254)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xb5d64234)) (leaf 0x1131ab)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x11be3026e)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 13 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 125 [126, 127, 117, 109, 93, 61] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 17 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 1 5 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1ce31c53867)) (.fork (leaf 0xf21dc39857) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcdd94242)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13e25c0f817)) (.fork (leaf 0x14227c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x130830)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x144858))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xe65c5388)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c678c7)) (.fork (leaf 0x1171a7) (leaf 0x2bd))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x115623444)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f63d4798d3)) (.fork (leaf 0x20220438841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdbdb024a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb215c2a853)) (.fork (leaf 0x1c22844f89d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x133836)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf45e1258)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x121e3c272)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 8 4 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc9d8c240)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xfe5f525e)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x19a2b44888d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xe3dc024e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b452825) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11361f26a)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1181ef)) (.fork (leaf 0x1021f43a85d) (leaf 0x140850))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd7da8248)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xea1942a845)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1aa2d44a815) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb9d6c236)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x11ee3646a)) (leaf 0x1f23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 14 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(prev h 31 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23a4738a9)) (.fork (leaf 0xee1cc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xd1d9c244)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x14227c1081f)) (.fork (leaf 0x1be2844f81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x19a3144684d)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x112a23)) (.fork (leaf 0x1a228448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe95cb252)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xb1d5c2b6)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xde1b43584b) (leaf 0x118629450)) (leaf 0x1ae34c4b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63cc718d3)) (.fork (leaf 0x15224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12681c)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xee1cc33863)) (.fork (leaf 0x1422744c821) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10de14426)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x72064)) (.fork (leaf 0x1722844c889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xf85e925a)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xc2d7e23c)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x108a0f) (leaf 0x125643484)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 55, 37] (by decide)),(prev h 29 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1e61cc29833) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x11f80e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x640a813024043084)) (.fork (leaf 0x17627c4e89b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfb5ef25c)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x13623445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xae15429843) (leaf 0xe05b924c)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1da3345688d)) (.fork (leaf 0x1c629451883) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x110619268)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c54869)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13f84e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xd45a1246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xda1ac1682b)) (.fork (leaf 0x1be27c4d81f) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x12a8a4)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xb4d62234)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 13] (by decide)),(inc h 21 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 13 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c63867)) (.fork (leaf 0x102175) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x121892)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14c868))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e27c4888f) (leaf 0x146685286))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xe5dc4250)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1ba354668c5)) (.fork (leaf 0x1101a7) (leaf 0x2b9))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x114e22442)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x12589a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xde1ac2784b)) (.fork (leaf 0x14227c4e891) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ae0e264)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x12c8a8)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1398c2)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 28 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d239c63867)) (.fork (leaf 0xfa1d439865) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x120810)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1322240c809)) (.fork (leaf 0x1ba2744d895) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x12f82e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xe35bf24e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x13583a)) (leaf 0x1ba35469855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1121ef)) (.fork (leaf 0x104a07) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x20230440841)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x150870))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x12b826)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb8d6a236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11e635468)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 14 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 31 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xee1cc33857) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xca15426845) (leaf 0xd0d9a244)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x102dfe3fa)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee39c5b877)) (.fork (leaf 0x16224446889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x129822)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb0d5a2b2)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x117e2826c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1f63dc79873)) (.fork (leaf 0x18628c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xdd5b324a)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844e899) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613424)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x5d03a)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf75e725a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11e80c)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x124e42274)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 9 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc758723e)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4d893) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfc5f125c)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x12781e)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea3545a895)) (.fork (leaf 0x1c62ac51883) (leaf 0x15687c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x11161b268)) (leaf 0x1e635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1021e434859) (leaf 0x13766727e))) (.fork (.fork (leaf 0x101147) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1be27c4b81f) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce19431843) (leaf 0x106e0640a)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x10f1fb)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xeddd43a6)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb6d66234)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x138840)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 24 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(prev h 17 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 1 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xf21dc33857) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca13422843) (leaf 0xced96242)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1be2844f897) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x101dfc260)) (leaf 0x1a23346288d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x14224447889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xe75c7250)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1622a453889) (leaf 0x63e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1368bc)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x14622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdc5b124a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xbe16c2b853)) (.fork (leaf 0x1822844f899) (leaf 0x1528f4))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x10c611266)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x5602c)) (.fork (leaf 0x13225c4a889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf55e3258)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xbfd782ee)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x122e3e272)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 12 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf21d432855) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x10413f) (leaf 0xcad8e240)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x13a2340e80d)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf63ea)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xe45c124e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x113e2043e)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x2023c4778d1)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xb613425843) (leaf 0xd8daa248)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xee19c2b847)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1c61cc32863) (leaf 0x109e0c264)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023f478881)) (.fork (leaf 0x16e27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xf15db256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xbbd702de)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11f63746c)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(inc h 7 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 113] (by decide)),(inc h 25 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 18 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 31 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfe1dc33837) (leaf 0x13466127c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xd259d338)) (leaf 0x1ee2e45b897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x15a29416825)) (.fork (leaf 0x1be27c4d897) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x103e003fe)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023e47a8d9)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xb2d5e2ba)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x118e2a452)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1f63cc69873)) (.fork (leaf 0x15226444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xdf5b724c)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e891) (leaf 0x1548f8))) (.fork (.fork (leaf 0xea1b432825) (leaf 0x10e615428)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x79072)) (.fork (leaf 0x1b22e44c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf95eb25a)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xc357f2fc)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1e61dc3a873) (leaf 0x125e44486)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 13 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 20 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 59, 121] (by decide)),(prev h 33 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7345c144818eb226b43ab447f83ce23da22cc45911f111f647e845d0685078e0f188f688f70e7c4af83a088f323d430b84779162190a23ac35306b20d0c47f447384a2116c376875e88e323c408883ed02d511be47a88b30c8511b612b86110b2e1642235c2ef05d60912233c85302df05bc478446591e61d9c3b4862f0c6e226444a890b0cca118e331845a88c31d6c4d5875e88bb2004401824088b71dac3b2825088a70d3420942a18f82114a14fc29f054208ba22cc1b70f4e114e3e2825088a3024c0de444f91ea10ec04b81bc853b1e043c2824085370a7414d822e889b0d6447d41b791f21e8c0db87a6851b0a44146822e8897098419e427b84f609f412244499b3e36ba16ac2d517e110fe16a8bee887b0b545f6443385aa2faa214c2d517d10ae615c8af0883b0ae4577440785722bb21fec2b915d50fee15c8ae8822b045457143e9822a2b821f3c11515bd0ef608a8adc8777045456d42c385862b0a1d6c2c315810eae1618abe874b0b0c55e438185862aea1bfc00b15650df616d8a6086ef0b6c52f436985b629721b3c2db14b50d7e1648a3a859f0b3c5154351859e28a2168c2d114390b9e1688a1a858b283417382c513fd0d3e17389fa868f23b437e434591da1692126c8eb0499017e475805e868723f445786f710590cfe3c6833706150cf618e830c86730a5c11743298ae615d4485430798121bec60542d597ca00045f342cd86520c420b5c16b11e10b2e5198a35058f1364479409b89da026c47a42c3956e095c55c411595ae2b64089c8f10226045447a85a311f90af6562893f158d050e0a188f085732b941328ae681d72a94551893914f5037e06f8a8e8017002c54f8a8f0556002c16c82db153e03ac5288a6114e6002c16d82c9153e03ac5508a87151229ec5378a5f060e2932155ca65126e299a075ca8f148624ac522400b867203ac16d8a6305b2295416a8a41059e28c415e82b905860b1c16582ab001636b46d589c08017002c4e742ab85562772165c2cb13cd0b1e16389f485870b0c50242b98572285215ec2cd144503ae16d82d905920b3c1688a7714f2299c5308a5114a6291451e8a2b143a0cf416282bd13fa27fc4fc89ed01d627aa19eca0d0a7a282219cc2db05b20b245458a8d14f60bfc5398a6114a60c1e51d8a33124e28d217fca7b14ca24cc53342e785ce27a412989ea85cf0af44f642db94ae096452c42d985920b5451f42c985b20b6c16482c5057a283c5088a0913fa27fc4fc89ed01ca27aa16dc2d1143d0b661678a2c85ab0b5416882cd14410b561678a2e85a3285c0018a18859f289412a8a26859b0ae41648a1285730b0c15c8a0285870b1c16189f2858f0b2c16389e485970b2c1668dab1b5226fa166c00b13990b2e15589da85930ae41628a0085730b0c15c89f085870b1c16189e2858f0b1c1648da91b4e26f2164c00b13950b1e15589d8858b0ae415e89ee85730b0c15c89e085870b0c1628da71b4a26ea162c00b13910b0e15589d6857b0ae44ef82bd0586368c6d089b68587002c4e242bd8556274a15cc2b9057a36946d189b8857b002c4e342b993aa0aae47589d08017239c4e140098012260c00542a5801226040054279801225fc005426d801225f4005426b801225cc00540078012255c0054005800a246c0034265800a24640034259800a245c0034003800a245400340018002244c00142578002244400142558002243c001425380022434001425191da23a4483424591d6239c482424191d223b4481422f91ce23ac480422b8016239400442278016238c00442258016238400442238016237c004422191b6002a10dc8d90015086646a800a8427230c0054203917e002a100c861001507e642f800a8397217400541c98e26001a0dfc711000d06ee387800683731c3400341b78e16001a0dac709000d06ce383800683631c1400341af8e02001a0d6c6dd000506a636c8002834f1b5c00141a58da6000a0d1c6d1000506262df8006829716e400341498b6e001a0a3c5b3000d049e2d88006824b16b400341238b16000a090c5870005047e2c28002823b160c001411b89fe001a08cc4fb000d045e27c8006821f13dc003410989ea001a082c4f3000d040e278800681fb13bc00340f58976001a079c4b5000d03c6259800681df12bc00340ed895a001a075c48700050396242800281c7001c241800481b3001c240800481af001c23f8004815f001c23e8004815b001c23d80048157001c23c80048153000c23b8000814f000c23a8000814b000c23980008147000c23880008143000c2378000813f000c2368000813b0024235800a81131174004408788b60022042c4510011020e227800880ff113400440778896002203ac449001101ce1a3800880e30d0c004406f84ae0012036c255000901ae128800480d308ac000406784460022032c1210009018608f800480bb0474002405b81ea000201ec0f1000100ee0778000806f03b4000403381d60002018c0ab000900be0548004805b0294002402b80ea0002014c0710001009e0378000804b01a4002402380ca0012010c0310001007e0028027000d00760028025000d006e0028023000d00660028021000d005e002801f000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x23ea1c2c38511f51ade1c588fa87130e2447d438d871a23ea1d1c3a311f90e861d088fc82db05b4478459184ae16420e0c1c111e9070e0e188f48453001c11441c5838a23d2359c2a511ad1abe44588fe8d57223c47f4699910e23fa34bc69711ed18be31788f28ccb224447f44c7911a23fa234c88911fd102e20588fe83d307a447b41eb83d623da0f3c1e711ed0eae12a84c686d31a6447b42d18d1e23da155c00908d102d61d580b5155a2a8c2b68aa4816b19941b48a8f05560da45478665016a0b445408a6906ce17f4165835105ce18ec1a789f7123e27e2155ca7b14fe0aac16840b594ca02d453345a391ee1aa42d1469f91fe22c430b8338849323f422188fd02220922349c0c1017e08ba344c6a309ae1482340c8f1027e042c0b544d9893a1362338c8f1020e05dc0ba466d86ae08ba31dc63b14150da61b48a968837106c6b94669883635c2332c36915310b2e1658a368bfb17f452341bd91ea026410a81bc8cc723cc26a866191e61954319427f98b609fc62e465f970219645c1465d87b20fbc1a583c88cb723cc485835f0cae18ca326ccab0f8e32b2321c005048917ce5e1820d178114a65c78b9117022e0c5ba895316d9145662d876d18b9122e32188f488df0c2c498831287df214c1f788fc87ef0a7c209439f91f211ac47c8285063a0ada1bfc4610742257c1cf437788b617cc128417382e623c21afc899112a242a17fc28506210b6e188896106150b6647a84eb08dd0b261f9812f0799083636288f7041a1b2447a42c391ee07cc0f242bd8342067c117424987ee092215cc253091501a635e86510c9100861e483c50042016e02d8069045d045647a859f0ca6191a06fc2ed05d22422005c2bd0c9a0ae408a82cf15aa0b0c1bb835f00160b2416c82db15662a8c55a8a6505fe037c5338aa50a2a28d206fca3b14a6037c5338aa50a52291206fca61149a297c53a8a8701be2a6a1afc35f14de0dfc0758a8286ef0dfc0758377150e2a740058ab48c9b04ec57f42bd962a2c4c32682bd160519361678ad107d210741d6c13b15f90b3e1d6864d06d22a741678377151119365588369152e2a3c5578aa512762a8a1b4c2cf150a2a0c17f82d1858a29aa167c2c506be29c2162c3690c9a196c16782d10c760b1232dc2cb147119362fe8a488c77281c2558a088c5b2f3c0038bd08c53305c0028c188c47309438d8c268c3f337c3fe8ce0897323ec6a183db1a89106e47d84b91ade106c6b644b9897223fa30ecd8f054a36421becd97001236621bbc35f14ea0df42fe82d914a10d7e1bb861d05960d7a30ec5fd149904ee579813b15e90c1e605830711fa092c60441bd837a23d230cc8f102f601540b745fd9486026c52245f998aa31a46358c5b18ba313c4b48c46809f127c473804e8bef096412242678486099c11645f38dca1d1a2f8c41b10d210422f7c6550ca6116a2f6c777121517ae3ab8761094e175c1288771121517a60df82508bcf1d843ad81b3094e09422ebc76f0bad179631a88f28bc7211441b43b19a4e0ec469445d78eea09422eac78b099a131a296c52d0a41140e2818505048117460d881af0ba104964798127024a18c22e8c8f90b9a26c43d445cf8506199424645cd8f4223e22e3c62d11e50a0e334866d08b50a0614182810489170604882448b7f2e045c1867111e516f66558cad0a761f7c47c433991fe221c4d8888e85270a4c19c41c7838e23d220dc41b11f5103620688fe80d70b7403582e0849309241cd41438286171c47b45b58ab616d42ddc56704a116e61b6836b045d16de3be877f04a116d62ad81030aad16ce3d188f88b6310641a984128b5f1f743f082508b5b0f244b383c28b5723dc107812b03cd0e761d189430739113622683c283a72e040e98b828b4b17e42fa890a80bb017412245a391ee170c30f86908b3722bc45988fd08e223d22c7cd75088e35da25ccd6d1ade12e444e88f88b1b116c12886e10e89162e47b86bf0c2e1a520d1c74903461d0a1fac8f108ce0fd42c4c94102e1131647e86ef098a161e41c883f1215161625288868b072cc45a3447791ea167c23b458189be19222bdc8fd0b4215222b0c9890ac115d63d588f889bb0d3426e457386c2158e1f683c083cb079447b43b5876a24222a6c8f511fa22c42cf86430c9613940c4854991fa22c422e8547906226ac41a45198ef614622a2c3c112ea0f1229ec52b0a7a14922a1cd5704da35622a0c94f03c912160848484895b23dc10584ac8a7f0d4c208453b99560bc465645319a4e34a4422884704a114662b587fe8a2f094437287aa89ff222c4d2889089fb0c3c4b6830a89f731fc64944f999d609ac67644ef9af213ba27bc295061513d61b0840889e7193447a44f186a6102a25bc4b71b0513be25b8d80897b12f447c44ed9156229c48544dd8832104226dc83311f9136635485070a3d08e611c88fa8993232445586c311b9131647e882f136a20ca261c503098d13063f7830c897b0acc4ad82b48977349c1d78d28897335b42118d6e896f35f413c8d7e894b1e4425244b58d26269434c44b38ed221243a044b18aae264c2ac44af92de0c32256c8f7032e078a252c78f048105d60ba88f08943213447d83530785125e08c814904a112363b387691215122628e89930a35121e37d88fc890b072412844839702)) (q (ReplayFast.packedGroup 6 0x1bbc3b047b191f21354319811b0d951eae1eb83ca8f53137c32a87a789e626643244187817a1e020c0c181030e11aa0e2c8f5038a24b40e3458991e216240b747a5884611a2020c261017601021e5c3c312960f2a336c3550cd91e8e47e88b111e90826104821712111e8647c87930f0e020425e479f807e02ec096803489bb137447f479d81fe057a3cdc8ff087610243cbc19d033608ba116c23104591e5635d869d0d291e4e0bb817b08d507fe0f981ff0d291e3608586c88f0f05dc0bd82448f03082c0f9812b03d90e761ce88fc8847108c47d477f889a0f5c47d40418082051401a471d8a1e0eaa196c32d0fd623e20d6c26f04e208ba0d4c1ad03521b42386ccb9197614ec64f8c8119151c2e6838d1c8e13341c68c443399f6335c21947079962330a382cc8719411c0e6438c9a8e03318463b4307860e312a37fcc371895188e61b8c508be717cc31146fd970e2e7231dcb87174518b61fd8b708c532d6c5b8461d96b62dda1ddc3bb168d04ee09d8b228bfb2c1c59145ed82762c722e5cb07163916a6214870d198910a61de870b19650ef61a8870919390d461a8870719110d461a8870518f10d461a8862d18c50d46183862918990c1e1838351077a10a45fd4307860e30e21a8c5a906a21c0c5da45a98b4e1c045cf45a78a321bf45c4451987f618ec5b943fb87f618745ae43fb877617f45a443bb84d60fec599426b82760eec58f413b870204ec58440b78fca09ac28c407984aa02dc03e819500f1130e3c884cb04aa184c27384c28af70294050857a8a8721642e544b9917616a222bc8d10dfd115646885a6843f115c10f406388ae018a213c455084d08f622a823c858b0b1438e42e7858a2a4c17385ed15550e0616283810a862a5220dc4b908351c4e25c87128e1f1c3c389477d9a4a34d23bdcd231a691dde6928d328eeb348c699476f9a02344a3b6cd011a211d56667843e8ea732a465f4751994e32fa3a7cca919791d366538cbc8e9731fc64a474998ae31b239fcc5918d91cf662c8c6e8e6f101c62142d597520b52399cbab05a91cc65bf8b928e5b2df45c9472396fe2e52390cb5116cd002e0058b3e8e3f002c59e471d95260e02162c71d058a29b238eca6915010df66c3837c883b36141be43e99b0e362a1d6cd851b1502d605a8b26869f02d4592400b816a002c59442cf869e2c2a05ac71d075a10741f480b5059e2b4a38ec34f16211c561a78b0c86fb36241be44b79af612da20dcd6b08351c4e6b4841a8cd3359c33447119aca19a225ccd4109711c3e69f84b88bd734f42f5461f9a7617aa2f4cd390bd110fe66e843e887b336c21e44f999b213e430f8ce489f313e4678470d995e1c2e64c8709990a1c1e63a870598be18b66248629860e30d2203cc05080d0ff660083fc87cf2ff41f3462397f20ef2183c4290c4618a45fb8307181918a63148c1a8c47188c61442d5977a0b521d2cbb907490d9e5db83668be72ecc1a844298e0610a43168bb10be62f12316c62d17a51c0e5cd8701970a1bf65b7863b96b218765a285fd965e0fee58d83bb82762c121c0caa905cd04ee2f6813b07f60eec5648aa7070104ee09d8af68bdb2a442a1ca6914f90b2e4fc82ca889327dc165437d88920df430e8d9486fb0df46ce44498892150c30e8d928a870df46cd44b98a86355425c8d4a8a87150c6af45eb8bd6354c25c8d488bd7150c6ae45e98bd2354425c8d468bd3150c6ad443f887e187c674443f89f233d221ec43d0c3e339a21ec4f919e510ce219861f19c510ce27c8cee880f101c2198307182910ce3148c22880f188c61843fd87fa101c1838c12880f18a461043fd8c4630ba1f3c3e707fa0c1c60843fd8c52307a1f3c62318590ef61de83e7060e303a1f3c62918390ef63118c2a85ab0b541de85f317990ef63168be0874b10fc1d285f317950e963168bdc86cf10f41b385f317910d9e3168bd886a310cc1a885f3178d0d463168bd4869f0d3c20380b5159a0f9a1a7c13b15f50b9e17383fd077a0e9456542e782762be2165c3670bfa0b2c1a882e7069e18ea1acc35911f5179e6a683ef1a9d175e32886550cae194c2f586ef04a2129c3ad85d70bd906be22d82510e8a06bc3ae40f1900e20242f3875701e217a207bc257027e042c07b45e391fa1bbc2f146f591ee04dc16146f18ffa0c42133c00104cd175612a85d48a7f23fc20c853e882323fc14484190821069e12a809700f104f612b813d021a03da0d1c1a7034518de3fe84f6899309542614475869611d2004c00909910876106821c8c6b0b844af82e28717147c4c6852480df23cc31b898f0c6901b647d806d00de0e2a25ac4b511ed103e20788fe8813102447f46df882223fa1cdc39b11f9192e32588f48c8f191c47a46338c6623ca318c63111e51b7631b88f28c93192447a46458c8a23d2367c0070d9d0abe15788f88db7000436f426d84da219236cc82f11f91b5e41b88fc8dab20c447e427984f22312369c0050e291b4641688fc88bf20d447e42a5854a117a34ac69511ed1a4634888f68a03096428046cd8f5223e21a2c113068908b6000822c8d971e9c47c44bf800612fa1c3c38711f51b2612b80f6855b0ab447c42b1856223e2159c2b311f10ade15b88f8869309ac1a442b5856a23e2362c25500f100d6129803482e305c4478438f871e) (q (ReplayFast.packedGroup 6 0x3f401b889100ea09a43b5808911ee1ff443084a70eb61d7c1f780770246092c1f7826109361dac00180af11ee09c413782bd109a193c3a081a311f20d1c0308457088a233c263821b0432232a091c3c9028223c207ec48f11f2193c07e83c9028223c2084c8fd10c222c424783110d5e131c47c832d1046193c259884b02120f241f784a711ea11843ae8221103e192c32b86510fea242a084c14111e103f61f688f080eb00dc47b889104de09c44798261057a09a447a8089017a01d447b80fd028223c207ec8f701fa07ca03ac8fd116221ec3578075091e0b3447c8109010501d647e887b11ea22c43fe87a900ea1ecc07884a910360b142a440fd91ee224401b8123017a0c4423f80fd10ce23d207ec1b1066e0cd419787fd04de09c447988f50792213447d83d5079e06bc445865509be1ea407e864900ce23c422283a0835f098422d8251093a208c3a188f90dce23c410281af121106c61f688f0835f037c20f82b681fb23cc47a80fd0caa137c25584f3022605c2091c891006e23cc13088f506420cb447c888b0106166432986b10bc9020e22d8574806f00dc478406187360e8c01d8061035a11ac09140778ffa0b5c37c40758f9a1182034cc7b1922328c418403791ee02f401b8311066a0cbc3fe81f3026e11fc4488269040a01a403b876b10c2129c47e875f07da092c1e483dd07a624242178075073a00ec0418123035901de47b80bd006e0c443fe813711e6022403b88f7026e0fb41e483d911f501de47e87a910f61efc03b83c8824700ac16f407787b223ea01bc8f1112e22441308301064e0c6c47b81f3017a04dc23f88f304d20844102806902461dac253837f07920fbc1f683e502ce1d7447e890902be1bec01b81ad00560b7403b82e282470cb4190812307920fbc1f6816711fa056c3d4804b036226240d7412387b223ea034c89104d2022403481230445225e47b88f3011221ec47e88f1026e0fb41e483d911f521ee43d88f4912323dc09b83c307b223ea43dc8b10f95079e0f387468c9f1dac43d455989d6193a21cc439082503f607e8559110d223e1e78908906f23dc10588368ab3041408c8558911b34843be882d074f34bc69884bb1a2a346a07ec10f01fa15620c6cb2b031a2cb21d0c3a70741222e479865509aa221a22ac42105490e861ce83a1057600ec22a84bc9113322c64f8cb4910f23cc31889970c65160647a845b0bde1602173c45b0ec10b16272848a81d70b1407582e690df30ec627486791e6194c2cc86b10bc9020647c808105de12f242bcb2b02fe2cb242accab05fa32b23efc2450f0e1f2602281608ddb342468d423b91f21ba4473823a8b5f0eb420e411796ae2d7a084c117021106c647c845b04a206c43b0411b995616bc65641178236045c36541278dc61b6a034c8f5011223dc05e88b300d21f7c479406986220c343fe82d705a609bc13882bd05b2049c27588f30226192432a8251106a1bb41f787bd07361f24428884f10361abc44a88f5113201a448547df864223e444d886f10cd12e60c98195045d1156014822e86ff0f6447d407591fa0dfc03a839a868b1d6c4d4875c84471fe43b584a70eb5048e47b88f511661dac1f787df04de09c415e84c70d5e1fe410d83ef015a129c16c846102460d1422a84b9119e215c465822310a921ee24d884d104521d62cb824090e323dc0f9812b08fd1be625382d90ebe044c37c839a90df049c47a486997e608e45fa43a997e61ba45fa43a787520e9a433c321065a1162432cb810cd62e0a431c1f703e224222c9c5930b21049e45984eb05b2049c32448618ffa129c23048318ea61c343aa8ccb0eda10f4418485d8ca22172044c08911ee02f437a457584a20ddc37281e7930e1d12044c08911e10426084864883631b940d88574821323e426a81090d95022647b88ff0342067c05e8141035a079c1e083c308de0c341f883e501120cbc484842b0dbe105447d47cb91ea194c3e5414b8296179242fc25105421bb43de485d8cae242a42dcc8f10b3328c65c483f9972332a41cc8f7041e20de0a081e2906b116c12886ed0ec120ce190830c90631dd467f882d1a1a20be68f8d2e905b1c3c30f84b70e220eb4277841c8b5716ac47b43a7874e24222d5c1f30b5520ae32a82508a031954280482984222422413c31112ca0c32412cb5f16e9208e3a089a70e8520861f687de903b195432448198b3218ba40bc65509c61922408c4cb0755123e05e8321062107a647b81e3128a07a215cc48f0571203e329864a8a2f06240a3864a88b323e422c82a109aa145a403c4990ace148a402c2a104a21b9436647ff826e1fde1ec85ac85930f6416447f389ce0eaa3f5c7e9093a1f8a3f3c567092d1f8e26b86b10a391f7e0a083c083cf23dc0f8820503cd108e452842311f11f6e31781170bc91f662b284d10a41092623082488f531ea447a47d7881210ec47a47d5817202ec11747d387de0f123e8c3ef07e61d5a0e0c1c11282070a3e7c19d033606b23e6c8f511621ea42f7845b0f97167c32547c7832e061a3d2c4190f4905860ad893d02c11f0e47c823505d60ada2b1c12f0ac514b6266852d09911f0624982b8826704cc11745478a8e23f224ac5c50b8609021fcc4950571092647e8111088609243af875b04960fe41cd47bf87de0fcc3d9c25108b6) (ReplayFast.packedGroup 6 0x343a2d4c4f919623322203c43307520b2c22485a887fb0ff41d48407188924561fe8c40909b0ff461f44f989f2213221ecccd087923be06288ee8d6b1ad447947b18f6223ca454c03b1151195e32b88f4824f1c5c09342d78d460b5a09ac6a311ee1ad409a847e90c30ccc430455b8a0e1aec2b4855a8faf183447f860f0bfe1f5a3cac79511ed133e30584cf0e391eae13087aa884b108c21243af8ee60a043bc8264850f0ee41d7426786aa0a1c118826682db05b44784913832a031414b81a6858b0b1447a49118c12165c2e185908bfb1c542fe46458c8a23d2332c8af0cc9243e0618310921b226c263490789321d12482c5970c5d240e1eb83c29203332c21e48ef818e08ba476c8f50416042c0e348eb832e10e21adc35b06ba08ba2e3c8f30b8e18ba474c0c50d89239e3aa876c91cb09ac1dd858310ae2c5a471ccb511c3213466384f88383070447a483f907e10f246fc4bb0a6223f246ecc5b12d23172383c7070865103e47f840b12e2103a211c42311e5236e30184e91021171e4ce85c691b323d45b5865f11af2dd45c548d5818a06b2468c8f111ee050422e88fd07da23ec1ac83d90791233e697861e890701140bd816283a7074c2418908911f0f544474529972214a45b58b748b630a2421d85b0876b349c69483b1076922b65c0866b170506460f9815a831f063c0c88908812b025436243af875e0edc47e8245108a22b2466ccb91a5e332c68f843d118b20c468648c392b20aca1cdc8fd07da0e6a02ec8f9046a22f2012c15f004a017245ec8f9056e2494158409f8146027c45e88f69183026417048bf8d46135c28e48bd8d42125434848bb80060bdc12248b9913618ba456c00304a1015602a816c915723c40b8892102e522a601980f7021a1e8a452c58b11e9227e080815c8d4f1a84353815a8203040447d46078a2a31920ccc607033223d2091c8f7017a048a44ec7e90fde23e41428312912f026416e45bb8aca16ea448c23711f522362ad89910abd13c647f841909e121c6284852090d314442e284a907f10ab647c82ad12d60aba132c26504a1140628082508bcf1f943f6890a8bcb08e437086da8b6b23ec2f3888c80d3179c2da85e518d631f46328068859f112458c88f11606215c1678b21166920b62f3882c8eab16d43aa44338bca16d421945e98bce17a227cc5b509f11c5622487148be70ea42f943e787520f9a2d3c4490596169c5d143fd87520ff239bc3a90e6d0d3e224834e90cf1124167413b8596112409d40b5889202d21a8c2cb075211241a88c9a860f0b2c22483a9060d18b622482cb0c59146622482cb0a310ef616583a908920ef22f6c2cb089217b2429c2cb0892169c5ce43bb88920b2c1dd426b88920b2c135438188920b2c1c040eb88920b2c07543fb88920b2c1fd8b768e43002c390470f8bce1c3a20dc5e708351c4e2f387128bd7179c2f5461f8bce187a3b7c5e50edd1db62f2876c887b16d421e443f8b6a334421f484d8bca33f2418c5e519fd1ba6285850d048108e6374823911f100960ac802502bd207e47c8237063a0a14157481d91f2090440786e30b6501361f1815900920134244481b8a522d545af466b8cde19ac128481986660c2a40bc1f3026e0562243c8530781092e1258486824f1bcc093480f8f121e2c120416d82da252c0ba42f991f20a1423584bc85e70bcc17c890884bf097c131822e85ff0c8417f480591f20c8425e456d954a15b455147cd94ca142453347bf91f2320c29d88888d1f23dc30b88f70b161afc4cd868e8f3b23dc0a0875b841607aa38fc2cb08922c641dd46fb87be04dc37cc3c312f20f1237ac3df025e0f1a375c11102e509fe13f8c4f186630ea373c5e71a420e9c3be87130c3e12dc38884ef0b551916322899d09150b1635f861505891b8638b87190481181e30388f28caf195426f86468c9f098419284af895e0c3a005c4490e3e002c58b885680170d3c00545e599ee0d6467c444991f62b14563810085970b2c24f844887530ea443488f88b6b33543f78cd28b5736341be45a5900a23e2058c8f70162083c4384575910621e43684571817a20ca26ec8ff086e1372039c1770f3901c6039807105c115be47b80b10b5513ce04087c30489132637086eb0db506be0d7845e8967205c47a44578ace1264403898b0a3d10be47a84df10390f762b4856b12150f6e47c86e909ae16ca1e7c2c709ae12f21d1c251094e16d2029c56509be157201cc03900a600d21d0c3330ffa116c43087b2873b0fb41e6437f8e8a1d1c24f82df02b10d1e27284c886031ac424e848885bf0f6c47d42d791ee1ad423f812a829318bc0a48632844723cc35888188443129c10c421b808600d2092c8f311ea0494407421989d612c201bc03711ee02f437a41b18ff60ca43fa85a5097d06be0d986d0834710ac044c415082501de2b8856f121500de47b80bd006e253c0c98195035a0c3403b814111e101de06e847e806f01d404488f7006e01dc47e88f3113621ec47c88fb091e1ff43d487cd10c21ecc478885302820f241ec412391ee07cc09b847e821304dc07ec3d9078501de47b8077028223c203bc8fb00ee0fb4478407787920f6203ac26900c30ccc237403791ea022447b80bd112209a4137827104c20af4479803700ea1dac24d8109006e2244130807511ee)))) (q (q (ReplayFast.packedGroup 6 0x276447b4089885a02224f2c0fb102d278e65582f51959278641e88431215277e080815e93bb1f2c2c049db8eba26243b049d983de08140f549d789521f02301c603068d267647b81ef1293081423f42cb8e0e0b2c31fc53b190118f631f863d0da1250e41e86b6927f1ac43f188e58bba18ba3e6cd151a362522388c71109dd16d620a8417121116be21183868b570a5403a458f89ae1fac4e68158860f26743e68a7b151e15b418344498b1e16aa219c58f0b6910a62c7893f0b5d101e4ce87cd11c90ea649f899d0f9a101a1d2c93f0f9a26741d242cb927e1f344ce894308660ea416584490852330a16ac93f0b1e0b52373c58f0dcd01a649f858f00d11c7e4ce87cd0e3d20b62c7882c8e0324fc38045a78f9a26742d3474b927e1d2a27dc93f09f504ee3e6813a86a324fc3e6899d12860d42316c7cd133a18b228cc7cd133a14621dec93f133a1f344a183bc8bdb1f342f648538f9a267442943bb8f9a26741dd426b8f9a09aa075c7cd01d5160e4ce858287f726743e683fa8e432674390400b933a002c5a88b68896f163c25b44ef8b1e13ba4eac93f18f5274e4ce8b4c93a326745a549cf927e31f24e6c7e9093e14724e5c6ef0f6626243ae45618ac215724e4c4990a4d271e3fc84a7106927163fc84a90ead1dc62eb86ef13121fd43ae877110b9270e47f841508561b7a2e7c6f70dad118e2e784630919254647f86df12a2102a4e0c5070b76149a4dfc1b7134d24d61868935062520ae329882a937b03ec36449478c6601bc21189469377010c02c49b9820218ba4dbc693061526b619b84f6894712e40c344438d46162a088c44302210ae625182b8935718a431dc63b06cd26a607d83e302b1237646e8c468b1f163c4d488fd1aea22dc6bb458f8b1e23d24d4cd75088a35da43acb7b0a511e9647987650ed6116c2688183934e19620c0c1810306037a359c41911fe108c3d289b5098d196629089850a49062647f86ab0d6613b20a5c1890295189e32c81d111e9125e31386890a3a03cc24b4491892221d24d3c62f092e18ca4d1c0fb0f19268647c86e50b9926765a081991685266e1ef83ca903723d45b68b791035266647f8419051e102a4cbc0bd064a0c324c7c8ff052a10ec4b6498d91fe0a3c278496d91fe25b42044967996a259a37ec66d078504e64628d1e826704e4099428b8dfa17ca03cc097051601e24c5c6ef0eb924b6171892d05c9261e5c081cf1705260e07f815c93030d4c3d5497f887606f24bec3570d2525ee47b80c3106d254e3e68a8f0ada09aa1c0c7cd070114465b08b7512a506660cc851111ed25e64268c528b9b23e43f484d70b9925de20c835309e2254436f4973864225c6059831092db25dc206460b8c12182c12043818ada0e023ffc3530ffd1f7627587bc8c6b0f7c1e2408f811e18d2132c2f70fba0992025c04b00921d1244bc443112d25ae08085c68bf331a42fc8c5b18ba1de461d8773115a25a61b38b8b17410ebe62d83af18b918d617e863492cf2384684491f8f7e238227cc661123d0ade07d838680630abc01882b6856b23e426b82b4880f250c27c844907520b2c2148cc886cf250c1b343a59286101a16ac9430e462dec16a8b8f0e6e2e943a483a509f621343a68c5311ce31a43ba8c7d124e20b22f9c9430be525964a183a48e67250c399466b92860b52183c943060d0ad647c889b0b6508ce47c824508d608cc15a426584ca09121d5c2c70756184c47941c592ca19ac32981c492cb09443358655038916d648b85b51a0a3422494c8f309ae24a24b1c8f70416078a02cc0c100b200d21e3c3d9078d258647e88b10b4206ba4afc8ff11361e0c357495d84d2256e1f985448b57322c652875311ce1dd438784b70b5613bc388861f1a5e347c462890119721c343268c96822f2e3c294865f022d256622d83770936208a4abc66b11e525561ef8137078524be47b879d125e20da2fdcb2b0bf62cb2432c86511e51de662d877918b9254e5c68b550c5116be4a18d150c3a2e2c5d083671876313c6328c7b1916327c65a88e1122e347c3be86290dfa17cc37f87010e061c1c6858d1b1a62187c20d84b70b5e13bc33485e9129334b46828708850f349c6948847050d251e1c38100928b0b1c28e406580ca0e3a1cdc6b50c5d044647e8111073516de62d85b718b916462d085908afb0a6434c45778aee15f42984943975e1ad45d640b5816a2c64590493f98e60a6463842879a4e0a1c694493b8a1a1f0249cc8f30c1a226c26b81010d4618ba307c28f10650e1611a838487ff108c1ff86aa8a23183c479450f8a1e1444120417d82fa05e44844937899a0eaa499c71b061924ae0a081ec925323cc44d86b10c2224122f0c5df0bc218ba1adc2bd06b61b22493cc8f1a5e328c68f8cb9120223123b7c28506661dba492cb030bfa2cd459b8857162e172a490c8f7017a07cc2a0c8f70a8211fa3b7c25b0edd247e0a482509237083410586489233141c34d4831996a32dc3268c970e051dbe18e83128e6302f4327436589a61594291421986c60d94477418b8ff208620c1c183031611aa391c7310e462e045c18b7916da254c5b5410f8a3e043c28e476d951e1f3407541b1894e06c23aac7550edd10fe21f876e87cf10fc3b6436786ce0f9a1a7c34f167102d605a8b3a8edf20c43b749179062) (q (ReplayFast.packedGroup 6 0x266e130899a949b18fc21e492191ee04dc4904a4b922a314a1bccc6906f1292626b86a302911b3626986cc918310ec4604a47857a07cc0f641bd91ea10ec0cd81bc948b17fc415806e948718fc4ea4a4189ae1a8c2e34a3f8c3a18424b5c0dd09ae1a8c4b581588c7317fc4158638947b240421f89ba8b9f23f445785ce94130eb420e4a07913e18ba4fec8d905e50e5e3f48493117d0e4e1cb83930811277e07585ca93bb314c4ebcc690c49140618e89348443135c27585bb0a021fe411084a7041a277444647b1852a1ec24e9c0930d891d6e47b812b0eb51ec621b84088ef328443d887790dfe22b414549d191e62d5432f89fc8e13342c68d8d310c3e106c1f4837d140217a46958d2d0976340c38449cf9866188a4b2c8b719451cce47087010c7d1b8e6528cb88c47188c28a8a108c2b1b8c517450b8a16185227bc33309ed0d6e00a801306b5141638c850513ad0ff639983fc8cd719ac1fe47378e661cda25bc66b0e6d0fa625b83e8875b12dc1d6474b939e1d2a45bc9cf192118964e78c8e869f0d3c4e940b5816a274a223cba712c9111659b89d0882b111447e88b7088e23d2111c417082906de0db8222892f189424b4887910e277a17ec2fd11ed25fe4bf88f48223044447e497792ee23fa2f2c3d911f5029e05380a90bc922a61a5812f07b20e723b6c76d11ed06761ae819c8c07132c301447b88f623f2434c71910d100f601e88a880bf12ac02f463f8c7e1efa2f9ca090be527860bd81ba9377322c6528cb90e0a281a1d9c5b507660e22131c9e11a5104b6131812c90a7214c2f9412d825a26ea506ca0d1a4d28ee41e8d2894732e5c1794a37852a25c2493cb8b0c75184630885108b4f1dd4634882d139e249a1b3c5a706cd28d647a85a10c02191a519c5870dad27e665c89f89463167c15046678832103a2dfcb81170616fc333482f8eea20ba366c7c50d99160e2c1861c94132d5442949dd8a1207a24eac90114110e3e30f838e90b71bdc4e24379939e216c480437186e20de448ec15f123a0572167c2cf13a124f64ee89da924b24944e847b198ce27523b6c5070d7e0bf2334c29505b518462fb8b8a864b0c94139425f91e606dc30881490f61086e12f821a8a4716ec281852289df1db41c080b114f50e3e20d85e9096e19a41f484ef06f90e2647d838f127a0e22517c423083216ca0e8c74909f62dac5bc88f50cbe2e3c68288fb1a2a23f464b8b5f11b22e9c4b2884d18a631a44e78c8f19461d4c47388cd1742349c6948367108e0ee461d84cd189e32e4632890103a128b6264824094570f8420b832703fa0a924d1c1291345133e27284ce94531b943b28744944f108c20c89be944b1ea43e582509447264408a496d916e22c43d648898a2a23323d6c8ff052a25b23cdc3dd0cb117de32f8b6c88c7313c65c8c65120222220ddcd271a5214c41dc83b70bed06ce47e86ef03661b5a0dac6ef13b606ec0da87ac880f29ec5818a8f0ada101a0cec12908c5016e47f8295131e1e6c0ce805a944323fc0cb896c911310fc0e8c43313aa222447041cf97022e0c45681d1039e190a373c6e71a0a342250fc11f0c5d25c619b897093ef05e44fb4a1d922e347a4b3c1ef03d9175e42e87f50bad11262248c8b0e1a349c6948c9f12020ee442388c5099a259c3734a1b894e22324f8c9f10a391ab626b85690d5a19622b7c76d070215bc53d4a0f960623c458c8857141d181e30389d4858723dc05e82c285f7313c50842f5995632b4172c2f505f62422034cc470a2a01a20dfc28501be0b920d9c1bf0365286634989ac942f2e944b242fd8bfe1a8c34a426585fa099250acb3513a1284e18d8310942331944ea4a0f8b96160a0c7ccab195a0e8c17d82f5031d20c63f48830837b042c0de4a0d93ce34a2503c901196a281a04ac693012927e648089f88c5b31a43a689cf11ce323c3ba8ca30c5907062c18b60812302440e0424d80d60b74125824c94172a3c2b683fa941310fc503c8e1086528162c18628940711ac2e042db866e030c16d4a018cd213ba132c7e104c927fe3f4845b04a21b941bf49fd8c520a2a4fdcc9f18ca2754645483f994620fc21448cd992e2de408b8ba512ca21345ba8b8b0e7e314c5d08c6906ce273c61d874b00d3313c034462d919a20b22e0c2e505c208fc2e042f397420d9a171ca7b151e15b4316408d85e60234171458f8d46163a4fcc775118a20be417882c93cf0edc1dc82449063116c4f3463f991a327c418863f1969105620a85b502fa27de0fd815a93bf18cc31886b513bd118e0cd89a285070a0c23148a391fa167c42386d88b5f108c2d7840b01f60a7a450c8a31142242a4fac4e7099d27ce193890893df1bfc38049b991fe0a3c4bb496f9702189c5c1422391e61ac411187b18f620942187c9ef12de0c3a2aec7f909d61572200c401070d1ade1c786b7084626e249bc0c3135920e647b80c31071199e333890a8c2b185449b49f181e61482280c2a10a0127be3f7830c93db0af4204493789d224da4f5c0dd01b60562187c7ef061d22ee06788ba8747215412282f799560bdc656405380a60e8a45dc0cd02b113366558cad10aa22ec08d4347899a0d1a4f4c6b503d506ce0d989da93cf208c24c837693b30a142254819853220624e5c7e91039184e4e582508c231844309881c885b) (ReplayFast.packedGroup 6 0x1d2a078c8f110ae2c0c47b84ef0bfa285447a8b6b10ce02d45b28b79022e002c3918b99142e0ff41f98c471a6e330447e88ff1162358468a88f316aa181444d8b5f0d5e2dd446c88fb1a0a0d6417981090f56245438d8c3318a6145461d85f90e7a313c3a58a11116e0eb432686f70e9e283c47382b50c0232346528cb91202231468f877d105a34bc6938d291146202c3fc865701e10eb642b8b0309de17f450a83f306b2188a1a8c2e3060f0a2c32f88f285970d4416541d191e20fb447a83f311f623dc09583d906fa0d4c0848271057a20e4161856d151e29ec479865f188e34dc42b8b6b192e18fc1d640e7973223d45b58b0310ce02d45b28b79022e285c4798b5516be2364179891500161c8c1fe8c4718a61cf45ba8c330bf21d2c61d8515198223fc6b08783053214440e882b51902283c07580e7151d0b6e42b8b0311ea23cc32f88f71a6e260413088ff1ac21e0c14c82db132e101c28a83068c472e6447a8b6b1606219c05a8b6516f2045c50b88f316aa2d7c46c82f3122a002c39183fd188e314c39e8b75186617e43a58c3b0a2a33040e8851119020ad41428a0f14a629ec1c040699866145461d8c690e9601a2288cc971866192431189650ea10c1e4338b21142a23d45b580b516ca2de408b800b0e462e6450b83fd188e1d2428882f3122a314c634874b192e330447b8b55056a30f46278a11116e328c3a9870d0c922404398843f060e1ccc21946499866188c30088b70c7e328c38689d48737058444f839a8c63311c5b588f51866222230ac3530fed17de24585f70c951806623851513dd155e62385150e92314c634874b0e9a239c2ab45f7820a0fda2d7c31b06620c422cac6e9072d056649c815881cf0e0453d812301ce25ca28bcb5f11b112b630b86ae88bf06b41e1442991fe18144af441d850a0c84200c33701660c421fbc45f035e145c12843e98c9e098405c80bb0df90df6137835507850ad65b589d111e90a7e3f482b4844309844aa41cd87d20df20dac8fb07b20d4c47883cb025e07340da819d044223ec0ce835307b223cc1e582710f9e0a7c2d785f6844323dc46a84ac836b23ec1a983d911e20fb41e583f307de23d41fb840111fa22d437b88f711f60d4c1ec88f309ae1fa438d826f04e20af441c85af0c0606d44e28221114616541c486150481100664b88f107e614546238b0310ce02d447d835307b22d545b18857039a29ec1c085fd142a2d7c5bd852900161c8c47988d9088e0ff43a483f717320bcc48a8c5318d21d2c47b88f50cbe2dac1f683cb1a6e3414130826f04e230cc15e8c3b1072313c5478407142215b431488b70516328c37f87530e1a1c041f3863f087a33041d6cd05118a345468f877d04c230cc64b8b9911f62d5458188fd11c234241d38d1b0c3e106c1d6841d140217a469587cd1a4e34a442383b9099a1c1c58c835087ef073447888fb06a60f641e583ef07e60fb447e871b0fd223ec1a983d911e6135c35188f50bfe251c32986550bde082624484990c25073647d83d906a623c41e58209033a07341fb8271053d0fde47888fb06a60f64479820912d60f2c1f883e50fae02221d9c4ab0fa1082647883f307da23f410486f711f60f641a983cb0e3623cc1f788f5116a0ecc47883f311f60d4c1ec88f307da23f410488f5116a1bdc1e5871b07de088a1d9c123041a1fe427589db0c8a1ef43b58a30844723d42ff84eb0d7e276c2f7864884130a5447883b3039a0ecc47d835307b223cc4b588f107960fc41f287d70111073647b820b0245022621d819d025e0f641a9826f04e228ac0d687cf07ee1f540d38089058e073418d80d304450736188832f041224240be822303f6221c06881cd04510ece47d835307b223c41e5812f076623c447d835307b20f2c69b808c876723dc0918167032200fc17bc26f0585023647d835311e61f5c47a871b07da23f41f883e5025e0fbc1378271145602345cb81f3017a0af40f681a312da083410287cb085e24241d08a12811b330447d83d9025e0f941f88a2b05ca325c1f98515188e2c0c43380b506a62d545b1885716322c8450a8b5f16f614a447988d9088e0984619884d18a631a41798c3b189e284445b8ca319722404682800b0e460ff43a4874b0e9a239c13787d711ea197c5b5871b07da23f41f786bf0f520bdc43d88b10b020e844ed86130496000c21488fb145609bc1f883e5025e0f641a9817702ca05e420081ad0faa0234188824506360ecc0be44298c02283c2148c8108320bfc1c380fb0fa9100647d80fb080226f217bc8fb06a60f645aa8b5f198223cc47a865f16d6345447e8d051ac607444668c811a4e34a420c853f108e0e1c20a80fb085e1f5417b460181d62a3c51b80db01ba05822cac8f30ca618042ca86308813066430684089493292447949f9941a27e22d7c89b0b5d25ae211889b12a120fe47980db12d51f2638d83c28bef23cc26b87e911f61f5c35185070c5e115c3448101144e0e1a0c7c3a3031e1f222abc625107d113e0b28167089d139628486b50cb10bde1d082fe85cb32ac656885505ee0b940fd80730fbd0b0e47b82bd05850d9e272855680930f7c02443258c7617dc1b3404980920c92529c8f7024604dc2b8820d05861c6c0cc8036812b09bc04a81ac94a3116c3d984a708c1293e47b88ef0959))) (q (ReplayFast.packedGroup 6 0x2e5c31888d9141e128c075800d001e00fc02c8a8e87bb23cc5aa8631115a0bcc31d8b970c52128c5b543258a320c92136c17702f60e8c4fc421391e204bc1ec88cd11fa257446b89a51192231c49c894711e6292426b86330c5e116c26b87e90a0e122434489cd092e15a42b5815d0dde1b942c3817f0da6084c1ee884f04da1c9c104485396da214a131c2631a4d251e46b89a501b2134c055850703052436478812f07b2233447e895d11ae269446488c70f0622bc48283c9121a13563c188af0dee0fbc1ec812f120a1f2447984d50c660a0c4ed49438ff213843de491982021f6a173c78311fa22bc48287c90dee1fe44e282e708ba27d4479490d934a235c3fc83d911e204bc3c188cd11fa22bc48283c907de23c409783d90f06233447e895d0dee0b9c1ac87c90ec2292422d490586b20d4c35742e791fa1bdc45786af0686173c1a981470f920b9a46bc89b11e5016611781ad00b108d611a8786919b0d2c1f683c88c0330cc300418d8e261c44504418596562cb4478818d0309228e3ea8321050a0c32444c46b1179015e0bd80570b11221e47b88ef0972258a431c46b0f26260a22ac6f70ff21d5a1f0c3e108a91cce1af87328c9b125432648618fd2127428d483d951e17b21c3c141078901960328386901320f4136459188ba164231cc5990c710b6608982d880cf019c0b546178d7e185c404482989f61d32149c7d506190516102882880c3018447d895d028a04fc149406180c2141c3f588f280c309a403044599136116241fc86303d9202e2cc8a4480cf019c0b844c791fe183444d84c68d231aa434848098d522462374c14107991a463748690830b06141224451842a11423dcc8ff0c1a243211ec8e113f632d211dc23d04751e9e25d8d2a878f04bc1e3473384f2242a380c1430a89182630489048dff050c4ae4657828a195a37ec85714291ab669b861e847b08f41274697886a242231ac12f0c69182e350860b0d211a365af859d91ae0bca2c9c59d0b251a1e51d8d2686770cec4db4657827e08ba18ac3330629193630686a10c4519263b588608c632d545af8a3f11e50e4e68a83931a2d049e4008126898f131c4da84688c471a444ca86968bf3290447945c79716111a2dacd29037620243b589da8b2b21344ee4379918a314c1bc451198a6101a0d4c1a90481023e047878689df12642b3851e880f325c03443978a1a0e5a18dc7a711e9014e35f8052856b28ac3ea890904470c6c1978310811b02341ec88fa811b23ec20388f112960ad41a987c9078634dc47988f107e60fbc07382b5036a0a8c1f688fd04460232203c2b506a623cc47a83ef01ce23c41f683f312961f2426b88fd0bfe1a8c4a386550fd2194c2f7820884471ee437b822285ef167c1fb42b585ee0fbc07388f107e6252c20382b511f623fc2038783192e1e243c5829911e20fb447e82f711e6226c47a83ef01ce185c68284ef0d3e19e4346851111ea0fbc07388ff0c2e23cc44d88f107da23f417b840705321e2c3c48783192e3414277869f0cf2198c341868d0d16252c1ec83f3017a165441f89328b2b23d430b88fd10f6116c46388c9053222c41f783a114a2184c18587f505720efc407857b0b421644325810112862172288c39709ae1fa440785c70c66258424b42b591f623d4479865f16d62c0c43380b516aa2d8c5bc8b8f00161cb46198737188e14543a48b97142e21346298c690e9623fc3c182991982226c69b8d6110ae0f640e885fd142a2d7c46c82f31876144450782b48adf2d7c31844ef87da23f447988ff100611742ca88f511e6197c5b58b0310ce02d45aa8b6316f22e3c005872d18661cdc1f98c470a2a1d2442b88ff1136252c30b83ed11fa22c41ec81d10bfa28545af88d9088e21346298c690e9634dc68a8d6107de1afc43d88f30f520f641ac87c90b020e84277440791ea23fc1f780e70c2e23c41f688fd07e622c4479889b0d5e0d644a588fb07b21f2420383470a0a1172277c3d9198207cc2478073003232041d186250e9a328c4738cb91202231468f877d105a34bc694880913b5101e47a88ff1162185c479889b098e19ec343867510f6198c22d86130ace135c3f489c885ef23d447988ff11360fbc073861711e20fb44a583df11fa22c4130877f0d3e232446388fb11fa23cc1f4850714921a8c26b86ad0cb215ac2dd86ef146507460758381151e29ec41f897081cf23c41f680e6803300640e840e781ce23ea078c9af0b99039e0788d63173223c442b8b0301ce15bc2fe8a1511ea2dac43380b516ca2de408b8a1711e62d545af88d905e62454005872307fa0fcc6238c530e7a06d415183f107ca34dc5ba88f702560d4c1ec8109198226041be827105b630cc15e85150bf230ec2168839131a102c3a58c4f080e32042da8a11056a189464589e30c0232943a78cb914790b6e13882f683a3005c00d87de81e3039c47d81b50f06325c6608b9911e2215c581856f0bfa285447a8b6b10ce02d45b28b79022e285c4798b5516be2364179891500161c8c1fe83f3188e314c39e8b7511ee04ac4c0835307b230cc084837d0a2a17e461d827105860af43a58c4f1072284420388b7056a328c30087530e1a240421f81d081cf23ec07888f11606215c27785fd142a23dc095895d1a6e039c47b812b12ba2c6416d43ad98d2) (q (ReplayFast.packedGroup 6 0x114e21b845289eb10dc27a41058c960414245490d82822572064c0bd01921faa19fc0c3067d242633687aa90c31fac35884d713262182483c65f115a23d400189870489236627187c50f79235e3d487cb0b02184a461c8f102e6248c0ba4517832e0a964798b550a2d07de0fb82a4917323cc44d84d70c65225e47c832105f1217616f83ef079121460cf89bc896712cc22d482d91ea2dac32f89aa89e323fc14788ff057a13c23e0c27104de06b408681628f6306b425747a78e3615ca3c2c3d911991de61f283f112110cc6198831706211d4e3b584608da31d1c1e483ef0da113de13484f682c708bc33689bc81ff05dc07f81628537322c652875311ce1dd414d882c8beb17d425f418b83c6258c106818b11e902a645780a9133e1a623b9ca110ef21dcc62d43f98b8a0fe23a5c57704c51d1e1f683610791002642880088a5b1e2c296474389961962004c7fb00111bae47883ed0dd51c9e26582408bc7178c3a3469784961bdc496442b88561a5a385c0ff02ee2472354c7190f81134e28384d30fd215942e4c49d0d52149a1ddc35311f509d63fe827509010e1635a86a303c90d3e1a78b2b016a219c581894d165904c647881310b910dfe1c288fa864b0c9447941e783ce0dfa123c3bb048d1646050859080b3195c02c44d58776135212cc0ad04b11a4634888f68e130f6447d43fb87f623c2024c26100911b3636688f88de31ec447f429f853e23e21bcc70906f111a647f86ab136611a227fc4ff11fd0d8e0fe83628c47188c47b40e787de039a093c789024d142e3c2850a8ccb1e144fa45858fde1bc2054c66511fd028e05180a911fe22bc2c241858036005c0c246f591ee183435186228da70f641e44431888210c40be447b88d624b21bac37508f517c620a85f08c930d543d5460b91ee1254305464584e212e231dc3530591157e3b584be89c30364270438593ce0e1412244e18b760944270855e8aaf155c4794629835a184647c832100fa0aba2f1c9850e85155e2688660804705cc011816a8a530f5c1a983ca895b23fc45884ac8a4b23fc14a8a208a4323d442e85ff06351446652875311ce1dd438781cd0e22187c14dcd2f1a3e231448080158a7632e2008c01500220a6c21d82dc87170e2c292851f058e1fbc15744d5848e0bca23bca0106f21c2c3d385e8880f22e4479440382260b121fdc17707f5036e06d80dd02b50fee083817287ef23ec1ec82b7856e23ea1eec10108c90f4e0898574878f0fcc1e3438f82e2044c2c488f50d7e191202bc8f1025e0fcc02b438d87da1bd21bccd151a16346c3e68d31071d0d8e19583e086b70f644f242e78d6a07cc28e42e591f2230c158411796be206c5bd8116859b142418540678956019a123c3810e2a2c8450a8b6107f61844479411191fa091c1b18110856b091c44b423b9a5e063630f818c842704bc1ec837c83a304bc1f283d3078906fe697884d06f2347a079c3e5078900ae01588fa8113311c48a851080d71dac483402b91ae23c409789a507b223341098d6106a621f443b887f0792141c07988f111ae084c6b08d0510fe0f640978353079206d41f883e5130230cc1e5887706fa23344ae8d37134a00ac1ec812f06a60f241f7895d119a23f44d288c9118e1354173402b811200ac5b588f5092e213447888571606219c58c8b21142a02d45b2800b0e4614a41f883e5025e28ac1ec82e5052a325c1f7827106a61f2447e8cc101f624740bc816506b626f44798b5507ba07445cb84030cbe2d7c507855719021afc43d8581074206fc4ed402b87ba269404488f507b204bc1a983c907de1f2443b887d119a23f401586490742167c35f83f680570a5409783d906fa1f541118353079606b44d2808911ea28ac11c83c907e20f944ae87c910fe260446688fd05fe0b342d982c7056a100c015806b0476093215ac1a30d8a0ad40be809b03f61afc23b840702b503ce49c81b504721fa41f7835307b203cc26b88f281e7148428e8a2f01e60e342f189a685ef0bdc128440788b6012a0dfc24b037d022614a83d9025e0d4c1e483f107ca0f6404483c287bb0a54044866311e9084e68282128653040c18d426d850a25c212cc0af09322702109c8f1025e0f6446688fd11ae269446488c7042609646938d290d0e210c136876b094e0ca449c83d911e204bc48e817f093212fa136c8df03762464314425991e204bc4ae8515188e215c581886716322c8450a80b516ca002c391821307b224341f48c3306fa125c2948749109a314c63488cd1a2a330469b840707b22434478812f04260fa464b88cd1a2a23f446b8cc11a6e269442b8b0310ce2c645908a150e9609b412c88550e9a239c3ba882d1a5e347c46289011972328c3128c8106420a144b88a8f01d6283c31882f3172e07cc05e848f12722924499864913fd09b6109890d192e23c409783d9119a34546608d3710ae2c0c4338b1916422854136862519020c841428971151e03ac50783dd017a2e5c31882f287bb0c841428971151e03ac50788f1025e0f6446688fd06fa215c581886716322c8450a82ff095e24cc1388649127224743c3800507b909b64788ca30ea6239c1368939123918a60bd891c8a530ff440d811716f62d545af449791e204bc5818867016a215c58c8b21142a2d944798b5516be2dec2948a17088e) (ReplayFast.packedGroup 6 0x1e2425485030d511a463c4888510fe1e2c47b84950d2114660d186c8860f1464183449191e61ac426b87e3092218ba303cc47189e181a37dc3ef07da11f2365c34b08ea173e0a385ce8c1f1234485884f0ec110e63e7843888ef0fbc32e88f0860f0c1c42942b7852a01d211ac2950c1e1f3c316412991f603ec09482b7046a2472175c8fb1a0a34241d3861f083611dc0e6405d91f20bac02e46c98ef21b1644783c88d670cdc17f46778de61b42155c3f10555058e33b802a826704cc0b1426d864209b2227c1270481022e09788f506a6084c1e4822f0f2e113a03dc07b01160a440ca88e88d170ccc17f46858046144c25a467d992e1efa229c29508a519761ec812f0791190e4f688fe8c7b23d42ff86bf0f5118c642b88f08c3709540d6433d91fe0a5436f428d87da1d5a009c013001a0a3419e43478c360d1a316c26f035a1f5403e81a68bbb22d43ee45cb8fd201aa2bdc91f086506e60dc857a815f23c4097871b04d2116c23080af094e0942057c8fb0e3609a405787b30cb90ace211841909fd0ac615982b10fde08e43a245b3825e1d1a1d9c12f12b505d613083cc82e723c40ba83b302e5156633687f6803b098437d4017803a005c47c831d05f114f60718956881712e44e942a385461e0c205423b918a08ea297c8f90a5e06d21e3c3c711f514be11c85b28a2f04bc22683d911f51416310871c89eb108c36544dd822e285a245c7c5128511ee3f7882684ef12ac13b8480840f081c4b34107820e23c2213c32105250f7639e873f11ba314a1a0c341151e03ac4928a0f07b90dee5aa811686830b3c1ee8a0f070229ec15280b31359090e3fe8295080500461a08099048600421b9c3810b950a9613782710549036e1b9837b123900c6426874918a613ec316401f917a23e400f879301b600c2212c42511e5007e00f801b111223e20adc4cb091100c601882af0f0e03540ad44258eda23d2201c1ad08dd0a9615e8a390f2e0a921ffcb2114290d9e287836704810fae50b84470a2e2e5a1eec8f316aa18c4179882d032e2e5a1e0c07d0d890d361a688ea87330c442d789f2831f0bd40fd818e872b23fc21b834d08210dde5bc8b8e85f7311c28a82fa869323fc14484dc858b109c21240538dde014a0f3c28508f5078626b852683bf14ec47c41db8b7603e20ebc2690f85072e1f9825d0c6907161ac8113072a1b520d4c5e709dd069627a88fe82d7008c47d4165882a10ec3554107820e05dc4614161865e0d220acc02311f504f62538752821b011c0bd815a815302a447f40f98d4625c2064c3eb04d20f02026c6bf0ab100f625583ef02d500ce5aa8324805f10541ff402587c60092016c9870c8622b2011c02306aa0d5c477402580e61e4c235804702c1008e084810d03c2077c01186850d161a0c282802511aa03ec364811304ae0f6433383c9073223c43c6803d080600b447a4025804619e434280bd02120c2438d81e103be144c0eb840b1332108c47988f914921fa426b87a50fb2115c317825102020134012402d8916192c22e863d0481009637281e6804702f40848309018a1c6c0f081df0a26075c0178023021204340f081df004a21a446a825701f61b24089802d05be21741e4839911e21e3401e82c5035100be2058999084623cc47c86a301921fa43ec8457035a23cc35184d7139a1fa407d89a90b1e0b7c3eb8a4906ed00b60ef81e10212043401288d5004603ec130871b11e61b24089886904ae1834478878d007a23d4162896d048217bc0d285e2804b042401280fb12e500960f083d903be04240eb815f12e626f447881650791008e0848269017a042418481df0a2623cc3eb86a3133e02f447986a303c2144c0eb80230192135c4e683d902b1008e08688f3017a1a8c08483090fae0c0c38d81e103be076c28981d7132e19642b383dd11aa008c282867d11e20f644d187a30cce235a011c6a30cb215ac2b485670aca1f5c47c86b30bba095c0118031005a00bc05382410c0623b4478402380121a8c01283010fda23c409e810101f200cc36e8465048a008c0e283ef01c6184a09ec6c90f1a04f4089803d11ea25b416285490cb620ac0e5877087bb02f428988f30d46265c32c810906060c243eb810d11f21acc2ee80090e3607840ef81d7130612f4156825705de029c012849d10d223c41208603102223d429e852f0f1a0f74230499f881e0dd421188f90fd2135c22b89bf0d11265e084830306121f5c08688f90d6617740f081df03ae0b1c26583cf13060ab41778257014e0904434802587b203ec01289bc814f200437980a692db23d435f896d0c95260e08480c5035925ce06281ac92e3134432c466787de0f221bac66711fd043608481e103be235447888fd027a23341f6810d06e9259620c845292c3132c28e463d8de618f24aac35f08d11fce3c887f2880726f44d187a30805253668288c483130d7c0c4489d88320a2421d84128f4703ec4d1813d0f451f0e199889c8bbb23e414287c2809b12242ee804c8c1318244794871826e07ac47986b509ae21c24a5c8f9083213ca4a3c2450f0e01140c8492d91ea042c4bf489191f2108c44882ac871b0e3447e4773989e28443b98c5c924723cc5ba876d16d9241e4b789068c9b193447b475786960f2211dcd1f0eee08ea0fcc75703f21d7a48cc7fd0621))))) (q (q (q (ReplayFast.packedGroup 6 0x155c1a687c711de141c35085750711050e47a86050bde28942fb864703c6044c37a4129882a049c47c88010de623dc46686770dae051c22d889d0c79017615e879711e623dc31e871504a1009e09388f9051e1c5c47d835311e21bcc000812f08ee276c374805d11f60f6409388f908320a3c1a98001004e24c43ea80810251009e01386e911f60d4c23b83d9024e200437983cb025e23ec47c80010286142443f88fb08320a3c1a980230ac2162c47a84390ae9050e47b88d5018a0af4168836507a501761c8812f11f6049c47c8419051e0d4c00083210586141c0a188fb07b204bc38588f908320d4c43f805d01021f7c12381290d6a08d44524143814e0fdc0a14391871221fc1c882bd0f2e10921c8c88510f20d4c23b89db0ed6227447a81e311ae23ca1c4c7650ed623ec09388f908321c5c40086f300021b6c053872b0e5e0e2447987090912134412888470e2a104c20a83910dad1c560cc82bd0f2e23dc47a86bf10f51c263518385057a23da014c2c700520e1424446f585a223ba013c6e911f60f6409388f908320a3c1a98001014e0fdc1178027055e0c0c1e546e991f60d4c1ec8271079515d64398879110a15d436b81470f49158635188f28aaf23dc0a08a4e85fb1b0417e41e3841a1afc0f144df93d2155a03bc4df00ee1582373c7cf14311b2e1a9862c8c6718cc31787e70cb11b2637083a082eb0f7c0ba463f992e18fa358c12f11e119ae4eb854d0ab3237462742978cda268a129c25304d219ac199816b09f9094e47982690cd605ac199830b026e1494335816b11f209a440c830f0d46135c44d82970ab2094c12c825e8cd7149409b8269124219ac2a086b511e61ac43358269066613f2358c8f910320c3c26b84890d4f23cc47c84d711361264249825e8cd704dc06380c50ab118c613483f30dd1149647f843b0a49065e0cb85b0879b0d4c1e6462d835a04221e3c359078d111624f848887030e042228b1906e5189647b80c3041e078a179cb5511e625a4179865f16da281230ec6a7140d0f8e1f1839a8c232a3c2b685ec8bfb285442b423f922e1b9c47d41e7894a02a200dc333003608fc0f3430186421fbc18044ed86be13b435545fb940a215a279c8f9050a13ca2b7c8f511e62d5432f856e8bef23d44c8893c8bcb110c40d45d186e628122d9cb750b8d16b64e588f881d703ac2228b1913bd165e0e0863082f31c840bc41858856110c39180e70309164621584430e46206c0c24189831223fa07bc0f711ed04ee082813a8a9b31ac312453d98d622da291cc69116d0f7648a83dc8a1b245462a44dd909a0f72248c84d18a9111e5c6844685e72e34179434f869e2d92005c34f001502d605a8b62888702d45b2442b816a002a205c71f0c390e3638f8b6087030e042fe436d87021c52075c0eb0bf90b96142862c85630b9415842478256251a019c24700650d9609787c086bb0d643654347801a102a192c2470649027e04f88f685ef226c44842dd85122592168c35d10a109de1f7827684eb1e2c1a3424b87de09d20f4c0ad0a79027e286809e8287184411740a196320d3c16780a1172e19ac50b876d028507963c888da82f31c8c0bc41af86b211741c64185942e19aa0bcc4dd0cd5050e5b2881a820b03ac38a40e791ea2dac32f8376805b25bc0c285fb005902962ff80a50b86165c2c840a180162d94391404b809623f447885e50b65012e47d8143053221fc07385070096203c129849111e20284515812f07760f241f883c304de24e448e88bb02f2088c28c87cf057a23cc22188f481430e5c479404b81ce079447a89b10bf2079447a80e71362220c44288790d7e0a643c1887f0286012c283811f035e0b42025c8f50d7e168423c809b04ae02844788709077604bc15b81050e8e0f0c1e487c90cce1b442fb854d035a0f940468a510742092c3b580b90472161448c82dd0446012c19389f70855079607388791106221443f89b101ee23c40cb8187035f04dc479850709ae1a8c47d862f07b20d4c23b88f1023a1d1c0d787e9100e060a07bc8f30dea135c3518a1e81cf23dc478812b01ce095c43c8883110a26c414c80f705ee1c6c138826f04d2098416d88d5110e0af447a81e903ca1fa4479820d0d6a135c21781250c5e122422d883111f6047424c885d09f217dc4ed89650ba10bde478870911ee04ac1e180f786a623ea073c0f7101e21e444289b10f12039c17b88f7026e094c10688f111e6140c26b836504de0af417381ea86cb22a447d42f791ee148c1b0810911f5039e47b813701ee203c0a18879110622143c480e711ee04dc407825309ee03142dc85ad07b223ea073c49101ce0dac202836d11e623bc26b850305ce0792073c8fd11ee04dc47a82530cce039c106899111e604541e1812311ee1c6c13781b3057a16ec0f487e910e1039e47b813711fa199c47a86b10e36098416d81b30fd2124c28183650792039c11c85cb05ed1ac647b81370785148e47b81370e36098416d87e9092628a447984d7024a148a173c7e909260b9a07bc80f110a26c407b469191e6135c20340f791ee065c12988f10eb620dc35a80c511e616e426b862f020203dc46a83cb09230f6447d4143925222144d8878b0f12203c3488143092204dc43482da89231fa4281849082871ac40a1870907860d4c47d46b1901e) (q (ReplayFast.packedGroup 6 0x2db447a85510a6615b44ca86bb0d8634dc660820d0d4612ac00b867b0d062e5c2c88a1710ae04bc238895d11fa345462384a7095214543a480150d46135c3f480250b92127c015808b11fd005647c8c83050a25dc02484fb118e358400a88f9050a25dc097895d08e223f435180fd021a04bc47c8049050a14ec641895d0a2a311c10986711a6e00cc1908363186625e44eb874f00820b1c1e782f905da0ba43c9816d0b12042c3bc842705ca03a40fd80a0808312746b088f9050a25dc29d812f08e2345447e8cc10d46149c3f28d0511ce20bc46289011972328c64b84c30b361bdc020845d0e36183c44a81430f1e1aba086c4d90cb208d407c87ef0fca0f3c22e879302da119c089846d098a090437082510de6183c42084da802b2c0c4ef81c116ea005453d80f909aa17cc0c38a4b187a181c4eb8d050535005609788f900923584142853b1906257428a8c4711fa084c1ec88571a6e33040c48321186625e44eb874f01ca1c6c5aa82f3140a30ec3b98c8b194a0054480843f086626ec47086010cfa0a2c5c08b8310ca073c337827b106903961498357079502860d58228808323e4142846f10660b04065880480670f5c1f440258fd2051a00bcb190016154c5478105164217f41a787230d7e17945b688f50a6615b44ca86bb0d8634dc660820d0d4612ac358847111fa345407288f91906215c0208b0313be07045ba8049014229ec07c82e30066111c1fe83dd09f6061c0d48553151e041435f8b19164217f42f28b6d10ae010458189df03822dd405082e3088e14cc35189950cb20b1c11a88f50d620834255847111fa039447c80491ac20f64338828512ee345469b831d002e0bdc40f8233079e107c210805702f6043402382e902da162444f84670952044c1f883e50ef211f40f78024835330cc61d850d0cd606a44868c470a2a313c5088280835300cc6198c3b172e17cc4e78280830f349c694868711be210c0d440a19632154c54780411606277c10686bf11ea1ac425589950a6611c447e80e511f20a140828b210bfa17945b685750a2a06240508571030e084c32240a18d62320c62380a10e9213ec47c853b172e285c619897913ae1d3c25380491ac2215c47e8d37198212ac156871b16aa0b445028c3b0ee6322c6528015120210fc11f89bb11c2180433e828b17022e0c43281cf0cde09ec4e342ad91f201246b0854503a20fc417740d5876206ec00c804501a90a066b08c8311f2322c682851084f705ec1fa418987b20fa2024c35308b203ba020c20d0d7e23d435884ab0ce22654299847111fa039447c828512ee154435d86c30d460ab42f78553132a14cc35f88f50d620834255847111fa0394156867111f20a146418d151632002c5478105164217f41a787230bca154435d86c31a6e330428a818911f20c84142808107b225dc35886a3046e1cc402080490c460a0413d85db0ba617642bf8255099619b42e486b70c5e11dc3f2880906bd062661987370aea311c3a484fb0bce2e5c50b88f906420a1428a8d6112ee14ec64186b10d4612ac62384a712f2275c3a7818909961fcc2e48c970fda328c07e8cb9120210fc3ba818d0ac234ba2f7c4d90cb208d43f782c7079e0be43c9805702da0624085802312261ec22f3c571030e01e40c981ac8ac3253468f41898c46176c2d1809f08ba1934370857f0de61da43b38561031115fe2d1809f093a117432686e10de615844ed852707ea15de3c983ce8aeb0fcc133868b0d021f522b0c7ed0fca183c11284ec85df23e4142853b1a6e3304190857108de20cc5cb832f017202ec0658a170cda12f41e58b5505820f545af81d316ea0bba156c8f9050a25dc1a981970832227422c895d0002066c32684cb046a0c0421388330462032c15640e58d621a8c26b87e90b9219640a380e5093e0f6404588ff0aae226c49c881701ed022e1ec88f5052a0d4c0ce80ef12d609c4045839a8aaf23fc40784c68a9b12744b0860a8a0306b42a240fd9a4e34a434380fd1086179a22cc7cf11391146142850088731e2c26343af88ba1a7a1a6cb5514090a6e47c8c83053503f6131853109a215e42e440ef86a603f2076c0ef01da051a177cc97190630cc26e84fb0e9a311c4bc89d7194632e4480843f047e238433e8a11189e30ec4b48b97004623ea06fc8ff086e0d8436f40d591f2035406f84bc83fb227c36e40df93ee07f406f4025988e02841678b03192e2e5c47c853b1906215c58c88fb1a0a12f4012842116aa1f6c17782e901be074c5af8287075e07ec491874914f625a427d837314961d3450289d70516328c61e8607197219f41a644258d821ae445043f7852a0c4a1e9c08706250ce619c804b11250e4653d856d02750e262bb88df0afe098a13fc9d704fe15321b2cb7505e508ee651874f1972239c480823a869b10f41f3823a85a32e5c4788857059e070449182f28587114447a428f88b223e2123c3d90e1508d6351874283c3039c5ab8116828f1a8c0f041438d4221a430482408003000447e88f107da0d8432e412985be233202ec5130619009e479860d0d210006479812711f20a3c47d83530832000438b86f308ee276c3b5876511e21ba402e8413082a0f6409780270252050c47d8353025e0f6423b80010ed61d94374805d024e23e41478419082604a440086f3033a) (ReplayFast.packedGroup 6 0x38647d8153160623f425381db14f6215c58c856d002a11b447f860d025e34dc28a8d611a2a0bdc62380e111ea21ec31e88b104a204cc0b58b9702b60f6425488fd0a6a02fc06082350cda117423b87c90365056e5478d05035504ce23688f905ee03846608c830a2a311c53d836d10ae2c645908a150886054c5818373038221d4005872316d62dd414083fd0e9213ec47a865f11fa129c0ed82851a6e358468a844b186625e44eb815b0d46005423688ff0c1a23e414282f701c2112c6608a7b06da215c58c8b21142a110c0a98b0306e6070443a800b0e462dac5ba828107fa23f431e84a710f6094447a88b103b612a40978d371ac2345429a854b066e08d432c831b08f213f422e862b0226168438d81b3095a00f4252820f1a0a04ca0adc2e3124e30ec6278a111a0a0a6a099cb970add038647c86a308da0bdc6238a7b10ae2c640a98b0311fa129c0ed856d1a6e14546b08d15026605ac5cb815b04260f6414284ab0a6a02fc06080e10d261964336810b079605b4181857682b72a3c68281aa826723e423682f7188e29ec58c8153160623f425381db0ada0a1469b85151982112c61981cf1906145447c86a308da0bdc6238b19001629ec1b6885716422854221872302a62c0c1b981c110ea0a142258c330e6e1d2427d8cc1042623f425381db1a6e358468a833709fa0c4413887ef040614d432c82c702b60d1c0994203972e285c4bc89d716aa160c1798c3b189e2844682829a839f320c005836d10ae2c8450a84430e460dcc0e088750e6e1d2427d8a0b050225e44eb8a8f1ac234545aa83251876313c5088d05053506ae641836d164228542218373038221d40058723142e0ff43a484fb09aa292c4eb8cc1053628446278c3d16aa0c1a099c4b9021604ca0adc5350cb2147c163849f068e01620a9c857163229ec1b68b21142a23f425381db095215b400a846d11fe183447c82851a6e14546b0853b1906345447d8cc105ee311c0a988f510f618f4052825102b6325c0d5816b172e06143a484fb0e9a073c1b68b21142a110c0738a1712f2292c61989fd063a09840e089351079073e4eb8ca31972240421f882f1a0a23120d5c8fd11f211b447f8285002a1834254815311ea029431e84a710f609440ad8c9714f60db442b8b191642285422180e716d623ec17b8c471982002c39181db0ada34dc28a8d610a76320c68a84c508962a3c61985ed055a1cdc5ba8749050213ec4bc89d70e9e328c65c8901087e20bc68288c482b7130c0d584a508ba28b20a9c01511f21a8c23688ff094e23ec17b8c4704262c640058a7b06da215c5908a1508861c8c4c4856d025e14546b08c8302a605ac3428b9702b60a1435184ab0a6a038434984d90cb2042c3f7857702d9056e54785ed055a21d450b83fd0e9213ec53d836d088621d450b85c3188e330447e81db10ae23e469b85151906345468281cf14f60db42218875142e311c47e88fb07b2330424e81db10ae0a1469b85150a761a8c3d5831d04c20c4c3e9815b1a0a34541ae8c970e9a239c41788c5120232e465189d7149600b45aa858282b705640ad87b2839f30cc4bc89d7053628446278c3b005a2d542c14153802a23e423688fd094e23ec17b8c47042612a458c800b14f60db442b8b21142a110c39181db131215b41428d370a2a14ec6418d15095613142258a8f186617b415688750e6e1d2427d8d050d4623fc30688f9089630cc6238cc1093a215c004812f0a2a358464181cf10ae082c5aa8583050225e44eb874f11ce20bc46289011972328c64b84c3046605440a98645051d073e5cb869506d2285c46385c30bb625e44eb874f0536239c508882f189e231461d8901014232e46518c970dee130c0d584a50aba11740e785dd095a15a4101860e82b71b24392815a8a4f1b842c68240898b14d419b84c509b11446463869489b70ccc26d450d91ea22c446b44ed91fe15ac2b484ec89b709a427e41bf80161cb439b874909f61d344738a7b09de0dcc29881c10eea2dd40c685c7037d076e6938d2903b614c20b8c4ab022605c218ac3210faa09a418a432991ea17fc194446d88da23d42ff88f9051223f400a88fb1312129c31e812f06a6136c47d8353002a11b447a85ff025e129c47e863d131210543e582f708ee1ecc38d80ee89b714fc43d82f708ee1ecc38d80ee8653195419480f8898b1fbc188446d88da23ea23ec58305e511b647c812f0091076e422884703b5111e68a88fd0b6e0a1c2d34425964217f21fac19d035a03ba1edc5cf0da10d9647a88b50f95056606c81da82a705640a88153051e00d425c434d8cba11dc47e845d0b9e1bea17bc12f12b90bbe1f783f30ec10b96494824081432db405042ad90ae0702149ca8f01d6254c08285e5028e215a018c5e50b22285c018428f841605640f64281828e197c2e341478382051a00ac0150bfe183447a8199131e23ea13fc2690c7509ee5ba802c846705b40b781130df503c647c87e9047203c41ed4229949220c20fdc239046e178a0f7ca110a79073e3f287670e8106ae26186e0835323e43c1828e831309a4164414796da2dd41a68446821b292c13f402d92d200b4179404198760102074c42509f102860e0836481170fcc31a4015802a23ea020c50d0cd5005e14285e6802b154c54781050d7e2c6459085fd0bca))) (q (ReplayFast.packedGroup 6 0x16c30685070d461a5447e889b0fd20e5c093852d01ee090202dc8f90f7e0124470817080a31a8c015404f88820aaa003c8fb000e358402d80110d462e5c02785070b161afc58c8071096a23e46418a7b06da10ac59086fd0886231c47e8cc10ba6014417b8515188e34dc29d865f1866345464b8d0505aa2d545af4063850a0fcc1348267067604fc2a2404f800e358402d8b97160623e429d8c9719060bdc28a8c3314f60db4215838108861c8c25b8c470e9213ec3a68d3710ae013c58c837280bf159c2af405182b2141c35181870712033a027c8f90a76320c66081c110ea285c4bc89d7194632e4480843f086623843df8a11189e30ec5aa847c800f23ec00885070d46001c2c586bf10fe12d417b860300021252003c05b11f210641a988fd0022141c14288b1002a1834351812f07b209fc23b87c901de1974024827107e2162c0ac86bf0012231c43d850d0b022944001849908ae159c4ed87f50fde196425f838b079e05fc0fd886305e2080402785d70a420144325854f00c6087c089881500be1ccc0b68007043901c646482fc80b7141c3f580110d4600ac3b6401191fe016c0668a7b06da004454783910dfa110c5cb805b16aa05e408b8a17186613740ac88ff052a037c21183610fae06946608d37025e1d1c2b980c905be1c6c1528c47149630ec28a83ad189e0974508826b120210fc11480e080b7016c47a88fd11f6056447f82950d460d4c4c789b90fae25443e788f908460b2426b87e91492116c09783d908ee1f24104405b91fe016c4c088fa80b723ec0088507025e197c53d8a8f07221bf447f8cc1172e016c06a80ee80b70db421584430e4630cc25b88ff12ba145462387491a6e15b45478d63192e2c0c42b821301de254c1c6827110ea016c50b8b6b13fa2d544bc8a0518760eb43b9828b04ba07f2008c8ff052a0cdc00881a5010a141c038408591ea06f415a86e680e3004447f8295066e23ec06f842311fe0d8421b84090d460d2447c84d70fd627343f485f913e2060c0808005134204bc1ec808f02b9004619b88ff052a01c40cc85ff0fae25fc49688f506d60d4c4a08011013210ec4608693038609342068311010a093c1538087058901c647f8071130223ea038c50700e2035447d88ff135a030405f85b907960f6206ac8fb0fd623e429d8c97190609a46238515172e30cc53d836d08562c6459086fd08861c8c25b874909f61d3447f8cc1131a03541528d37187601046278ca3142232e4480827280e31a8c1408507025e23fc1478d37172e23ec1348c47186629ec1b6842b16060e042218723096e14543a4812f1a2a23f46b18cc10d4601c41ec80e716aa285c5af897913fa0eb461d825d189e28441358901087e038426b87e913e2043c682856e851f03bc47d428191ea23ec038c33711fe0a544c780710f9e0b32038c8ff08760cdc10a82ab013204bc14a835313860f644dc898f067a23e43e7842307a6135c4e68935140e01c40be4011852a09a4008833a83fb09ac3008a42821f237c32a81bb11be05ec268810f093e07f20acc50701ae0562135cc9704d509f631981490f4a1bbc3b1427587062472139c43f01c109ae38682451945097664b87510e9a328c29d8c810081096e13585fa848b148c2ac853c84770f7409984fb047508d622d898b04a108ce68a8c9719161c3464f8901118a10cc41788e11a4e34a465a884707721332101cc9719461d444738c81089223e20f4c337121d038e35080ad01c6202a099cc47149604ca023c25b008e09f418e823707ae09ca0e7c2950532131a0d5c56509a219620bac78b099d006e00d824482e33584219415b970607a45c04153858212f2099c51513ad047e1f6834b0cb903fe1a08247031e30ec23140fd91c2180431f40ed8c7e2382070cd630cfa238421940d588860dec1f5408b84ba022a066c3ed06c20332067c69d0d72194436740cd825e05d204dc0ad01c618e200ac5070029020e47f88af12bd00ce097895c802b020c47a803311fa1a8c00a88ff024e12a413a809b00560eba05bc439075d005647d80330fd2262414a88fd010618f400a88f50bfe04bc07684d70d4625741a980ef08ee1c6c3d988d701c617c427c40838066135c47e80150d4602dc01987e901da020c47d40b791fe183444d81270952026c015869b0aae047c317409b8c1a00cc3f484d70b9214ac2ea82e481070a543f484d70d460d4c4c0896b0fae0524097808307ea1974077821300920034297804b00b5020e3f484d301060f643e440338a0e23ec47c80e106422c6447e846d11fe0024253898909521a8c00a860d050a04bc6b084ab05ee0f6410980cb0136183409783d90d46084c06588f905ee311c19088fd050a34dc68a826d151e330400b803305fe088c6828b970d2a0da46198335118e23e429d8c830a2a002c0828857164228542218723096e1d2427d8b55022e285c4bc89d70e9e2d7c1b188e7016e002447c853b0b86033407e80070769033641788c5120232e46518c97098622bc25282c108ba125415980a7117902de58180d513be0a6c2c18a1105e621ba04dc8f510f618f4458825108b6039400286ef0e3609c43d088d705de119c23b8171071e0d64336864b0daa026c24283c10ca202dc0ec85110b0d032e47c8285019e032c06687d5100a03fc07d848308d5) (q (ReplayFast.packedGroup 6 0x10cc47087bf05f630ec4fe810516322c842fe8b5516bd033601788f511fa018c06588f90a76320c6198d370c7a183435f887b0b6e345432f8b6b000e2e5c64b8b191982025415b800b06422a3c623872d020a12dc59087490bfa13ec2218b550e9a039c5af8a1713fa25e461d82fb0f7e09ac21e88e1087e245c68f877d11f623e41448081050e34bc30f841b141228042f48d2b1a36341468440cb814a05d4434844e80c723ec03183df025e0fa4003406391f6032c47c853b192e320c47e863d005e183447a86bf10f616dc003828500ea311c6198b971606219c04a8a8f01d6110c0738a1712f2275c6518cb90cbe2dac215872d096e1d2427d874d1982240421f8321025e22c41ec870b1a6e084c072871b019a23e4190828506a6252c23b8062819b358421988e10f7e0bec61d89fd16aa2d7a065c02f01961a8c01540cb8eda23d2064c675005501be49c89ea805f23ec08f802f11f5011e6238c3b189e320426e804109f6080c28a8a10805f00bc47f83530f5500be47d88ff005e0d4c04c83cb07b100be47d88ff11fa011c47c828911ea1afc31e812f0bfe001c1a983d9005e16ac20a83210f961f243338a5107422464237826f0195011e47a863d025e011c47f806111f60d4c1ec87c90cce17fc35080e308b6294430987fb0936208c42588490bbe175c03740b398760bea04cc8ff0f9e263a023c04711f5025605986b2808f011c0978784811f12ac2384087808a05ec1cd4047808e23ea042cb550d19011e47f804711f20a240978007048e0f641a988fd005e25dc3eb841511ea1afc03a83211296199c3e480638006235a02dc5ff0d7e07fa023c8ff008e23d4097898f0f9e03ba023c04711fe0d4c3d5404791fe04bc023898f0f9e03ba023c12f07b223fc1a9827f0f92145447e8477188e001c5158c330d7e17fc32f82471606219c2158d63172e325c5b5872d096e1d240238a8f01d6110c0738a1712f20eb46608d3707920f941f8808d031e08e43a68b5516be27f461d82fb04d6240421f843311c232d464f8c8b190200bc2e5841511ad011e47f827f188e14545cb8c331606219c215865f16d61cb425b874906a60a544e18007145604bc12383d91ac6325c05983371a6e0f241e583e507e22d540c780b501ce285c4bc83ad0e9a330420082ff0b5e0e64640817d13ee275c48e80d3194603ec07f8094805f23fc144853e805b2d5423e401181d6070458c89de800f001c47d811e800f23ec53d836d000e0984016802f11f2114454783910dfa110c2b6801100b62c642f682ad10ea10ac3918b97142e0ff414285070ede14ec6418d37118e232468a88fd19821a8c64b87ab130208dc6b081ab093a011c0038261005e23e428384510d46004402d8285063a0c4c3fe801511fa1afc05284b50b8a1c041b386f30495011e47a8b6d008e018c682823a80c7349c1c4836f0715016e47d8a7b06da001c130802d005e23e42288a8f07221bf4221856d16060e3443a842b0e462e5c50b83fd12a6215c00a8285063a0c4c3fe855b0a0e00443b7853b190634dc4648d1511fa33043518c971302358468281ab00b6001c130802d005e23e428384510d4606ac14280111a0a26046b08a7b06da2a3c1c886fd088615b4581838d10ea10ac3918b97142e0ff442b831d06261ff43b7853b190634dc46388c9002a345447e8cc1192e22341c4823b1632135202dc0a1030e08ea017c861005d014647e88e704661454508402f805a0144008402d91f6004447e8015000e183428387950d461a542c588f5005a23e429d8c83172e29ec1b68b1916421bf42f28a170b221b0c5b6862302b215b468a8cc1192e061c0178981013e358469b86ff00b6341411d8047151e14e42aa806309b100be003801111fa005430685070d461a542c588f5005a23e429d8c83172e29ec1b68b1916421bf42f28a170b2208345b686b10ada330464b8b0310ae0dcc05083dd09f61d340178133194632e4480843f010a09842284085951e17cc61e808680c71cd4230404786da2c8437e85ed055a09ea017c8f9046e09840238107010a0e7c1e3802e805b1834358850704c21a8c26b889b0fd20e5c0e7886111f622fc34489cd0a5a0f5c39c87290a6e0e6c0d7846102ee05ec0b28333005a170202dc7170e4a1532016c7e909ae1a8c45f89cd13e21cec43182650b99001e47d800716da23d46198cc114f60db45cb8c9700b615b44308b1911f2320c590853b0dfa17942c88a1709ba13ec3a6802d00b6218447c853b192e320c5cb800714f60db458c8b210dfa164461985e5142e137427d874d02b22db447a8cc100c6311c28a897913ae328c65c8901087e23e429d8c970a2a320c4eb8ca31972240469b8c33025e01246b0843311c22d543df8b5f05f62dd461d896902b625bc6828446805b2a3c2f682ad16ea00b461d8041194632e4480843f010f34dc47c8cc1025e01244ae8d6105f615ea042c2850666015c0838a0280b7001c47a8c330022330453d836d172e325c5818857025e0e042f28591142e137469b895d188e14544bc83ad00b6014447c8c830a7601244eb874d1ac2328c65c8901087e10cc47087bf1422313c61d80a116320dca02dc515172e29ec1b683810b2230cc2f28a1709ba311c4bc83ad1a6e23d464b8b1906e6028461d825d189e28441358901087e) (ReplayFast.packedGroup 6 0x20c447e801510ba08d2017c8fb0212001a00dc8fb009223fc47d800700360a5402888fb0036001c01188ff052a088c4e18141008e001c47d88f5003600bc07188ff0046193c14a85ff0282067c0d081ad095e1284196803111fa015c47d83d880af18f43e48958808f1eb42078435082e011c04e851880a323e42b8826f04e213c2024c525000d011e0a2883e806323fc3d380df12b2108c445402f91ea1afc003802311fe0a5411185ff028207cc515802f11fe05042d583d90f9228ac14a89c3033e068412181ad08060e741e6833511fa0fbc046817d027a247446b8383082a0cf2017c7ad125610d410285188037006c43088ff000e23ec01184f7052a1a8c47a85ff028223e41ca841106ea23f400a8415033e06840d68637090e141c26086bf09de289437784808037001c47d814107b2141c01888fb07b2006c38d83ca803723d447d83d911fe001c01184f7008e0fb447e808d04720fbc2b686bf19822d5453d836d016a039c390865f16d61cb4581838116be2dd42e383fd0bfe358c00d88ff09ee0a54208844b082a172c46b401b9902006c47f82950cd224dc2e5826f04e200bc46b401b951e096c493801b0795011e0038141079100c647f88fb004613dc14a86a311ea17fc47c839508220dd43e488fd082a067c0d08667035a130435f84ef11ad006e68288fb04c234dc00d402f882a190a00fc89b1252135c2d6401189a620c2003c00711f6047a003c0070022193c05d80b9121223ea008c507005e2c640058d0511f6011c28a88fd0012311c00f88f90a76320c69b8c331a2a018c0038b97192e0a14190826d01022a3c0828b210bfa0d3c39184b70e9213ec3a68011118e330402488e71ac22d545af8117142e033c65180310cbe1afc16a8d271a521a1c143884300ed00c665c8b6d006224045ba8d271a5210cc1db884511c2241c02887be8023007c47c853b192e320c0238515188e2e5c6198011005e2c640058063000e09b45478105164217f41a78723096e1d2427d874d11f6341469b8d1511fa1a3c5b6881b142e033c6518cb907ce330448080491ac200c411f8d271a5223841db88450f7e241c17d8085187501464b480b2809323e4190828506a610642d8845903360fdc451822d04620aec45e4047803e23e4003828500e90116133828512ba04fc18a401f9a0a141c00f40258d42135c3f48259036d007e00f80110d4200bc30688691136135c3f485c91252096440789be803f0044017860d1632001c03188fd00c2330428a80cb16da311c47d889b1a6e2e5c1428321012a2a3c0828b210bfa17942c88a170e9204bc1ec8213009203946b0871b16aa2d7c5ba801f12d22e045c1815b0cde009200fc8fd1a2a02246938d29108e211400f402589ae1784418401f893a16ec01240119a6e33045818867085604bc6198d1500c6001c5cb8c9711f634141ec895d188e14545aa80b50e4612dc3a4801f005e00440b1802f0022183406680c90d460da200fc8f9190614ec1428321012a012427d874d01022a3c6b088e701d6045c50b80cf194632e448088c5105e349c506817b008a036c1b8801e8037311c6198c3b189e14543a484fb192e033c12e8ca300a100465cb8c331606219c21582cf08861c8c25b8cc110ae34540318007192e23ec682804711f2320c29d82850642100454785150036311c3a484fb0e9a239c02b8d611a6e1db45b685e5142e033c6518cb91202231468f877d186623f45cb8c97047e06344708d2f0f7e349c69482fb076e211461d89070022167202bc8f9025e0122023c8fb07b2001c0978d05172e30cc5818867085600bc16784430e4612dc66088571a2a23f40e7805701a6358469b8b1900b61db42f28a17008d016e017860d11fa23ec02b80d3087201bc58c88030dc20d6423b8d37098e35845cb8c331606219c21582cf08861c8c25b8515188e1d240e7889b07b23414660812f10ae345400383210f32100454789df038221d450b8087172e2c0c433802f059e110c42b88fd11f6015c069843900de2c640e780070642100454789df038221d450b88030dc2049c287835908ee34dc6b08c3308561c8c25b8515188e1d246828cc1025e345402d80190b6a0b4404440878142022404385b480df141c5cb8b0310ce00bc16788fd11f6015c069869f0bca285c69b8d61039e0f64003812f1a0a30cc21584430e4612dc66088571a2a2c64023802f0c1a23f447d805701a610e458c87950a2a2e5c6198b0310ce10ac16784430e4612dc62387490d3e179450b889b0672229c69b84c71ac200240e783d9000e04bc6828cc110ae3454190879908022a3c4ef80a1011234a4406806f01ee1b82037cd291026276c3b5848d03761a940bd8045140d011e02380a113be2a3c037840081a723f40e783d9025e018c01780070876012c1dd819d145603bc32e82130f9e0fc40da87d50346104c111817d04e9015e47e81cf00ea001a00dc8f9025e091c19082850102015c00d40cf9866311c28a859480c7018c097878511f50336339802a80c7001c031864f017602e448488fa80c7001c01788f511fa018c06588f9050a14ec64b8c8300ea311c31e860d0d7e21ec2db8b971866197c5b58095151e0414215872d096e1d2427d874d019a35846608d37019e04145aa80b4819f039c50b897913ae328c65c8901087e)))) (q (q (ReplayFast.packedGroup 6 0x1be3f7831080db0efc12584fc80d3050c479400d801a086a031c35308b101864c286a680bf079c47f405b80e223da027c217009d014e097878480a3011c2054049821a04ca023c3810719006e3fc813d11ea17fc45a801a807f04ec50a403d89f61d3a018cc33016500a63fc8480804b1fe43af402388c200f43b0401f8e3624d200bc8f5116a0d94259401191ea2dac32f85b2800f1d2c2bc8388800b0044002834b11f5001647d8047002e001443488f91136183400f878b00490016003800500220d544ba80bd0282008c02388fd000e004400b88f907760d6434f86790055008e47a84a3007e09c401a819102d20f12002c8fb002e23e44308047002e23e449c8507002225d426b86a3113618341ac800702820e5c3f489cd0b1e22fc30e81d50d4e009c45c8633101e1e2c00289a1023a1e1c0e486270a92151c47a84150121005e47d8011000e0d541ab8049002e01e40d688a2802f001c024802f00220d5c1aa8023002e011c30688fd028223d4458802911460bfc14283210e360efc0d687fd066a04f403e86bf0196289425e876503020afc01883c1095607640b7404980220d5c4ba80070046005c35080470c1a23f41ac8141002a0124129828510d2014418087ef058e132c26c8913035a0c2c3e987fd09021bbc37985bb048212542c940518a0e0024142860d095e07a448c8031035a156c3b387690eca244c1af82c70c65012600a80070046005c023860d11fa23d445880a500522764142849d0c7a141c35f886910f6160401883010fde132c22b8526806312bc48c8030802f005c47d402982d6136a00bcb0310ce10ac0038051002e29ec1c084430e4600543518285198201246b08507008e183468a88fd0022050464b802312ea0d541ab825313b2311c6198b550a2a045c5af87370e9200240298b6d16ea34dc02d820b050a050438d8271035a12e404b891303da0b1c0fa86590ad215ac01486590ad615a43b4876506be18ca014c4610ffa24642c28317055200a434b82e1093e1d74218884f06be0e6a02dc30b095e13040e88337065e0cd418f845703a60a4c4a981db0bf625e44938d0500d1015e44d8a4880a7056412988fd00120d5c01186a30c1a0d644588053118e015c47e88b1035a016c489822b044a089c03040578616017c3fe83370b3e156c44685470ad6052c41d835e80a71afc47e88b102b2094c004835700461a8c30683590d56226444a805b061615143fe8337049612c444680530c82015c2764061858e196a02dc8fd0e3606b448982c70cb21e6c2b3884f046a167c02bc83b0a8d01461428007008e183447e88f50c7a1afc43d8051091e15c403a87fd0e36116c00a846080a323ec581886714f60e0422180e7002a011c30688fd11ea1afc43d863d0cbe2dac1428007198201246b0850710ae14ec0088141192e008c4ec84db1866016c69b805700a2011a02bcc8300be1c6c682805680b7197c6608d6111fa0d6434f8d05190634dc02b871b00b60c2a02fc30b00b715143fe833700a6092a02bc45b188e29ec1c086a30b6e345447e84610b0a2c640df40518d4600aa024c01106a623ea023c8ff00220d4c47d40318e36118200dc6bf11ad00462838011000e23ec47e81410f09004600d800711f6008c0088781032a064c316401b8d46001c47d801104a6006c3068141006223e444d84d70fd227c41ec84770f92060c0a480d90eca0822018c159002223ec00382530062006c14286a30c1a008c0a083d908ee1f240288007028223ec008825307b21f2423b80310036002414286a30046226444a8047009213f4138826f0972268c0d681a7058e0aa43cd86970ed21d72023c1e91232011a028c0570fde13bc11a8149058e244c02880070c5a23ea02bc14107b21f2423b84af123209c4137827d09720b1c4d18913035901460c989a280931ff419b80478ab612341244031800e082c0a0808f002900be1ea8421065607da008c00711f6004447e8141051a23ec1ec4011802223e447a801b0c1a001c47d8023005e1a2c17f82850ffa15c435f863d0e3621ec22d80af002a1182017c02f003623d405286a1002223e4306800711f6008c0a083d90a0e136c14286670f9212743c2801507f200c4341832910f60e8422d83110eba1fbc37987270a3900c624e88f51162183435f861711ae174c02f402f8022001c01788f911f6050412381f30032225c03e832109e6107c235828501021f7c1b183d90cba0fc4316835b01f603440af806d02c205f2017c8fb006223ec1ec80070c6211dc00d88f511621a8c00888f9050a141c306802302821f2435f815911ae21ec0178a508063047c47e402f8b0a13ba008c8f50036001c47d80230282226c01780310c9e004400d802f019623d2008c8fd0252208438d86a109ae026c00840318a0e1faa017c00711f60504017878511f900be003814111f60f643188023005e193c3e488f50036183445884770cba023411c86bf0b96235a017c00711f60504018801b11f6135c351800707b218c428388f5005e1834458847702121c6c1cb87e9016e27c434188d680631e1447e402f852a001c47d802309ee0504017826f04e20af401882231456291c10882050a3100c6017826104e2001c13782bd0e36141c47d801b0096226c30681410d46135c3f489f10cb2289c3318a4908a6) (q (ReplayFast.packedGroup 6 0x1fe447d800106a6047c47e86f7020e03b438d871901e61b820a4c8f50c0a22c4511887a81e715142d086fa81db116c47e813d0ebe276c12884a910ba09040dc85e2816f14240c5406391e6051447a8b6b0a2a311c5cc8c3314f60db44788b1900ba110c04384b70e92039c50b8979075a20e454780490b2e27f40188c3b04ba09ac0a48d15192e34dc32f8b5502760a2c3008c8d149a327c21f80b7192e15b432f8b1911e214546198a7b10c234146608b03027203b442b82cb00c502de47c8c830a761c0c05b8a1d01e63304383414991e223ec08f41078aca23d426887a9041a078c27281ea81e3108c4d0402d91f60d4c478802d0e360f2c1ec402d805a041c47e80f111f626341a98149131e03220a4c8fb131e03c40a2810711e623c4016801511f60d4c47a85ff131a23e426b86a302921984211840e819323cc47c87e909ae23d42ff88b5019204520a4c45b068a11da083c8fb06a61bc2078c8f3005a001447840c9881e1eec3da84f4805b00b447988fb11e20d4c47b898d11f22184022c8f9081e149421180f1011a1972016c8f1107223ec47b8137028a0d4c47881491a2a0dd46408c470a2a2e646198a7b06da2d5402784b70e9213ec64b80b51632017408b8a17019e02444bc8b5f085a215c47c840f082e23cc6828a8f009215b44308b030a4a1eb4016830711ea2dac21a8c3b0062180432f826b19160f9c5268c9f027203243bd8d09074e346c0228d2b0f9a0ec4083414986a61bc2019cc470065051647d835304d20b2447841438a761b8a09fc53b0e9d04ee02485fa8253124433540e186961eaa04bc0e10976025a093c6210f221a6204bcd05012e23ea087c567021d04762b38a1a821f129c2af40679906322c6608066806700c4019410b893e127424c89e102b9025638d87c912fa0c2a03bc2690765013e05a8086809329ec30840339a0a23ec47c8c810092322c0488c9f11ce025448080330272238c3bd8cab195a215403b87e1009e2822070cd0511f634544808139087e1dec0428a0900f2187c1d38d0911fa03840ef88e281c3239c48081390ef603540428d271a5228241dc884700f21334070410785ea0e9207fc9011a0a1d3c47183e7013903ee14281e881ef159432c40e384c6001c3f2851e813b341447d8d09013a0e9c30f807901c6282204bc74f11c6239c04b40f38ef60de2034c06911f1039629d806681bf23fc459895e81a30d3c40d40a19916028401840b9988e30cc4bc80310171033603c8a08819707c44a440bb91ee064c4b140b99876097413580d4814f161409e4099801623dc09582db01de23ea03ac3d101e501162f58075008901c625380248067341401940698a761d3c37183e70195019e3a786e301a9018e3bd82ea80bb215c1ff404f80e20a1c467404580e2282201fc857007d00ce68480f6801723ec00280df0016199408f83d9008a183445787831136241401983cb0cba1c6c1f786f7138a00a4245834d138d011609788fb020e23fc04c80ee8017002c47d804511f1002e06f800511f623e402787f90dee041c190800b00ba0f6409782910796151433682770f3d01761ec821301c9002e47d88f916322c0c43382cf0886002c28a811f1a2a0f6409788570ff2311c6418d371982341438d826104de09c409e8c3309462e5c25b874909f6018c29d841d050a2d5424b8a8f16be033c4ef874f08fa239c61d82fb19161b8c4808139019a349c0dd817b123a036c1b880fb0c51013e00287f901be1bdc08388fb11f226e44578321009e2004401850f10d212940688240809f0014083804f11f623e44dc8321050a15c402e87910f1e19344358313058201a202ec8f9050a001406f810711f626e4457860d06420acc419805d062602e405d82d3058219b411684bd117a21a421382c7014e095c03340d189ce0a1408e40678fe60902027c0050ff2037c37b810711f623e44dc88af064209bc434810f0a260c243ea8257094a013c22e84e70239013e08388fb11f226e4002886904de043c3ea8257094a042c13880b90cda195c18480df01fe1c6c3fc813d0d42002437b88af0c1a0c8406882b3009e0bc417482ed12861ef427382410992029c12882af0b320b1c232802505de019c362411d8f7a0eac17884bc821f001447d80df020e03fc17f88f881ff21a447c89b906420c1408788011006117428784a509ce03fa087c30510d223e44dc82c101a322bc47c8321097a0b1c03e81ad04ae129415988bd014e09042738504819b1dec06840b38cda1eaa04bcd090166025c1d38085019904362538028820f23ec019800511ea17fc06f88fb025e0f641098107000a037c47a85ff11f6047c37b86bf0e36005c00a8024820f03bc1e5835906ae020c3ea88f9050a20ca07fc3ab02a503de68288fb012e0e9c30f80711412038e20d877b013612ec68a40e191c6187c68483a681bf23ec47e811e81b3311c28a874881971dd448080850272073469780ca81ab239c48080d38eea04e4068c0851a5e033650480cb8c3e01e2034c4bd058e01a2064c3bd196e0ea205bccb50b5102ce48b8776813b245c690409b918a1dda04bc8c51a4102566528cba8123328c3a8408f88561cb2044c7210e59021e21587228017002c39140859ac21c3a040cd610e2501e66b0871080ef358c38740759ac61c4a038cd630e21) (ReplayFast.packedGroup 6 0x1a8c061809300120d6422e865d0f9200b424987d10522057a004c001008223cc47880050192005447d88ff0c1a23f447a88af005623e403b812f01861bdc35180a90afa027c036854500120d5c0d6849313a60b1c0a9851c801323c40978001008223cc03180050192005447d88ff0c1a23f447a88af005623e403b80c30dee02a42be809f00da151438d846911321a8c02f8257035a274c16386590f6e07e400484ec80d30b440188c8b1a6e01a46938d290772000a04fc6f7025e0f6432e87c90f6e1f42049c8ff115e038a03fc8f511e204bc1ec800511fe183404f88f111fe084c47a8215000a22bc09780c3040e24ac0b0815102ae038c03f88031002057203fc8f111ea085447f8005115e1834051857d028a0cc412b891100b2044c04988ab0586071c03f8778813f027c2d1805f06b2117422689a30c35038e47f8255024e0d6401640c991e2047c47d40b78dee1a8c02380a781da0092033c24511f214ec033409d893a1a8c6938d29000e038c423884501f2116c2fa825080ef23cc020815900c623ec00088ff11e200143fc80771192231c035811f0e3623f400a88af0dee04f422a84610ab607e423984770ece1234141835906be210413c87af09fd01de03188f111e6010400287f9000223fc30688fb00ee1c6c04e88f100a623ea04ec8fd002a002437b845508c2156c0fc84770ece0d644aa407791e223cc020806311f601ae09783d9000a22a447e80150dee1f4c0144065825e2572031c8fb11e201da030c0c309f900ae47f878300561ee2020c04111e5012e10c8562808b240421f809c8083010447d800111fe011402584c3009b23c41ac865d023e145c46883ef11fa1c6c42d404b808a23c447b88391a6e01041ac8cc111f600040198837018a00b2022c8f111f6243447b404191ee23ec478890d0a2a2e646198a7b06da2c6402e8443010e12dc6238749107201242cb8875142e25e41d681411a6e01046828cc1023e011441b80c7018a19b401640459a2a23f43fc88fb1732000447f8c3311ea27f430280df187600c408388f9190604a464580e511be047425380b68007330447c804501ca237c001856708ae19643f782c705f101064788cc111f623dc0008d37121a050441c803312c6031c062866d005900ce28a8b99186629ec1b688f1163201742218087096e311c3a480490b2e21d450b8979075a341447a8b6b006627f45818c3b0062097442b826b11ce0d4448080fd013900ce28a8c3314f60db42218087096e039c50b84dd188e25e41d68c9710c2165c47c8c8313fa14ec020803104ba21646458901193e025a016c9a30c59000647d803311e6000401688f1000a012c026806100c621f443b86f707b204bc23b83da80c7018c4c788fa80c723cc4788001009601340308015005a00cc47d800511ea17fc45a811506ca13a433d867f0d520d34478804b009a23cc01988fb000200144cc80c880571a8c3f5802a80c323ec08f404d809623c447d88fd07da1972025c35311f5011e2ff86530b3e0132019c8f300021a8c01688fb008e00cc0318061134a21b41a9806511f623cc00086a3008e00cc03182dd00950196478801507b204bc23b87c90f4a0d12031c5070001018647d827f11e1012e47c806309ae1fa44f8403391f6263c47a800111e623ec4c688f9072e1fa426b804706a61a8c47881890066141c0004033917e27c432c803307b204bc08c81030f92012c02988fa809723f400a88b50dee11dc51a875d053a1cbc3664047800a23c2019c8f905421fa426b85a504a203c4151400191e600cc00088fb11ee065c47d88f7026e0d4c025400191e60004016803310ee220443f886d11ee23ec09b814901e623f2000c8f7026e000438d80ef11f50006479802d006621b4440887711ee04dc43f88f50c060a5403087ed130a075c023810f11f603cc077800111fa029c09e850911aa1fec12b88cb0482234c15c85430ba604c2023c8f3005a00cc436888110ee23dc09b804710fa21fc12880f711f5018614a88f3005a00cc436888110ee23dc09b804710fe058c001849908ae1424030838509120b1c26b845b00d61d0447d823905be0d4c20c80650249058e479802d006621b4440887711ee04dc023887d10fe094407b88fa824b11ac15840f791ee04dc1a983d901e618541e483ef0365029e23d80a681e7011c47b82dd11f20a7c26b87e90dca018440380f304a207ac106812480c323e43f484d70a12264c1c280610a35011e47a842f041a137a022c4d101ed00ce47b813700661894478403391ee04dc5cc88f3186629ec1b68a8f0ada34dc47d898d06a60f643ff88f919020f2462388610a2a2c0c1c08047088621d40438737142e1d2427d8033008a23c2019c98d1982325c14a898f034a0e4c4fe803311f9058618f81f507c1057624a86a90481051624a82410dc224ea016c8f3005a0514478800502ba23f400a86f711f60d4c23b802882bf274c2c2894482bb23c408f88fa809723e426b87e90096226c43088fb0a5e1b4a0a9c7ef01f5018e47c87e9035100b647b802d11e623c4031879d106e1ad428488fb032e23e426b87e90096018428e40f38d6a23e426b87e90096226c173825e81db1d9422d85bb12e1018e478802d11e6018c0a488fd023e23ea031c8f311e223dc0a28141005a23d430280630986))) (q (ReplayFast.packedGroup 6 0x7c0008199080a22cc00386f70a0e23ec029801507b21974097847700421f243e8834500b61fc43b480170d720d7c3d2859f02961b62003c8f111fa23ec029400391ea009447980090d4600040cc88ff000623e43f484d701be0e5c285889b103a048401340038012141c00f8515188e30cc47988f50cbe29ec1b68b6b011e23c458c805d0886078439b8749005a2c0c1b98857038200444bc83ad000e2e5c4fe80311876091409f8025001223fc66088b30d4600ac69b8c831916050c47d80531a2a341406a8d271a520ee400140078012141c47a801f11e623c40168b6b163229ec581837306da017442b81c116ea197c0198031124e2d540034033801223cc00f88f1006623d447f80251a6e341468a800103aa00b40ee88fb07b201cc53d836d1632017422181e116060dcc42b81c1002222cc0158c83019e14546238c330cbe2dac04787370e9225e41d686a31916000a019c8f100a623ea016c0090a0e007c47988f511e223ec012800911fe22cc0f2805311fa005405286e1016d009600488f3000a23c2010c1a1033e1b2a003c8f11632001a004c009000223dc0cf81a10d9623ea004c009004223dc47980010332009400488ff004223cc000819901be23cc00f84c3009a23ea012c8f5129e064c0ca88f111ee04ac0d68517010623f437586f90096053c2a0402191e223dc0008025032a064c4a788f30012135c3f488fb0042030c10982d7088a0162010c8f111f6014c68a8d051a6e008442b88f70256007c28a8c47173230cc53d836d163201742218087096e1d24000802516aa045c50b8979075a2d7c0ca8193129e325c479800909ae1fa4024886108fa06b4020862d042630ec018825d0c0219b4477826b149a04d401c83e701a6122424c81ba804323c447b812b000200940ca894f11fa11c408886eb07da008425c814f018e1502012cd0511f6009447b88f10282007c28a8c47173230cc53d836d163201742218087096e1d240f08a1712f20eb447f88f30012135c3f4800103320f646608d3700a600cc68a80c3041e0b5c5aa840716be04044fe80b902161222012c8f111fa014c47d400991ee000401281950326002447c81ad066e0182012c8fb11ee34dc6828c83003e14546238b9918662dac53d836d11e623d432f808f096e1d2427d802d001223e44788b19041e047c02e8b5511fa345422181e116be285c4fe80cf0062322c01a8025015a237c66080e4804b23e401680091906007c28a8c47173230cc5b58a7b06da23cc47a865f011e12dc3a484fb11f6341469b88f7026e23c4107811f11fa345458c805d0886078450b80cf16aa2d7c4fe8031191600d41ec88ff0002066422d88f50986009438d86e10f921f4c2d08474804b1fe437b80250046154c16c403591fe23d445988f30002066405584e30caa191c089803503763304072403591e205ec02a400991ee00040048193032a06b44a7802d0ff223fc09b88fb07b21514084837d0df20fbc1ac866d11de23f41a1847f0dee044c13b816d029a00d2004cd37003e320c5cc8a7b06da2a3c2b688f511e200fc22181e1142e033c47c88f3163201242cb89fd0062322c0a18515188e30cc5b5865f011e12dc3a484fb027e14ec66080450e0a18041458b5500110116480809711f501064788857163215b45478b03173229ec5aa8306805b23dc02088f9066e00040168195032606b4030404191f214ec64b801f19062e6453d836d16aa02d4547856d11e200fc08b8a17019e21645af8b190bda14546238c33009e12dc3a484fb10ae11f40188c8b193e34dc66080fe805b23e429d8c97003e320c5cc8a7b06da23c458c805d0886078450b80cf10b214546238c3316d623cc47a865f011e12dc3a484fb0e9a34dc6608045123e00c44fe8b5516bd00a664b853b10b1007e47888fb00c9002658c88f10275001e42b85d08003010428388f1025e23ec1ec88f30082001403b8063000223fc06488fd002a22bc01588f9000e084c19b8285012a02da003c001008223cc478800511fe032447e88af0056320c0318515188e30cc53d836d16320174221808701a21cdc3a484fb16da23d447c86f7002a345442b80770d46341447d8cc1001223244638d37003e000447f8041001234dc46388c911e623c400280c911fa22bc0158c8300c614546238c3314f60db458c805d0886021c06887370e9213ec03b88f5042a2db447c86f7002a345442b860d0d46341447d8cc1018624ac5aa8b5f16ea00b4148807b13a60b1c32c800700d22c0c1b98147140a033c0728c8b0062249c014856b109e16fa016c12f00be00b200fcb97142e033c03680bf0522274c5aa82c716be19645ba806f00821a8c000849d013a039464580310a3a1fbc3f2858512d2007c0fc85be80df001c58180e506e60282036c213025e01b406082970d2501b602f812f07b2268c22f40698cb223c410a812f11f60f6424e815102aa14743f7806f0b0a24cc125846102e619741fd861901ea1d940e2818308460dfa02fc35700da1402004c001008223cc478800511fe032447e88af0056320c0318515188e30cc53d836d16320174221808701a21cdc3a484fb11f2005468a885700ee1a8c68288fb198201fc5818373028e033c03488f50002010447988f1000a23fc06488fd115e00ac47c86f7002a04bc47d83d900ee) (q (ReplayFast.packedGroup 6 0x183444d89050f5623c2003c00711f623c40708000800f005c478800111f60f7c00180070ff2004447f826100121bdc00a812f007e0034009401791f2000413084508027006c22d8758802323c400082610a5223ea006c0030ff2000c06b802c800f000404588f0800b23c400288f50016050405e80bb125e06540d6820b08fe03742574005800a02f4327400591f633044868515188e30cc6828b55013223fc302865f0026320447c814100162e6400383590696037c68a8c97000a02f447d809911fe001c302801311f2226c1a588fd1162241414c822306b2037c64b8357001605046608b55111600344978541032a06b406e84ae801b34540058141017a032c47d890d0a2a311c6198d050cbe004c6408b9901322dac04484b70e9202c40918a8f0422041405a80e7142e033c00b88e7004202f468288fb0e3624cc0e8832705ea0ed400640059606091c0f980b11242219c00c8a8f16d602d402783a301d60ddc4128a17002225a4067882910de21644738004800f23ec660890d017a34145aa809911fe181400988f90282002c00f88fd000e007c47d8b55013223fc302801311f2226c445801d0e36042200eccc111f6243428a8c47017a34140098c8100162e640588921151e2c64082802b006a061408b8749142e033c01040079606091c0f989210246197423b8019041a059c04683a30f52036c6938c470a2a30cc0058b9910ce013c25b8749016a345447e8013190202640738a17019e00f447380071202216464b86f7021a0072010cd1511fa004c64088f9013223fc0a4845b00421bdc038801c8043325c00b88e70042126c09e88230ff61fd4424884b036208ac2de82630019008668a88fd0a62046c006401f91f6014a00ec09911fe181400988f90282002c45987830ff213ac42f865303e60082009c8fb002623f402940138282002c0098321017a24bc05d8195035a12ba009c8fb005e007c05e868b188e1cc4619800b17320074547810505fe2d5405a80e7142e25e428a88f50cbe2dac04c8b19005620944b4886f03de00a464b853b011e12dc3a480131982240421f8335050a088c0a08053133a34541da8d05000d008648d847e803f02f400f8285091e050447d88f5013223fc0a488b10dee1fe419084eb050a0c3438d813d058200c4138826f004212f437b809911fe01f4336822f04ae12944e2847680431fe419086f7050a0c3438d813d04e209bc04c88ff0c0a002c16084bd058e01f4336822f006e083435e86c703c611fc01d86b500461d943b3876906be13e200fc90d11f5007619080fa801b2164006400f801e23ec47880010f5619241ab88ef13b1003e47988f1001e000c47c88ff0f06226c00488af02820004130877f010610a427f819911ea20dc06380c511f602cc000400f91e200044c088fa800f04e404d8006801b1dd400f890100722822003c021004a0332002c901047a009a001c8f3000a000400188f911f6276406380c50cda0882002c8f7000a23c2001c03311fe000c00388f30c0a0024458889b001a23dc00288f0801b000413083df11fe04dc19f800f0d5d001e47a800311e6000447d88f1000a25ec0968649097223da001c8f3000623dc00288f0800700cc47f88f3001a181400488b111e200040e58857000a04dc44d83df04c2266c1c3801d001e01d41f88d150d5e330414c878911f619241ab800711de32044ce830f061a0c6419183b505ea000c49485030081000e64b8a7b06da2d5402780b5151e15b4001811711e600145cc8a17002220a40198b0312a60144179813310b224043aa8775003e282403c80211a0a04e2006c8f111ea082c4798005026e00cc47f889b09ae00041ef826113360e1c47d864906ae23bc443830f05ae20dc021800d091206640b488e507c5010647984d7127d009e50e877b003e282403c80271a0a1bb2003c00104c2001c4ec80c7008100e601c8078808300043368902807f00041ef812f0fa500e609c8020806b00ac1a74033806623c400288f28067000447b88f10282098447d8353120500c63c188d910bd00b605584e0805723c40828424804f34c435640259a5e0202010cd2f0d59007e69b8084802f13ec0484013875a1d32007c35907850036007800c80230ff406c400991fa000447888fb06961eaa003c0c50025000e01f88f080030004001800711e223ec1a987cf07960f62003c00911e623c400b8d150002066400f80250006001c0088d3714f60db458c805d0886021c47f88fb015a035c2988515188e30cc1ec812f0426006c13884b9172e2d5425b8b5f022e1d2450b89791a0a008447f8025115e001c0ad88f3001225a45ba804716d900861d68c3b0062015c033401b8fa60d741e1401791e223ec08f401191f623f44788052800f002447888f30022005400b871b000d005e47888fb003e002403588f2802323ec47880111151001e00f8025000e1bdc47980090d46141c0534011800e009400488f302b21fe4057400791e223f408f88fa80070044001802511e6001c47d801f001223e400088f10dee0d4c26b88f50d46066402983d9025e11dc00a87c909020d143f8876b0eca1da40748016802323f447d88f100a5001e478800711f60024479800306a6009400f83d9025e11dc3e4801a800f001c47e834911f5001e478800311ea009447980090d46) (ReplayFast.packedGroup 1 0x11e623c40008005001623da000c0010a0e003c47b40018002003c47b4001802223fc00380030012000447d8783115e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4100400a00000004000a000000004000800088000000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4100400a00000004000a000000004000800088000000010200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4100400a00000004000a000000004000800088000000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 87, 91, 107, 122, 157, 159, 174, 205, 207, 218, 228, 234] 0x4100400a00000004000a000000004000800088000000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j2.mp hpred)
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
    exact (j12.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j4.mp hpred)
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

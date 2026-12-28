import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d232462889)) (.fork (leaf 0x108a0f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1c23646b859)) (.fork (leaf 0x16e2644b893) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x87)) (.fork (leaf 0x1822e45b8b5) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1e234467851)) (.fork (leaf 0x15224444809) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x102145) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ce39471863)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x107607262))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xba16c2a853)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1d432835) (leaf 0x11f80e))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1ea3cc59873)) (.fork (leaf 0x17a2b45282d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23746a89d)) (.fork (leaf 0x1b62744d893) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762cc5589b) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ea35462895)) (.fork (leaf 0x19e2bc4780f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x2023e4748d9)) (.fork (leaf 0x1762dc59893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c718a7)) (.fork (leaf 0x1422744c821) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1622bc568ab)) (.fork (leaf 0x1aa334628c3) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 93 [89, 85, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0xf21d439855) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15e2b4558a3) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1422644b889) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722d454839) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x19a2b44688b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1822c4568a9) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1d239462865)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x10d613266))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1de33c5788f)) (.fork (leaf 0x2023045e8a1) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x102a03) (leaf 0x121892))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1422744d81d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ae34c63897)) (.fork (leaf 0x16625c49883) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023fc7d8df)) (.fork (leaf 0x1722dc53837) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x1ae33c648c7) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e3346584b)) (.fork (leaf 0x1e61cc29833) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22a453889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235464859)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x73066)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x15623c45883) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x1e22c4578ad) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1be2844f81f) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x2023e440879)) (.fork (leaf 0x17e2ec5789f) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19e32c6388f)) (.fork (leaf 0x1ee1dc39837) (leaf 0x120810))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f63cc71873)) (.fork (leaf 0x1622bc5588f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1b627c4d88b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x7a0d416825)) (.fork (leaf 0x1f62ec5583b) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16228448889) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xb215429845) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x3642e85b0b416628849032) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1de39c53867)) (.fork (leaf 0x15629c51883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1aa33462845) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(low h 89 [90, 91, 93, 81, 73, 25] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1d439835) (leaf 0x11e80c))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1762bc5582b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1b22e44c889) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x19222424809)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba3646a895)) (.fork (leaf 0x19e2444788b) (leaf 0x12681c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762d4598a3) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c22844f89d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c631461883) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344678cd)) (.fork (leaf 0x20220438841) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x17e2bc5388f) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x2023846f8d9)) (.fork (leaf 0x1ba2f45089d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x20230440841)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2744a893) (leaf 0x129822))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e478881)) (.fork (leaf 0x1ee2dc53837) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1131a5) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xb0d5a2b2)) (leaf 0x38c3986b0c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 97 [98, 113, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 0 2 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1e61d439853) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1d239454869)) (.fork (leaf 0x1ce2bc53827) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x6604c)) (.fork (leaf 0x1722dc5a839) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e639c718a3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10960b414))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xea1cc32863)) (.fork (leaf 0x1822fc5789f) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xfe1dc39867) (leaf 0xc758723e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ba3546685d)) (.fork (leaf 0x1762744d81b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xce19431823) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1762cc4d83b) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1a224447889) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e2cc51833) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1ee39c71867)) (.fork (leaf 0x1822844e821) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1aa334648c5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 95 [96, 87, 79] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 93 [89, 77, 29] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 89 [91, 81, 25] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1a23346288d)) (.fork (leaf 0xea1cc32855) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1762b4558a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f636c6585b)) (.fork (leaf 0x1722644a889) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x18620c21803)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1e636c698c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1ea394628a5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1be35c4f897)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021fc3783f) (leaf 0xced96242))) (.fork (.fork (leaf 0x9611421803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1de2bc558a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ba2744d81d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x13a2644a893) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x2023fc78881)) (.fork (leaf 0x16e2cc53837) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1d239c728c9)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13783e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1f63cc6d8d3)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b633c6588b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbbd702de))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1da3345686d)) (.fork (leaf 0x1722c454889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ba36c6985b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1f22e45b839) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b635c698c3)) (.fork (leaf 0x15a2444688b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1622bc54831) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1da3a472865)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17e2dc5789f) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1be33c6388f)) (.fork (leaf 0x104177) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1e638c59873)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b62ec4d893) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xee19c1b827)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1be3646b897)) (.fork (leaf 0x12e25449883) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1722d44a835) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13683c))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1be35c678c7)) (.fork (leaf 0x10f1c5) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(bitC h 33 1 1 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfa1d432835) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f63d479873)) (.fork (leaf 0x17a2c45688d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x17627c4e89b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x10815f) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec5583b) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235462855)) (.fork (leaf 0x15e27c4788b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x112a23)) (.fork (leaf 0x1e62d4598a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1822844f891) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1c634c61883) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c2344678c9)) (.fork (leaf 0x14624c41803) (leaf 0xd259d338))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1ba2744a81d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xda1ac2684b)) (.fork (leaf 0x17a2d45689d) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1b235c6a899)) (.fork (leaf 0x1aa2d44c895) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x20238460881)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23a473869)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1388c0))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xb2d5e2ba)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 93 [95, 85, 29] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 97 [105, 113, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 0 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d234464889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23a472869)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4c897) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x5b036)) (.fork (leaf 0x1722dc5a899) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x15226444809) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x107145) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1e6394718a3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x20238440861)) (.fork (leaf 0x1822fc5d89f) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xf21dc39837) (leaf 0xc658523e))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1f63dc79873)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1b62744d88b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xba16c0e81b)) (.fork (leaf 0x1762cc5583b) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1aa3144a855)) (.fork (leaf 0x14224447889) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1762dc59833) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1de39c718a7)) (.fork (leaf 0x1c22844e891) (leaf 0x1358ba))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ca354628c3) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 93 [89, 85, 29] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfa1d439865) (leaf 0x11d88a))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c6786f)) (.fork (leaf 0x15e2b45588b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f636c6985b)) (.fork (leaf 0x1b22644b889) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12620c09803)) (.fork (leaf 0x1722d44c839) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1e635c69893)) (.fork (leaf 0x19a2744888d) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822c456891) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba3544e895)) (.fork (leaf 0x2023045c8a1) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1de2c45782f) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1be35c6785f)) (.fork (leaf 0x13a26c4681d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1a62cc49883) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x16e2cc53897) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2b4548a5) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x1ce35c648c7) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 96 [92, 80, 128] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b63346588b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1da3945686d)) (.fork (leaf 0x1722a452889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b23544c859)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x79072)) (.fork (leaf 0x1f22e45b899) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e6354698c3)) (.fork (leaf 0x19626c45883) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822c4578a9) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1be27c4d897) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2ec5783f) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1be33c6588f)) (.fork (leaf 0x1ee1dc33837) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f63cc59873)) (.fork (leaf 0x17e2c4578a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x17627c4d81b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xe619431823) (leaf 0x15a29416825)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1b235c69897)) (.fork (leaf 0x1a22c448889) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2cc4a835) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1ee39c53867)) (.fork (leaf 0x1c629c51883) (leaf 0x11562326a))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1da394668c5)) (.fork (leaf 0x1ca35462845) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 79 [77, 75, 111] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 95 [93, 87, 31] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3346284d)) (.fork (leaf 0xf21d42a835) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1f63d4798e3)) (.fork (leaf 0x1da2f4568ab) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x17e2ec5983b) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x19e27c4888f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1822844f899) (leaf 0x110619430))) (.fork (.fork (leaf 0xe21a433849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1a632c61883) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233c66891)) (.fork (leaf 0x14622c41803) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15e29c4782f) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x2023846c8d1)) (.fork (leaf 0x13a2544681d) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda19422825) (leaf 0xea1942a845)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744c895) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x2023e460881)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23a4738c9)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xb1d5c2b6)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 93 [95, 89, 29] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 97 [101, 105, 65] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 0 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61cc31853) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1622a453889) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1c23646a899)) (.fork (leaf 0x1ae27c4b893) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x6b056)) (.fork (leaf 0x1822e45b899) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x13623445883) (leaf 0x124818))) (.fork (.fork (leaf 0x107147) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1822c4578ad) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x14227c4d897) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xde1a433827) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1be3446788f)) (.fork (leaf 0xee1cc33837) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f63cc718d3)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b627c4d893) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x1422741081d)) (.fork (leaf 0x1f62ec5589b) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x16224446889) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1e62ec598a3) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1ce38c63867)) (.fork (leaf 0x14e29451883) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1ca354648c5) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 121 [125, 113, 105] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 93 [85, 77, 125] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 21] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0x1ea1d439865) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x1762bc558a3) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f636c4d85b)) (.fork (leaf 0x1722844c889) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1322240c809)) (.fork (leaf 0x17a2ec5983b) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1aa34c62855)) (.fork (leaf 0x19a2744680d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e2d459893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1ca31452865)) (.fork (leaf 0x14227c4e891) (leaf 0x134838))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x14227c4e89b)) (.fork (leaf 0x19631461883) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x2022043f871) (leaf 0x122814))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3bc3f8700df1b43584f05e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x1722d41c835)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1aa2644a893) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x2023f478881)) (.fork (leaf 0x17e2dc4b837) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1d239c72869)) (.fork (leaf 0x1ca2b452825) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x1ea3cc728e3)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 97 [98, 101, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 111 [112, 109, 107, 127, 79, 47] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(up h 128 [126, 120, 64] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1da334658c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1d22e454889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x111197) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x640a813024043084)) (.fork (leaf 0x1822e45a899) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1b635c69893)) (.fork (leaf 0x15a2744688b) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1e22c457891) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1de37c6784f)) (.fork (leaf 0x1021e43b859) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x17e2c45788f) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1be36c6789f)) (.fork (leaf 0x1422744d895) (leaf 0x130830))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be35c698c7)) (.fork (leaf 0x16625449883) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ea2d452835) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1ae324638c3) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(bitC h 10 1 2 (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 99 [100, 97, 107] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xea1942a835) (leaf 0xc4581300))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x17a2c45682d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13e2744d81b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x10c15f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2ec4d83b) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b23544a855)) (.fork (leaf 0x19e2bc4788b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1e62d459893) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de3a4738e3)) (.fork (leaf 0x1822844e899) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1de39c578a7)) (.fork (leaf 0x19a324628c3) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c234467891)) (.fork (leaf 0x18628c41803) (leaf 0x123816))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x106605262))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xde1ac2784b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1aa2744a815) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x85)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x11e635270))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x11a804)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 93 [95, 77, 29] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 98 [97, 100, 102] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b234464889)) (.fork (leaf 0x1021c437869) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2644b893) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x104159) (leaf 0x4f01e)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1a233c48851)) (.fork (leaf 0x19224444809) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x103145) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xea1cc2a853)) (.fork (leaf 0x1822fc5d8af) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21dc39867) (leaf 0x11f88e))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f63dc798e3)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1c23746689d)) (.fork (leaf 0x1762744d88b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea35462855)) (.fork (leaf 0x12223c46889) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xb615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1d239c71867)) (.fork (leaf 0x1822844e891) (leaf 0x13583a))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1ca334628c3) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(filled h 14 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 115 [116, 113, 51] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3346584d)) (.fork (leaf 0xf21d439835) (leaf 0x11d80a))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c678af)) (.fork (leaf 0x1762bc568ab) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1722644b889) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11620c05803)) (.fork (leaf 0x1f22e45a899) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1ae34c61853)) (.fork (leaf 0x15a2744888d) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1d239452865)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x10d613424))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17a2d44e895)) (.fork (leaf 0x2023045c8b1) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x104a07) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1622bc4782f) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1be35c6789f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x720dc1a833)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ee35c63897)) (.fork (leaf 0x1a626c49883) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x2023fc7b8df)) (.fork (leaf 0x17e2dc59897) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x1ce33c648c7) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 105 [107, 97, 41] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 107 [99, 123, 75] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 99 [100, 103, 115] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb956b236))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1da3946686d)) (.fork (leaf 0x1622a452889) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23646a899)) (.fork (leaf 0x1ae27c4b817) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7506a)) (.fork (leaf 0x1722dc54839) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1b635469893)) (.fork (leaf 0x15626c45883) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1141f5)) (.fork (leaf 0x1622bc56831) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ca38c62865)) (.fork (leaf 0x13e26c4b88f) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x2023f44087d)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1de37c678cb)) (.fork (leaf 0xfe1dc33837) (leaf 0x120890))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f63cc69873)) (.fork (leaf 0x1de2c4578ab) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe619431843) (leaf 0xda19416825)) (.fork (leaf 0x1f62ec4d83b) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x10f1b3) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ee39c63867)) (.fork (leaf 0x16629c51883) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ca33462845) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 103 [101, 111, 119] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 87 [88, 85, 119] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 93 [77, 125, 29] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da374668c5)) (.fork (leaf 0xf21d432835) (leaf 0x11e88c))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b45588d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13a2340e80d)) (.fork (leaf 0x1f62f45d83b) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1ba3646a855)) (.fork (leaf 0x15e27c4888f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1762d459893) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14227c4e821) (leaf 0x110619268))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1c631c61883) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344678cd)) (.fork (leaf 0x12622c41803) (leaf 0xd159b244))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x2023846f8a1)) (.fork (leaf 0x1ba2844e81d) (leaf 0x131832))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xda19426845)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1298a2))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x2023e470881)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1e23a473869)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xb155b2b4)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 93 [94, 125, 29] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 97 [99, 113, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 0 3 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x19e334658c3)) (.fork (leaf 0x1e61dc39853) (leaf 0x11b806))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x15229c52889) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1b235c4c859)) (.fork (leaf 0x16e27c4b893) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x6a054)) (.fork (leaf 0x1822e45b8a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x11e23445883) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x101147) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1622bc568a9) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ce38c51863)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xde1a433847) (leaf 0xde1ac33863)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de37c688cf)) (.fork (leaf 0xfe1dc39837) (leaf 0xc758730c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x17627c4d893) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1f62ec5983b) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1e62dc59893) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1c22844e821) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1ca334648c5) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 93 [89, 125, 29] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da374688cd)) (.fork (leaf 0xea1cc32835) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x2023c4778d1)) (.fork (leaf 0x1762b45588b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1b22644a889) (leaf 0x12d82a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12222408809)) (.fork (leaf 0x17e2f45d83b) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x15a2744680d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1ea39462865)) (.fork (leaf 0x14227c4e899) (leaf 0x10e615428))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ee35c5b897)) (.fork (leaf 0x18e31461883) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xcf597242))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1422744a81d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xee1cc1b833)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a2644a893) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023fc60881)) (.fork (leaf 0x16e2cc4b837) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1378be))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x1d239c728e3)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 97 [98, 99, 65] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ba334658c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1d22c454889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f63746d85b)) (.fork (leaf 0x110197) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822e45a8a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x19a2444688b) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1822c457891) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1be27c4b81f) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1da3345688d)) (.fork (leaf 0x1fe2fc5b8af) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1021e43b869) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e634c59873)) (.fork (leaf 0x1622bc5382f) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x7a0ec1682b)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee3646b897)) (.fork (leaf 0x13625449883) (leaf 0x128820))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f47d8bd)) (.fork (leaf 0x17a2d44a835) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1368bc))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1de39c678c7)) (.fork (leaf 0x19e324638c3) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 95 [91, 87, 127] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 90 [94, 74, 26] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 99 [100, 97, 103] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1d42a835) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1da2f4588ad) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b627c4e89b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x10aa13) (leaf 0xea1541a815)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1ea3646a855)) (.fork (leaf 0x19e27c4788b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2cc51833) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1c22844f891) (leaf 0x11161b268))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x17e2dc578a7)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1a233c64851)) (.fork (leaf 0x18624c41803) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1de2bc4782f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x105e04406))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbe16c2784b)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1aa2d44e895) (leaf 0xeadce252))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x5)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x11de34270))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0xb355f2bc)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 0 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1d239464869)) (.fork (leaf 0x16e2bc53827) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23646b899)) (.fork (leaf 0x1ae27c4c897) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x19226444809) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x109145) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e639c718c3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd219c32863)) (.fork (leaf 0x1822fc5b8af) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1be344678c7)) (.fork (leaf 0xf21dc33837) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1ee3cc71873)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ba3546689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x16224447889) (leaf 0x12789e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e62dc598a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1de39c71867)) (.fork (leaf 0x14227448821) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca31461845) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 95 [96, 91, 87] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 103 [104, 99, 111] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 98 [97, 114, 34] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1da344668c5)) (.fork (leaf 0xfa1d439835) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x1fe3bc678af)) (.fork (leaf 0x15e2b45582b) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1422644a889) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14620c11803)) (.fork (leaf 0x17e2f45d89b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1e635c69853)) (.fork (leaf 0x19a2b44888d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1e22c456891) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1da39452865)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1ea3545a895)) (.fork (leaf 0x202304588a1) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1021fc3b83f) (leaf 0xce595242))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x15e2ac5388f) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1be35c4f85f)) (.fork (leaf 0x17a2744d81d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xea19431845) (leaf 0xea1cc1a833)) (.fork (leaf 0x1822f45d89d) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 93 [94, 95, 77] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b633c658c3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xba56d236))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1be3746d85b)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x2102202402803004)) (.fork (leaf 0x1722dc4c839) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1e635469893)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1e22c4578a9) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1da3a4728a5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x133836))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1de33c6588f)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1e638c69873)) (.fork (leaf 0x1622bc5388f) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b627c4d81b) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xea1941a825)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x340580a012223846010) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x110a1f)) (.fork (leaf 0x1722d452835) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1c62ac51883) (leaf 0x115623444))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x3883906a0c818a30842044) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(low h 98 [97, 100, 106, 114, 66, 34] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1da3746688d)) (.fork (leaf 0xfa1d432855) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1da2c4568a5) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2744d88b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1b235462895)) (.fork (leaf 0x19e2bc4888f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762d459833) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1c22844f899) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1da394568a5)) (.fork (leaf 0x1c632c61883) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1a233c66851)) (.fork (leaf 0x18622c41803) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023846c8a1)) (.fork (leaf 0x17a2744a81d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xba16c2684b)) (.fork (leaf 0x1822f45689d) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023c460881)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x138840))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xb255d2b8)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 97 [101, 113, 65] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 94 [96, 86, 78] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 0 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61cc31833) (leaf 0xb8569236))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722a453889) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12b826))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x72064)) (.fork (leaf 0x1822e45b839) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x13623c45883) (leaf 0x124898))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ea3545a875)) (.fork (leaf 0x1622bc56891) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da39471865)) (.fork (leaf 0x17e2844f81f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x2023c440871)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1ee1dc39867) (leaf 0xc8589310))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc718b3)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x17627c4d88b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x14227c1081f)) (.fork (leaf 0x1762ac4d83b) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1a224446889) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1e62ec59893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ce38c53867)) (.fork (leaf 0x1c629451883) (leaf 0x114621440))) (.fork (.fork (leaf 0xde1ac2582b) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1ca354668c5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 93 [85, 77, 29] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 21] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3446684d)) (.fork (leaf 0xea1cc2a835) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x2023c4748d1)) (.fork (leaf 0x1762bc5588b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b22844c889) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x15222414809)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x19a2b44680d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844f89d) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1a631461883) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1a233c668c9)) (.fork (leaf 0x20220438861) (leaf 0x122894))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23d4798b5)) (.fork (leaf 0x15e2ac4782f) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1121df)) (.fork (leaf 0x1422744681d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x16a2744a893) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023f460881)) (.fork (leaf 0x16e29c4b837) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1e23a4738c9)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x1ee3cc738e3)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 97 [98, 105, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(bitC h 46 1 2 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0xf21d439865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x13225c4a889) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2744688b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622bc48831) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1d2394628a5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1be33c4784f)) (.fork (leaf 0x1021e43a869) (leaf 0x121812))) (.fork (.fork (leaf 0x10ca17) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1de2fc588af) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1ba2844e89b) (leaf 0x1308b0))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1be35c69897)) (.fork (leaf 0x13625c49883) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xba15422815) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x1a233c668cb)) (.fork (leaf 0x1ce324638c3) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 10] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1ea1d432855) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1da2c45682d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1762744d893) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x13e25c0f817)) (.fork (leaf 0x1f62fc5d83b) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ea3746a855)) (.fork (leaf 0x19e2bc4f88f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xb615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1762dc598a3) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c718c7)) (.fork (leaf 0x1c22844e899) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1aa324628c3) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c234467851)) (.fork (leaf 0x13224444809) (leaf 0x123896))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ce394718a3)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1a233c2884f)) (.fork (leaf 0x17a2b44e83d) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x13e2644b893) (leaf 0x12a824))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x7)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16e2bc538a3) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x10416f) (leaf 0xb4561234)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 94 [86, 78, 30] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x177c2ec43778d421a9419443758c0219f21b9cb0d154a222447243718e360d1a1b6c7750ef62c821b5c86517b621a21b4c987131208421a3c87510de08521a0caa516290cfe58484a710ea20fa19ec35706771134209432991ea0ca219cc2cb059a083a19bcb1115361f944fa89d8865b0bec466832991f20852193c60113121762192c687177a1a0218dc44d089e1be2181c0cf01a2084a180ca8f14fa106217fcaa516190bf6443888b04210bee46481c111990b2616182bf041d0b1e16482c7041d0be67ea8fe484fb09f470842f784fa383a17ac27d1c190bce13e8e0a84ab095469442ef84aa349a176c2551a490bae12a8d2285d30954690426384c6346a173c2631a310b961318d1685c7098c68a42e184c6344a133c26719f90b6e1338cfa85b3099c67c42bb84ce33da15cc26719e90ace0058cec855b09ec64b42ab84f63252153c27b19250a9613d8c90854702ac63a426b84d6319214fc26b18c509b61368c56850709b462a4261988e0a0c1308c3885370a0c61a428995fe0a2213cc2790faa2c3a14cca7d09f61b7a14bcb11154a1fb44eb429591122c32149c68717421a12148c5fb0d090a3e34585e50c950a362dc85bb16410a1e0638b0284fb38140008e0684ef012c020426998da31bc27e426799e2089c67942639a1e3444303425f99fe2d5468042599a56189c69642559a3a08dc68f40b999ba336c5a68cb0816b331405a8cc68017002c66b8cc5198e0934005826504f6335c05c8c87192e32a4005827b0156335c05c8cd9197a32fc6588ca5192a0a1c642424d99362d2c64e40b9998e331463e8b3f18fd002e14680b904f632641328c8b04ee31ec1358c6b04b2095412f826304ce09340058fe31fc22fea005c00b181109361268c1684cf099c610426384c630ba12fc25f187d095612a8c4e84b309a462e40b984f60994055826b04da32b46578c9b193a325c6438c8918fa31fc63b8c6518ae02e41308259186e30e46198c27015a309205ccc471882310c05c827c851b09ec13280ab1982330c65882851952325c644828798ea31b459c8c6e850b32c464d8b4719390a0e1418c23042e3092141c259184d09f62c98b0284f732341198c8e84cb02ac13b8c78815709ec13e826504c209646248c4b188630dc61c8c33184e02ac612427d84da316213dc26b18cd09de13b826d04d2316a13bc26b18d109b6628800318a509ae62f822518c109a612a82651899095612f82551879097e131825f1859098e1338263183d099e13382691fc23f7c5fc42698016301a133c24d1829099612a82611875095612f82551855097e131825f1839098e13182651fbe3f745fb426580163012131c24d1825098612a82591851095612f82551835097e12f82611fba3f6c5fa42618016300a12fc24d1821096612a8c1904b2097c7ec8fd717e1097e0058bfe84b30934606425584aa09647ed8fd917e509660058c0084ab303c126caff1815002e57d8bfc801300245ca800a849700245c9800a848700245c8800a848300245c7800a847700245c2800a800f00245b8800a800b00145988006846f00145978006846700145968006800700145958006800300045948002844f00045938002844b00045928002842f00045918002842b2c0457e8b1c84272bfc57d8b1a84232bf45808b18841f2bec57f8b16841b002c57c80088417002c57b80088413002c57a8008840b002c578800883f7002c576800883ef002c575800883e3002c574800883c72b8400541e195b6002a0efcad900150776562800a83b72b0c00541d9957e002a0ebcabd0015074e515800a839f25dc00541cb900e001a0e3c805000d071640180068387200400341c18ffe001a0dfc7fb000d06f63fc800683771fdc00341ab8fea001a0d4c7b70005069e3da800283471e9c00541898f4a002a0c0c7a3001505ce3d0800a82e31874003416b8c36001a0b4c619000d058e30b800682c3185400341598c26001a0abc611000d0556307800682a31834003413f8c16001a09dc5d7000504de2ea80028263173c001412f8b9a000a096c531000d04ae2978006825314b400341278a56001a092c529000d048e2938006822f149400341158a46001a089c521000d043e28f8006821b138400140fb89be000a07ac4dd000503ce26d800281e3136400140ef89aa001a076c4d3000d03ae268800681d3133c00340e7899a001a06fc4cb000d036626480068183131c00340bf898a001a05dc4c3000d02de2498002815f123c00140ad891a000a055c48b0005029e00384890009028e00384870009028600384850009026e00384830009023e00384810009022e003847f00090226001847d000101de001847b000101d60018479000101ce0018477000101c60018475000101be0018473000101b622d800880d70a54002406985220012033c28f00090196135800080c7099c00040618262001202dc12f0009015e096800480a304ac002403f824a001201ec0f1000100ee03a8004807301c4002403780de001201ac06b000900c603480048057019c0024025807a0012011c037000900860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080130005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x10b47d446d1885a3e9a364c2a719a109a61348c708c37186c64046bb8f9e252446446b7907a2c2233fc09d030a18520dbc1b316ae06da33dc7cf11a10ad673a82b51ced185611282c30c2919d66d687091b5d19ce58983dd07ea0d0c1e946719d8e23ec764466d8f2212cc34341778d3e05dc10a80050425198e6f587951bd119866dd8dad1b5e2dba32fce7510ee39da1faca2507ea2c4232ec1210749196e1f9833a8caf21a41b583a30fde2c32306c3470c1a08522c6c0990431157653a8a6f164113365bb831486772de41e942b3961e09d421e837c855723dc4798b2085472224446828586762c5213dc5110715099e250883a84cb066c0cc820e84c714442ce425f899a2c5212ac6050cf902d610b8496816717f438186f68157224c44782108017097c32b825504c609ac686826705560a8c00580ab04ca09ec6768cdb19de326c14280b3193a33742ae8c6e816731d464480b5193a326c66e8cdb18fa31fc059858d160502d664b8c85192a32ac65e80b519a50a8e1518ca5056602e465c42ab856602e41558cbd19aa002c677465784b234da12fcd491a8e195c12f8d388caf09ac68482e705de0b6e12c8d3484d70b6c32b82a719aa09ac1558cbe8caf33ac1538ccf198a331c6748cdd169e336a153c26b197632e4142826d84c23282135c2610546329a130c2a70cae196c135826d0caa098232dc26918e5195e30d8c828cab31042608c428ca737dc0038df88ca338c40028e328c8319041508e3e8c832c244088e3e89ab13545818f01066a3c0a26acf0109aa3c0a298c531161e3de450a8f7a8a633de41ef8f7a885b14c47d2842d1f4514c62988b148c7f3f141258fc6855b3f340048fce85570a8c65582ad0c36099464342a3855618fc13482a28c7f186c642463d961a388c3f78e248c772c3c1a1839a8c6b18143c586fa8c3b36b40ff8dae8c3731f41ff8c7e8c33336c66e85c70b82085230bc6050f16101230ac04d0081184e24e85808c2308cc109460f89461932306c7c9108506ae584883d1086129c0d582148c17251449f8b208c1321e443e82148be7225c27884e68be31a042eb80ef042917be58181170256167a2f6c2bd0e3a116a2ebc67d02a21a0215ec71f0e460d1a15bc2bd056e084a2eac7990bfe19f22e9cb1514ba2f9453245d1805600d40d8442d885a173e2188b0e882f105c58a443194f610c458a45cd960616842c785bb8b5a08522d8c17b02fa083a081c1e7020606da2d7c17d008116960408b028b372c3c1ee834d06f9165e1d783b104250d8e1b28363041d16561eb83e1163d164e26a8b028b2323345eb88ce8b1f2c0c2d081130b39161e214834b083915ee4d88b0e83972c3447781cb11c915c60f482128adb3d644f68f5a8acf244448a8214839f068c0e78b208abf06c459b81b487bf0f7c5894105820a113a2abcb1316fa0f4a2aac215000a0c0a2a0c5c90b962c8229ec4f10b0114ee35386a5164114de40982108a6b27c459045298ede14a2298cfa31f4a29fa297c7110e162c82296cb09068e08543de88408a57242c48282148a53188c29c879108e5149e38a8b208a4b27bc4fa8b208a47117c52e452191d22c3228fcd631af107b66d681ed1b5d100e2fe84028a3b1f2410a40cb81962c0a28dc6230ebd103e1a5840e8a331fb45118434899f0d14267445191de2eac476443b887611442bf4129825204942bf44c593b62f6c4ef413f827e131437d45178bc2176228acb11154a0da44ed45139f1a09047c741cb822e072a280cf591eb627ec4fe821489732c343f68aa5097103365818257019913fe0668b0289d708543e488d0818f2c0c59e80c689cb29845e88a6688b32c44302845889c73a6475644e19e1e08ec78844d99f5e136226fcb83083113761a5841489b70d1c420447f88fe3ee226cc47f1f6d13564b38b0c89a71884300837889a30d1424944cf8852106a266c41b16ce104a265c9dd1621071e58481c3038e20e2264c64702b21912263cb1113b22fbc4ee443b824e10ea262c16902c2190a21dc43b042912165528484898714d427344b988be239221dcb090876071441c44ad8d62176224ac42f082d124e58a844d081d11d655884748877049c21d44918d16176c326448f8c461e0c246c68d0d09122e3468691164112267ac83b31eb5121e4358ba110d112163f688e489072c2441d8bdf107112064838b2088ff3ecc1218fb488fb18144eb446f88de2c0a09fc13f02a2190a23dc6cf0d9a084223cc36914b911de55384758c0a1bca22fc8a508bd11ce3ac8bd10ebd11c65848873141a20f2237c59d175a167a236c12d042911a636586c70421119e1d9844e88c717fc108445f9142084222ec67d178219fa22dc87110e62c821dfc3bf161111665888aa714461bcc36586c706d208443f489d688af04ac10a44558c8a2f043214451961204ac1a38215038220e2227c38116ea0e0a207cb1502fe103a21dc1c10429072e0e58214886b218c5ef886088671f3c53b89b0881f10ac20c440d96220da414b44098c6a18ec14944058d86100e55386f288031b0c58a410b821617b458743ff8a2a2c321fec6c307150f1e1a58351052e2c521dfc80b077b1f0441d43a1842a0d1c3f0886887372c3c1be838500ae0ebc1094395894e1a3c32641bd91ca06f4475438b95521bca1bcc2270d72) (ReplayFast.packedGroup 6 0x10a42cf43e993d227ac10a434d869a125a159cb0f02120fa413a82b3170e0dea267c4cf162920a658a842f031a105a413c197032a083a08dc11b0e490d7e1b0835f041d10fe214841c886310c421f8b0e9047152c2354821855e0ac4107481b93062614108480988b61c2c1a3480793061f463f3878884f309e43e88b08900b24d446447af8c461da43ae477b8c5e156c3aa46bd9cf63a42171ce511cc90a7e14f82e28d3336cc6e446519b66373a320cd871b3918fe6c38da285c30b846bc417782ee355231ecd3d1aa9186e0bb8d4e8a6334f46a74513898619446da44c385d219046cf42e985d218fc6c442e985c218f46bd42e184ee0ba46b2427782ee0b846a84259844a0044163827682ef0ae412c8d3e80830894042804b032201020bac69902ea05da256c62d12fe089c30085e30959118645284ef044a1af428684c284971dec1258945142e2a2c56f428188c20a02130c2610f5d0a0e1308ccb0506186c67142b984c20ae42988ccc885b144c21644e189c210b2331c5130cc5200e270866290033d5c7b447ff9eaa3da23fecf571ecd1fee7aa8f668ff33cac7a047f79e563cfa3faceed05e91fce7618eda8fe33b1476c47db9d863b623ecce991d5d1f5e7388e868fab39cc74347d39ce23a223e3ce731d111efe1768e5c84fb375413e47bb9bae09f23dccdab1b7d1ede6d48dbe8f6b36ac6e047b39b02364a005c00b1ae11ec60058d6e8f5f332c15c42618f5e098465147af993e32da156cfbd05590bbe7dd82ac85cf3ef47e042db9f763f02041c0831ab10a6e0418d568017020c0058d5a84d70a6c6a040838f5e0b6c17782e7010609ac68547af85363512368c29b1a850ab67df82ac88ff3ec423f442d9f4210b2331cf9f085919567ce86d08ca73e6c36845139eee144a270cf750a250d767b8835c85ef3db417b42f59dfe0bd2179cefd05e5135677d84e109aa3c22270c4e11e2d0bb671082ec85d7387c17542e59c3a0b92171ce1905c509f66f3827c8577379415d42a59bc60a9214fcddf053d19466cd86419b0a18fe6bb863d9ac20ba66a682e184b234ea15ccce10505096630d825905d20b846818cdf0571096612c8d2e8c373324298cc9f196509a6619826885f330c413442ad85f20ab431f8fca855b0ab47e942f985f214c431f8fc88a630ab47e845138a263e2c2988f808a27144c7ca435d86ba3e242988f7e86bb144c7c942f785ee3e1c2988f7c85ef144c7c842f585ea135478642f589c23c6a179c2f309aa3c2a179c4e11e310bb617682f30c7a38ba179c6511c790bb63208e4885d70bac176863d1c590bb63288e3a85d7190472342e585ca0bac31e8e2a85d7194471c42e58c823912171c2e305ca18f471442e58ca238da171c6411c8509f613e82e30cc637d2171c6531c050aee17b82bb0cc637ca15dc6531c010a9617a82a50cc637c2152c6531bfd0a7e179829f0cc637ba14fc6531bf90a6e14d82ed0106341c172429b84b234ca141c28305d60b8c15d8d04850709646984269854a186c134829f05060a6c32a435186ba2c441a88981161d1eb67c183f51f091ae64c285e30d7217623d5c965161916be112805f0b5d03de1138147023603da3d4c221021206d2273c22509da139a2c9c2250092010219ac7a9066a164a3d4c91706291e9e347860e8f4b089403d805f008117ce11285f28f4702640c78249029a086228bc2270a2d041658783b102091e8611d890d12f105161138145023a03da29ec53f0a790f1e1a183c6864f089c193433d867a2c5219dc33b16251e7e2c18ba50b1100263cf8009144e25a4573441988322c52063c0c7019506f60de8b0c889f113c58744d39312134a03cc23300f11e7620c8b148827104c58a441b88362c521cec39d16211e5e00387a88f1300043dd4241848228c23c2c9b3161d1df64ec8b108eef2784588477593b62c423b9c243158d1db600288088ecf275c588474193be2c42232c24b08c914ce11985328e7323b4586473591ce2c32397c8ef1619135e00184d68e5b08ec4bc472b90862c22394c84116110df61be8b0e8e4b089c07b461f846e187a391c22500810e161c28b0e86f70dec587438187022c3a1bfc37f161d0e0e1c18b0e873f0e7c58843a7874e2c421d2c3a516210e8e1d18b10826708dc09943d387a62c4a2ecc2270bb11c864db8b0e8e3f26e4587471d90762c2238ac24b15bd1c3e41f8b088e1323ac58646ed91ca2c32375ca6116291ba65328b148d93002457345a794ba2c522d1c9af161d16865338b148b3f298c58a459d94be2c52062c0c51605030e0618b02882b105458a44af8b462c0a235c22509cd0ee62d38b02876b167458142d98b3e2c0a153c5a1160509b6004846a849b0ed41dc8b1e805b00b42578b0881070b640418ce50172336c66e8ce70b66331c6658cb504da326c2a48c9c81071b241538cc7198a09341538cc50d92020c1368cb7193e0a9430d8269053e0a0c32a829b18622ccc619424d996232d4126826c8107326c0418c9c8dcf05e4371c249043114ae763852b1d911b763ab8bc50eb51b6e58a8aa70d86174a04bc0970126083a1b9cb0d0fda0dca36ccd5d0d26357a219c433161d125e1a7820e819303245814217842e203c25e849685231a2c14846d5921a244c59046d387a62c4a32ac65518890a9e1538cce885b))) (q (ReplayFast.packedGroup 6 0x200658782f91ea62004521892c933f14e43af47f585f2267a368c2f91259138617c84e08a2728243fa42f785f20bda26aca0909a912ae25586d0853f266c14f42e593360b92134c4ab04d2144c6e742eb93360baa3dfc99b0f7d0a6e255829a84d712ac135417784d212ac0bb40838956020a261c4ab04d2130a30dc2690956186a401c2690956144c6e442e1895609a41704277895609a413b42b9895609a415c40b9895609a405c42e9895609a41748da28f67002c3d947f985f2200a216c2f90859198e17c866286bb0be41ae47ad8f5a1fe23fbc7ad0fed0bce50482f285eb282477782f495071eb47934a7f8f5a3ca2229c53f0a86084212dc45307de0ccc12d826c94f7047c3924a75853a2c4a538c343162129ae10888970f82232252fc14d029e083a2e6cb03013612cc2e647a78f4e128c3478a5e94cf1fa44d64a6591962f4c4664897912a225c1084a0194ee2802531cb0301020322530c64d14bf2edc3234a5d897e288c4304a5b9b5a07f46d74a4f962a1b0c55485a6949b2c345548a4b8a121482524caa70c0a1bea2d9ccdd0b66336a390c97b07d21c823eecb0d042a1f740e54a4790361ec41084a439ec63d942b68f451e9929063e6821494771de43224a3784d212ac13b86d90a3d24be4aa892e80ab014c02a88c8939b273458649db887a276a519c2b51cd2392c72a4a318856061c2af4a2f8dea2f1c3794a079016203c10847b1961e29dc3e2857a801712ac3d88a2f1a9605bc503800a945f0a6c005416f82de34e23d6cb131e3a0d4478f44ab99fe042c68042f98f5a2c4a134c26909560be2504cef312963bc2503c26b010506ee0dd81c50e711f7e5048a0704291ef63de85518fbe1e220dfc1bf0e8115362a68551042128b65548ab7083528ae0e281bb0e5d28a606080eb05b1243625780bf07691416282890c944b09e427d88c894432e944684a1f8fda278a509ca131431115650885eb08a928661ef8b0e941f2c0c288846e837f06fc3b345b7883e10722dac5b70b6a2c824a7cb09068e253c10a4a0b8d1628162fc829293172c241a3898a8f972c241a382150f961caa500c97b0dd526064c0872a90cb0fd443249f9961221d44d149f3889a1072020c05f00810a3e34585e5051e2e6c32649ed87aa2c7a4f4c29d1611279e345821492cb1bb44b2872f022e08524f2cb0d1552278628886ec93bf3d4c400892d13bb3d8c7b284891e863d324edc053136927667a68f5e850736b43898dae84c310dc23240b984c202e414149d7868e24524eace551cd105be6ae816f1abd0eb658683ac93a717ec3a0816b0d09274625f8b0d12c6210c4e6c8f90a0e1c224e5cf371e99272638b821484ff09e457d827e83e7013c0f981b6937f0b6c177499184aa18144c8469f9aba1a7c6af49bb9b06362a4dcc5f90d0a05a437e49b78bf21bec0b48684936b04240d749b3885610724d8cdad0e2e36ba2b3cec70ace3b22092c12d024a23324d7c1090705055637c81550de5049e4688127119126b63e08788831f063c0c8820e9357060c0c2820e9353017403c49a790ca2f6443349a5896a21924d1cb09094e286448a49a182aa05c4263499f96223d1424487fb1ea23d8c496495f92be2c324cdce1304f238521d6c5090e1204b437c43ab875a0eaa4ccc72f022e1bb210fc22d043e2c7a4cbc5db0bb12656554851104f6055437c499181821a121e0c3c1163d25c638089709317085430687c913032e6c3944979897e2c0a4b9c3ff12e52206381888083c305cc0f08b2092ef1764108497392e62c0a4bac21506521f844784973849e030a4b8c707164125be75f8ed492db03bc06c86868087010c391496b9daa3ba24b4c50f0421259e06f80bb05b1259658687e10e5e0714435495f92a2256e194870892af0d1c10a87e110d525465868bab0a1223a24a7c7cb0e1d039e32280e70c952536508833e926f2ed432349319ea23d8a496c80306ba11fc32982db09b20bba1d5c3ab163d24ae06c80ed05b1249e3f0848692471c1410a425184a22c7a48fc2491605246631086250421245e6c58da0922b1adc5e9870e922713cc2354911897e146222bcb0d1606144438481bd08ae12ba486c7050df123be27c88d291db128410848eb8e0a142437c48e79606258c47348e9961a0ca410a87e10e5d239e5818511097e0ed2277c4ef08d52396046831f0629058e2bd81630e3d126e24d80b491c717e438186fa91bb05c40ab86fa81d31c74074872a91af0cb419484f909d5235619482150f92233a45fcb1302822c4c1ee855691772c540c388b1885e1052456c7cf151a2322455cb090952284438e48a9928e12a427d87790b01173e3b7887c888311042e74833961e0fa441948a38ed2146a44fc21110ae02d2447c197032a2082440c5fd0df521fe3b4887d8c461d82404c3f507e22182388c3470e22202243cc75517861d6a43bc18d03162082431ca2304a9216624f80b490af18bc316821090a304f4107484f943a1a4434044c5898a2c42423c2470431210e4308865037617c2420c62b0c52084241fc4a1016920f607e883b823a1c9241cc4f3151a201241bc6290a2d20163e78804906b08541a387e310d520ce587871f0e421f2c2f48214906325f44bf8210905f1f0c3c4460d8c1a2c22416c1490ed2189c3af44978dfa2efc37c44318862) (q (ReplayFast.packedGroup 6 0x3cda432c4fb10c90a964cd82a4853f266c14f42bb93360aea3ddc99b0f7509f64cd827c86f72c3c21e810906f62e1c1be4bb5961e10a41a2838490cb29f446443f187e221925d2c0990a92239a35cc5ff0d712e8e4a384a90b012e7e58a8a7d11121baa5cec109044226ac02681ae87632c3c08383b107052e5e3388eb2937736ec330867513752e56001859697272c543618ad11546167a5c8cb09068e1834253891487bf0f7c4c7837d06a30d445894683896e1a0a5c7cb0d1562143c59f4b858bf61a543424b8393722eac4db4af5961a1f8447a8450910712fc3c885d68c9739d44418e7681cf039c57a864a8e732c3447c810f0e71239e473879916052dfe40c84bd10c10f961f28a1316112df6588876717d61df25bdc6a90f1607145d988a296f31e6430286fe96ab3d647ad89fd16a92dde53b8a8896e319345cd864a96df026c05188d496db1a3c14949cd939a23a23b2c7650ee22c825b4c4b70d1e1a02027c04f01612d9e28683b495af2b5c19649a9809e26a25b2c68b0c912d8e03880750c4217842ff8b4e955b2b5455644e78a06139a5b0c5e50e061a2c30f4b5d8c0617623d0cb15114e169a2dfc5bf0f41266e6ed877f1bb1020e4cd808316b6354a041c0831ad52d6e6ae8d5f16c2352a5aacf5915363d6a42cc54310b12d3e40d8976969b2c3c2f587cf1697168c5f5857a9693088404c81410dcd2d1e075821486b705ec1ad8a7a9687014c11881af035b2d8c0d644578a22115a12cc07d04b1103e2078b148a97152c2a78210968313c42354b3f961a1bb45f08734967b052410c4721897e1c8247fc5390ec1120647f848094ff1a2c2f3864a8fdf1fbc5864a418fda2c32507c053035d229e4538b0c8f732c3419482150fca1cba390c79904a91c7e5878a7707d21c8438f85e714811ed65818963141d160e3dc87b51b5a36bc6d28b6f1b2d048e2c181230b011fde11187ad830e08620a2c1010289144e28987ac85eb0bd43d642e585ea1fda152c2a505c90a6e14d8d6a9337020c6b647ad94fe1eb2176ca7f1e790bae175899b05da397a59dc2eb1cb50bce1758e58813f3bac179409d813a027a59ccb0d156d17a604785e8905f01dc41747218e422c3a523ca47161d274e4e98b10908f088c0468149108d2c1e4448b06933f1e444cf45cd811e1732533c80b14cd28065008b14900f228440348238d6613cc411483d826a20f259bc29d16251976588844d0cb909660068258842f128410b4a9b87962a6a41dc35b1075245648a8b08966b1ac42ef86290bb118f6255863c95c31ab457045a1954a1682062cb0301962d240624b338f56258c4aa8b0301320c52598ca7d0b3d2cbe554859e86b30d641ad820e965b2c541b18414965712943944b2994ee2c52593c81b0dd5173e3c586c30b9d2c961ab8b1088a311445864b238f9e2c2258ecee905e52c6e25f867c8bd317a458745e38bfe178a58ccb0d11122aa4384409f813e083a3c2c889162917a61f485e90f09178e2f185d88d071a3c3414b1781d602fc3434b0b832627ca583ca7d157b1abc55e435386a60d541074ae189e62b8204ac09d0e4502460488095041d22ae3e788aa960b2c0c0648b3501952c0628987f695ff393472a4afd8ada2c4201acb0d0ce100ae015803503652bee40b881915ed2a0e76884d595063b9426a4af98ede1d624f3c68f13cd2bde36086bf04212bd60b582149353007c00e80170ae226a201dccdd19b6036c2d98b02806f00dc01d47598eb22f343ab496b9d7e25ac1794af38cbe2c22578ce7516fe39da40ac6230f161d7229bc8150a6d00ee01d81b092bb2c0c4ae83b495df1d545d7875c8e2f142438b88118df22eec37b42a18d5a143c27741b5854220445844039835e00e40da4aed9b2e19d46d08db6947712a451d416d805205b40ad49a9860626a22b8c1e70ae12bae160842f083901a61ce806907492ba658785e70af52b9e34585f90d092b9658a844d02fe106222bc90d02aa115a365c50f0d960e2a571c899113a0842570c89d0a1e11aa56fcad5042211ec2ac875495bb2c3c21e82730c75093606980d5049a0c0a4f6c3d913d919866de86611b2e36824b6c96d04292b6e25e862515b3127405a4283850626c410a42178c4a085a236c1550df211b4290407d80f601f41074a9b87660f24588821313f62a6a567ca7f1e751f7e3ef83e9159d2b5e27b8214959f2c441f983a48ab7156c2ac8210959328ac2434ac781862d040624ac587fe1bb241dc14710752b0e08585a2958325543764abf8d862af65548a68956b01cc0378ab495771e34379477596221ddc5de87748e3f2c3c53b897b0e3d2ae63b584fb0b012ad63b488410ead1c7e3c28bb70e3d2ab63618aa714d12aae08081ae953f1c941c683829537000c10a4a9987fe185a3f5c7eb0f112a564aa8518952703f4548c231035d2a3e080837c852f288c14b477b8f161dea544c97b154a29a20e2c78b0f5d00c61438031018503a639580e9038a08522ddc5ab0b7501460d7805103650a9e25f82a69487034c06a8b1e89bb2c5421484dc88f32c54553847890532c54521836510520d8a521cb15085e1e7420d818b058d20a61638828944310ac4f94a098a9e18ac25d883e905f206c41749df94fa2892496c279140e1e22465ca1d10e6269a400ca2111950be640082f913bd) (ReplayFast.packedGroup 6 0x1aea5cec5c50e59233e5d388ce93f702840458ad68c3b14fc4fd41f59b5a36bc30e81f482eb05d46ae499b93363d7a5b1c013001a2e7212cc011002609623ddc0890d8e2d8a0a2c34903060512175c7bb05d509f613e82ea8f7f1eec3df447f84fa1efa16dc47f05b51f6660087d898ef30047554c0598023aa214dc29b1809020e0418c048577374c15d4c039ad2300a099c13316111f4644387d097bb064c5ee4bc5978a2c525b7c0a716dd2f6e1548b128bd302842f44add803e006c56e492d80ee0224496482f80e620ba423c179108d046e1aa811a94132f6c58745bf928216fa41bc80f14110f1635f897f0c0620da144c7ef05110f0e1e183c5060531d61608b8898e724d449741959606290c0ca8b1e88eb1b04287878b08e92e163c18b8498e301243d24c6f888210ac35d8b0e9577144455d46bd85c61af47534c6d88561052635ced51d623afa634c05f0185319e02685ae921b1e3448648038a1e244a022c09300b2011214fc803053d06ce0d98f58945f2ac43c58a2e8f9b3ac475d43b986520fa43e68214854b2c0c04d83b884d309a4152435388560d4c20a486d90ea12dc4364c6582d61df24dac42b1369318e7a18b11161e3cb42b686d098c323e44674c5f8a3e18fa4dfc35d05ee26fa3e6c7e50f9a1db262ecab10a221e64517c605145d301e7408c0698b71e2c57747f5959e1fd262cc6751b6d195627e8a6489b3331c05c42e799ba038466d42ad885a0bdc23f865505ce13641564b53961e0e145a9837e98af110421488c8884b0f9c2128323047211925a0c4b709ad18463e4886f0e510f2e5a08210879329f458a41359eb23d6c28083cb0792184208dc1350235315612b80c298a70bb47a84bf7843a08622c0ce751cee192c5fb40df81be160254dc9fd153531467348c34989f08fc626c9ab04312fee5fd81ed1b6d312e013820e9893374415d4c479ace300a0bac1751abd30d673f8c0696a3062c0c6820e8267251c09941b3986a3d6a0d8c1b116a206ca622c51f1b192c6e3c88b1a9887147c3204c418caa136261fce571cd130f673f8c071d49173653b85cc89970fa42654c3b83f200141414bfb9b1a365c5768da117f530e675d8a82986f373415249318a3e36346d04045808a1c8a04ec09d04311b463fd8acf12621b4261ac3c90796084a099c347026530ce25286b698630ca44ab8215068e2f643e4876c985f1e2c50543718f9e29dc0934195848a0a1a08dc19502350af615e8370985b2c442fe89fd0ef930ae03f82230dcd2cd63008b34951f2c3c2158a8e950b2a2c5428b2090470844286c50d10450ad615a8e4a883f107c5874c2986461192613c2e30d7930963e087ea8d571aac3568210984723e45324ac7958e2c0a610c303018d307e58a82c11789307636188149837042c3264c1982021c9260bc6c70bb317fc2ec438187022c3a4e6cb0d12c6273260ac5e50c99304e2dd879e94972c3447c8a4a93f71b0460944a38d1e128c323458593f61db206fc0df0b09304e2878b40982312f405a4c0f910a257a3e8c7c50fa122b627d88ac937f10b432a89be981b062c6054b7791122dda5d4c127068d17363e788c881fb03f41ad41f99b5a07e46d743b98b7617342598ba90771302e07e8724916302fc0758680898b17f426242fb962a0b044584133922a12943064119823204ca092c2fb024a08522dbc94714d5111622285b6981302fc2bf4bf197e22c325fcc9fb04292fde43d821497e31fb45f849bf88fe13644df4bf1961a258c2888ab1167d194e32984d8979f08443f3848685f32fe417c4a3797e22f3c51b47f597f21fd2368cbf90da11af65fb86bc84d32f3c5f882688fb32fdc3ec44e397ee138a0bbcbcf02ed130e5e78bf10985186e5e7861a90072f3c5f8880285c32f3c5f882e084ef2f3c13b40b9979e02e228fcbf10a3d0ba65f88bcf05d11ece5f887b280172fc40058d811b2911fe5fc847e89b32fe426c4c0797ee3a52602cbf11afd300e5f88d7c98032fdc74b48ad928e22b25b5c22706711dde22982a08bdb1fb43bb43718bda0dc422d441b962a106c5b5841495672acc59f4bbf962217ec4f58bbe92471c0c4914bff81fe1c923adc54901321d6a20fc10908560df2036cb0f162a107c20d806d07092ff60f68d9697f736e46c1864083eb07d458f46518ca20a925e0c7cf17812bc65788e6097f33eac59c8fac97ef3a2c586888d1d1919866d3866097eb215c3c887608b1316145cc858883f307f40fc8212823703fc08d4bf38f92231a5f8cd730d8a35d25f2cb1508520b0420a4b57962a0b0426e46b3962a1acc2094381870a2d5c1c04025804a084a4cdcf4d1da2266a3f1c7e317c92fae10b847a97d32b3c7a84817902e206410848518286214234cc699053d2b6e2a2881915b52f9625e886697bf1f8c4334bdd84920504114807f04312f6e1a5842b135d2b8e1088ae30f112f5e1ff80c281ef040407b42b985722f3e64d8c9d0a912f261798e6c918f251c27d88c6978f1e4c5904bc588520d2c26e8b6b083526be58783dd135d2e2618f808106291ace5c484168b671ac4359821085730ae405c85b3198d2f0649a88d0977f132c5ee8740977b051c0a5833897732c541ab8ae4976f2c3c109827307351b7635a86dc856f39d415b8e76970f0a946db8dcc8e171c2c30f499b89aa)))) (q (q (ReplayFast.packedGroup 6 0xe6a3d7c6b50f5d342e1748c3697832c2449a8b0f14ee28445e0837101d1342640d8b0e9a0f2b1427f4d0589822182681c9710489010e02c804299171804213459b961e04242cd42618656098262ccb09101a2e424ddcd8b1b4e26ea2b8cb111446322a08cc2130ae204622eec0710bb90ba615c84ab1aa6311c6c682e918b209a262dc85718b534061578b1299ff025c6334cfd8c460a3a67dcb1508560d1420a49958f1a265267cc0fd1041045e087811714c925264a4831f024d33de58983f306ae1b4a67aca070fa12cae43a8b2a99e706d43944ca18986328262acb0300be3152678c35106961baa677c0490e39333e4a3853c996f2c3c1a18597135d0516589814510412ff61a68cce8e1b1c343884ab396260d0c1f983d29127392c65b483989ee2a42281c50308d51e864498838858f0034163804d0e451c2658689590e1116661ff85990185194658687ed15650f9e58983f7069a1b4a130c3e704c118fe16087a0848b157466240dd9606165c1d5802f048a0374143451f91122c32134c2b90956354c62385310a3e18fc6c184c304d22ff43284ced8a9202342394ceb94be30aa674c4a714c1256e586815512b52d365a68b0e98e72c245088b229523251c254857e88732c5453b8ce8845f203463941f3845e07ca11ac3d9046a10e238ec109152106a6584894709521c743e081a88e3b14fc3b7884108a604c432241a983521c72674c81b0b39334658a836919a11976080855e86df2c4432e844d06de1e72673c36916b933962f28c8c8b1b093c2c64b778f56065255bcab7161923fe3c686c311fd25fe0bf8d968bc3138c3ed457b8d862dda136cb0f0bc225fc2bd425d84ba09b22c8c78d0b211ce60b88c9511b91c563b887148b231b0443c42518e7223e42c8423d847a0942055c0ab024d338e3c082aa9503221454088f7178133864f386888f8b25f43e24cdf93ce191a66cc68f0c9122be45788b513012ba653e88d681d32c243e78a77164603a4250881b15d11bd647b86f499af2d4463648ab9612251c4558b0899ab2c345588a4a969b2a345a64c138a721dbc2648c12843f087c10c4c138ede304a5a6cb0f14222d32669cb150d6a29f443d4cd1954a174a07bc17b01ed333e10785b101ed33364a384a909052cc63b78b3091ff1dbc47f4ccb961e28442f0898508652cbe58a86c3165d2cc622987568e2b251438a46f591e60ca425386f484ff2c5435a8b3084cf099c13f4cc980d6019c6644715959629cc38a4cc9962204841d14ae18ede14e423945598ab22b824eccb111e8a12244ec4cc58ee62c82467c8d70652233a411c2fd10452fbe0a58bee930326045844be38d460aaa41ec18b10792f367b5835c8deb14ec323428b8dea1bdc5e64281831a164a133c281051502ae5848be3112602ac29b8266998718f436c8c4684c71e3413146a780fe1a9a63ccb0f020e157c0308382932f051c0c5811d18311cb63f786ec83cf079c39645f78bee265a634cb030296051c107809718d12fbe0a3820e8e5b041c2af46a78292093c3fb40ef8d4e14ec07580ef05561cb25d8c98714cd21ee2cf8bef0b391f4e3ab8bb10eb9192e73087d70fa639d473b864b1cda21ec1798283169f36dc15d45f585e631e22eec5f50bba2d3a24fc543093d32ee01c821297c30ae465d4b3d93562cf21fac3f51625231e5f088c699833a0c3ec429f8d3219d414f4cbf8cbe393265ec7cf083d32ee31e8c4687c70f941f18b2396461c72422c7cf108932e65888605132206fe37981bf0df532de730865f184d32d65888aa70c0a11dc5248991037f04540df4cb386320cbc18a4b8b9716104a657c29d16251c2628887088e831d0456b469d86521a7415549798d861baa3a0c7c9100106fe3a081bf11ba08524aec97912b930a6141800303f121964a38864887310e46144bd78e122f64290416582ca2f5c5174cad87fe2c12556c3691559325e1a38c969957110453e841a99531e2c35488e28bab2c0c25f896316ce239c2ea854a993305fc1588c991041329e05d8728876b142c1da4ca59f32106c2158c62994705fc575491192c6244252ec7ed12c62972650c6510ce92d9e3c8862d10ae152c5b34c23897a216227cc4f91845327e1d68976824f049c07488d0993b020447342a5811e0a9204fced1013d326e59d8e6c99330ce463847a5832e1e9264bc4b710cd238e2fc870311c523be47c88ee92ef0d1c4ab84b7134d12b62568210884f215c4bb4423884e108a64acbab0df9324e09e8c0a892b2a9455b8494992317e437d4c6189ee318207ec13d01f9095642b8211097a1e2c12a47c58f8a1faa647c29d1611323635489230dbd024611080908bdb110453b841485df2c4455285ec85b70b6c1774c8b962218145fd4c898bf61df2643c6a90f161d7a048c0910dc5321642a867c916322c410a48e38dfa2eac4714aed82d6168a34bcaed186d1a5634a86971641127e4a3849f1571320e5ec8a4a8a6713e4284853299030bec5c6849498ff2e3420a4c7d8ed6267a63dc0b90a6131e67368b9d9d06301224ac2c109291636132858c8847108c52146098c122e723dacb03097e1e643da4bfb96222ac43f68b7c8c7f360c6c5863f17f530067608ed48e5b182c3964ba78f822342156cf5f05592b961a2842b15c90a7e6c184c30d322ff414f46bb863e) (q (ReplayFast.packedGroup 6 0x63e160818f06ae050458783dd0852161c2818ce7036a2e0c1198c2507a625dc1588389072e2ccc5da89a505be34620c7c3570326113414285871a11024658687490ea6150c29f8a23053a2c240c7821d154a0da40e585430a7e2c340a087530e920a74584818f055e0ac410e8369154a18fc1ab826507320abc15882650a8614fc40c8b0d02821d2429c8b03053a2c240c7821d06d22a94511873d0e9e1ba41138601064e0dd44108a1f021612dc1f48221009a10bc048871703710e6658783dd0b0e0e6436941cb8a4613941088c4f0c02267408581cb143d087658a8357058222ea0e5cb0f07ba0d0c233418f961a1fb440c8a230a7e150c39e874f036a0abc158818f0f5621b40e58a57161e15c20c7c54705620abc58687ed1032288c29c8b030a7e150c3a485490e7a1d3c3a9814113a62a941b4840d0c7e32e43ba8601062a063c37184530dd2117c18e8317043a148c5878431125a0d2c2c38b53088a112c1e049d385620abc5868a57161e15c20e5c7ed14462a941b4840d13a61dd430081ca91c3014c687424985620922417c38907a510e658a888908710926124882f11c2050440c8503069a0f7429c8b030a7e150c3a4873d0e9e30941e9882101fe295c5a4843d13562a7c65a8b1094af2c541608bc491c331b41a68c251042089c2cd86e9161920be5868b0f049220bc14e8b090f761ba2417cb1506c60b0445d46e98a7e150c417424990322d8c0da853f0a861d243a98249162a2c3455488e108821ba440d843d161d238658681b50492151c2a485391606150c3a988e1161e0d0c16180130282086c4d589af0c2a313405e825314ad20be503845308be20ba0e5c45f03952d8e588853f0a861d2439e874f0c0a2d8c587857116192d8e5888a230586004c5b18bc5196b0da465a4bc5962a099426e4b63978a10345864a579a4a0c52470cb151a2a1eec22f42498a92004414e8b090586004c2a187490e7a05041ab8265161a23841ee8b0f085e27cc695824908be17fc69648e1802609945868357053a2c2416182a90a861d2439e874f16c610bc4f98d2b14ae117c2ec85ff17620e2c0b0850911be23843d64b6386ae2c2416182a9000620643a485490e7a1d3c0a08ab707a60fd45b18b09028209246374b63961e10a421f89f316c60e244db88eb16a60d1c4ab8279066a2602696c38b07fe0b1a3d6c347090d09260088539160615243d682c707fe0924229882f8fce20ba023c04700b21c8a673c10519cd33de5098cf69a572c5413284169a530d5c5754d2397aa1ca2626c221189934361ee8ab29a170ac41644c83825214b24d6c32f062e0c522c6c2b10b192696107834d17fd206611088190a722c0a40cc5490282093c10c818503062082312c603071512c643a89a489332c2449a8b22816b126425880b48a8b281c4d6449d897a20642a28625093a02d25e5c29d1625168655285a11796169a28cc4bd0a310a263c0848084cf18ac41f406380c6099c1444c7f961a142447c8aa91112320c58c4417962a31fc20b4ce7961e084c2cb8d2299bf181c09086f299af251c2548a11108932f642086448f5b08843d64ca58f16146a3cfc79f02462d1a651cb1307e60d5c1e94ca184f232f264bc8d1022e1472636c29d16111c3e584870f0e55276e11889da978f31b458a4b5f8c460a445c28bc689ef14e427b89470b562526254876f0b15247e1a58b0f06ae15c4586481f898212fc48f80c285370a6c6ae808304d634e45af8d5e82cf0c844a440e981d22c3a0b2c16702c90dbe1b78b148d4b20743e4881f19bd03be35280ee9917329458a4b3d811a2cf2134cca104d1313e0388c8a8e83251c3a0409182f2024210dc21b189d290619887ab148210d2510c17f14410ba61ab8ca285c30b841744c9580e2339a640c2e11a1531c666b8b1486a70d4c58a4c23811e325a5b3cb67160516964aa85a48e1b07dc38642c7831a0b1a3f5c97d0fd52cae5958b088e73055c39c422f910a08ba131c2631605265e1b089968c5f18bc61148039116200a637cc81162930961578b1297cf0a7458949fb814627ea2cec42f18dd137e4438c2488272c5426f841289cb2c543748be70b3909862728b1480f718b4686404380f6010a11cc23904c12ec664a86fa8b331e542cc4715942e1c5207bc34f01ed225644a8bb095cb05f463847f595ca2c5230ec88b0c391436445850c866b252c19a45a18b422c52291c07301122c5455285228ce72c3c79787f48a07288c3398b1089d313a42814833961e25ec53c88329a4f2c5c10a49e1961a2ac44f0487b93ce0a4a2f8c87b16290bfe17f872e8b372c545a882fa84df2c3c21e8b0f04de166a237cb0308de141c2f84b5996220e9c5ac83a29a4b0c7418b83aa8b4b1eac4b185a50629348e1398b5299471134651499d80e2322c300899d143d34860c786e29a3f181c1d142498d8e1e5412485ff071534762ef8a3a9a372c3c1a183ab089d1c3e5cc870e9a33016404a4b3d84462cf268bcb0d1562142459f4d159a2a2c523d3c76f0c461e9a68acb2f17da293a689c81b1629344653c86ea94332c344aa8aa50fda226c4cc4979962a2a9c4bc449792e21aa424b4a15942a2862507c223085e061c5074d0f830e10bc0284ab7956e2aa420947eb8f861faa5becb1114462df2686c6cd064d09c6587821304e2) (ReplayFast.packedGroup 6 0x34dc2a4804916a20a042d78ac507fe0cd42d2896112a6063c52588f70a761b0c05680b7161a34dc05984030bfa1c9c39d86f70af605840b48713161e193421581b08a770d1c19488670e52268c50d82790f9e328445b859d0e2a1d941be853b18351f165e58b088ecf2c3444482250f8a08941b482cd161a34dc2a48b1306960a7458484df04221fb451186010ece0a045108a988f8b2c3c3e2821116260a746658b08899b2c342a487ab066a1334584818f11f222d46a04d23802600345a88cee8ba32a6c1c1431d863a0c52030c0610abd00de01b85d116091f2e1a38d230f95350e58483e50952120a6a0c347130134fe2e385c1131534f65118254934b21444d24d3b912a084269bcaa5161934d6035837c9a6705fc4d94d3190ae31f2486cb030a962432647c7cf191d044658a88891552098207cc0f902220d943924bd593ce188c3b4828f042a129c1ca8bb38c8e042c1f2837c94f3026c045878b0c0a16ea458c8b116291d763ae8bb30ebd20ce1ee81390da517a65878a7912f620cc10a8bd50bd134be4be87d1034e299a696c60717f5274e4e988609a5320344bb41238952048a692c163024d18fe1f9863e8c6318c43694d19914e2c52661c2110bbe1762603c42f083b0d5c20e42e3986a301c57882e289b3296c5aa427b9112277a106c7990bfe09ea04ec01300220272104c4d9198507de106820b041207dc34687650f2d34564a38b2a958b024c56287229a1f06d4154829d06d62c22324c441085209820e9c1d30c910dae1a3836b144612dc41a4d09962604e46514cff855e33fc4104465863a1192682c36518152be62a38af8820708c40814ab98a8e2ae2671c369162911a655484690b4d33860da82a914b92eee5b48bbb0d053336039806f1422128465e441396722a942094cb9853a2c4a2e7c4530b9d0de62ff837884ff2c54444827e99170b3c444841498c73dac5898b1502fe3e6419e8c630696322a458c35711612f5e1ee8bd6996b034401480b0991326ac2c945a9897e16a2639c5cd191d31b61278b3c98a329b4590404f819e013a626c29d161130ce6a586d91785304e4dd8c48958f30ac6cb4033960600cc6828ac6904f209c1424bf797622f8e3c78ce2847f08fc5fb43ef87d60fbc58f4bd7869632825bfc6070f1619f2560c7ed14462dfa41ecb0d0fda2b021b0c36110791f5621583450f391f1e3e387d515e239b2153c2a7160525fe6dd897f1b491c8651187208a630ae429847118c3a190a386c5110b53258c2d446118c222c22293c87310e21c3429387108f971f2c5844bc5855e0ac45a8403380660cc456347cb868e30cc3e544cf8582133a5e1cd53188d0ed6581854b076a08425d6cc49030e370a43ec78b10f92e0e025872297032c0c1268b0494d32a944448a6896eb0fd41f986230d012d2e5a58b0e96c729946474b6192aa1f9c3764a039b4a36ea4ffc9ff14062c82571c2e718752aee2fc8b6094f7398432f8c5093fb2c540c988b08b77188c670458b89f6162a27ac5bb09e916862d08b1489eb1dac27a49d381b221aa4cec2a91625256628889590379257610a89230a121bfa47ec78d0a220552478c4410e7922c658a844d08250ef64a383bc9033261c3f4892c8fcb110421585f089eb13d42c4477587ea0f4a3a7c6c3157507be1b485a080f307bc03c46458952191239ecb3915521e72397c889111a2f1a374c37717c50eee584876f0952333c4a38533077e1f244208c12876f040453d424d849a0edc1dd8a428cff220c458455396061e442a9895c8c870844503862e8bb324642ec463f86861b4a0e9cbc30c8500e643081d310d10056080801516a210ac01c42639606258c13141158df6045437945e3962605042814587853a2c4a21fc2c1087d14ce6668b088a4722a43bc84fb175a2a42272c4a118e512ce2548454895f110421588910be1119e3f288fd0e5d112e259868f064910c64fe8c8880b7248c19485330429009602d802487d3142447c88f087872c4455887ed0ef90f06581851112b21e342a984ae87332c0c25f89630f32144416c432784ca107216fc3c3148508b61168464849308443f38ae2837317fc3c589231761064658687e1167d063e5eb8b0c81230f941fa83d28063150c018404d8dc61e8c0c888208063013458a8b0d0e921cf43a9818f155200c468a845f044e17fc37983ff0cfe2082018c0911622092458783dd06860e6440c818f161a02445888b0f05521ed429c873d0e921d3c0a0850317060d0c1ee854904660f045ba8275161206d44bb83470f56269c15884c10062080c129823f064e2c3c1ee831d062e0b7c5c08d1b01fe06e2193cb33059203fc19343c1961e0f74048837b16210e662cb8109089d0c9e54f86d283733464410418f8a722d24581404d81222c440268193089a34a2026c18f01222c441ab8b0d0e921d3c0dc829d05820c9c11385d90bc6042c1108187085e06bc0268820864f2c2437488ba843b23ac1a341cb96722aa420941b981222c441ab8b0f085209241ee8ce704662c3440c87490a921cf43a781410a720aa4581829d05822c2428181b5170625dc1a387ab1666269c15782b1063a0c5c26082650062161c129823f08862c7c1f586d2831f061c29c8b03053a20640488b110a8614fc58482a906ae2c3412487490e7a1d3c0c7881b05f5))) (q (q (ReplayFast.packedGroup 6 0x202c2c787e71142301c5888357000201cc03b80890f6a0ac413282e100020ac41328b0d0f6a2e94554829d1612202c3f388a1180e2c441ab82c108521f0c2ce84490886011c4a5893d066a2e6418a848713320cbc412882b068e1e2452c810f079a086c4f6410f88520d5c3b7810f028208fc1e983ef04561192087c35702c2132409f866b1011011e6038b110582000415883570f86110c214859d04ca2c343da8ba515520a740238b0914d21f02023c047180e2c44160800105620d5c3e1842915520a74584880b0b1e1f9c450876f021e24b452c831702820f4c1c48a08862f0d5c160859d174a2c24254868b02c20e241c1810b0c9a188a087c80b0b1e0e141c4837d02160dec2548cc2808f011c160829d1612202c58687e71142301c58883570282140c11f840315e61eac599831d062e0fbc36940478ede2c242548b0d0f6a2aa4405858f0fce22841ab810f142e011c55487e711422c244058279125a2cac52c852d190633d2023c385105e2c244058b0d0b1e0df4085847115521f9c45080010c4e297c023839b00061934296868d133229344b0848085c31f044a382e114d22cac52c8a3d0b6e200421584fd065217e468282cd06ae167456288d90e1534164108a5f02022a7c1e94cf58a1220420b0c6d31986297c0b0881107fe0b1a661c68b0c9a189c3694c958336297a603c895166e2c224f0cb0d12c627825c6c93d125d2bce6038b0c883f0f7420f447d954e11f2403c6b511451f0e2148326873f2c441cf8b8d0745163e3e18806854f2c0c25f858f054d00964a385cc8047009401180ca856f0adc5794c778db231ec6214c678ce633ba549cb9d15262bc65788e68989f05041108218986f1b6462246b98c5a1ae2601c82116252fe64108b1296b72c3c1a183808efb2c443be843117f103d607a80f10e15082e1058c4718062d6c2984c23961a14445bf46bd8d7a3aea604c6a90389301e4aa84028dbb003436e4c0598be2e1c40b8be183da2d720b7cc4702de02e25a1c43d16852f2e05c8529198d13962728b08920f1dbc28d469d91ee1a5434e461388a61dbc30946d58daa279a481c773120e240c10a4baf889a05fc6034b7f961a258c59f44b38ef212ca5bccb13053a06d44554af990822be2395c7cf126a1caa5b9cb0d113a20f25b0c9551a512d766cb8c428e171e2c379431993d61a843854195863206525a3c38316e60dfa3aac00d0d861d5259dccf5042102e605c8c4718062d6c63d4a99916a30ca546cd390db22f82456c7cf151a231c456427d8f6609f2094c169025105de45a817695273a146024a8f9d0a31da3ecce850fb128de7418c768f8f2cec3e34827967639ba179c2f30f8d0aee6dc82ba902f36e461b429b8536363a360c29b1b21002e14d800a8107020c6c746418106364231ec083001512ae51b8640857328dc6c6420b857218f20fdc2b9095502e605c863c809b01fc026416598ba05920f8c1fb03e2082c584845b101a26020abc35102ad11a62348b148d57209c58a41ef83de2c522a2c6ab1985095636086bf04a9092640b824885c302242a241b98d6206e2134c2e104d129ce0448c4e8bbb1b1c2ee43c7878e2c322d7c9890b5d29a61ed8d4281f3051c07c483390662c4a1bcc62106f102760cd809c94433454584463f8c7e2c4a4fdc13d1a09274e08e8b7e92b322645b047d58faa2c521dec3bd1611204e4ac8b0c876f05ec1db446788ce2c32218c43116210a5e14b8b1090070d1451046ad8d8e3252273c08b184510ee44584e680cf024c21d4015801e0052031c06700c518be407862e8cff1ab4401458f8b1e19fa3f5c81311321faa497c80d125d25ae29c8cc6890b12145864965914a0a8245bc89712f109f62c18c1304f922d605c84aa9127365c33a8a028f8b2ce418047678a222ac45bc47278d5201d431485df19291c8e18180b08d072c343f682fe8ce71104215826089872224586429f89860a7a32ac8931611189679787f1160225ac339457b87fe2ce40c7443b8586319a094ca9102522d1a1e3c8f90226063a0abc34302ae0f1a087cb090d6e21d41a3843b0a42044c087857e801b188c006440594461a0a163c011058d055e0ab82ee801b2c4c29f854305620a74584857b036a003458685490a722c0c52a873b080a1894108836909bd189615782b1044e083c67f82c707fe1892202cb13053a2c24006853f0a860ac42bd8a530e76295451c83690a722c0c5868549112a251c10889fb080a16be3008296880b0abc1588227041e21dc14e8b0906ae101451087270b5d10165ae8603176210140b083ff1a1e1c8c46c86548e4f2c3c27e85cc8af70ce41138d3a899b116c5908a1b10d50036511800d0a8614fc589829d161215ec44a8211044e0da469b8b0d111221dc1588339055e083c23d8a6914da29cc0da8b09128e2c343f68baf0a8e152425485f708e2100c4b08953099a2c841ff872309fa2a442de85c313151bde05d8c088b3b223c4f9457b85522c4a0f3c17f03cd14ee04882af17dd07de3c181f6801b003429d8b09112a114a29dc29d162500361138b13001a2082201c9d312c90d565118b69052208520d8c821015f014c21780ae816f0a1c3d58d06815f062c54940ad86aa2a3a006c1b50f8a2c4c14e8b0d059a1d9c2a78b0305521fb448f80af015a02dc4448013001a) (ReplayFast.packedGroup 6 0x1e92312cab10ec502ee1a38c310176269a20ccf991dba3ac431241c983a2072420c40cd9606033458284c1148124e649c8b1282ef05dc62346f18de21bbc0c744e589c61fc2190c94b06421392617c7ab12aa31d25efcb091c962f7a258c4b112ad2d664b1843495732ef455940c992c621a2052c7ab12c6169405280c88e5b2ce43968b5888ab12a422a4a8b962a2aa413f4939836a0a74455421d9562320c10e48db8d523192386ce5514f63a92376c50f0dd9187e1bb861e8b5b16bc32144d5934e21cc43886a91516236c17c44b5896a16b4386449792722ae217cc9a710e621d43f684351906125c28483b084033cbc7cc8ea71d823b5458e8acf05f23cdc26a82011da110de32f8e61179233047cc8e5514f62bc43388eb10c490fb61f283d287b32d3c2fa432b87aa0fb41e9422d87b210dc195822c94770f6c1f283dd14762c2256cc62b15b122de3938a7d0be6315c45b423d87b60f94617421f847a087a27bcb0909ee04ca2face4b1612398432f85f48be72c4444a8b030d6a13ec22989471292035c58283ff0be621041b48a0718af02a442c4c2f961224d462c4be7941a09025efce5514f52eb63c7845a96ef281c1d84b738bf616ea5a6c26704210c662fe831889eb14e405084f495e328dc5788a8e8b8f33742e38cda895b2c244a384ad01bd0ec61a38bdf042909c6587842b076209c2445ce611936222a1d8cb0f08560ec2585cdaf0e2636b215bc021003e0ada2c0c08b011e16024e7c0a3014e1602469c01700320ada464c3290c19222e5ce8cbf0975206e40d8110905b2c4c1f9834310651e5e2618aa912b51cae3958b0881b3036465342019d623aea04ecb13033208040a4824f013a300a3b1cc830b3202ca38dc64112fe2eb2368cb1d1f321b4230fc71b0c3d1ace558850f16e519e63b187810e021e5a337ca131945196e4cb8651859a2082307c4f30c1a23d4646460d89e6222c53244df811e029c67240bf817e2f9c5a68b08817f2c3459b8b09128e02fc29f80a916260d5c1f98833036a12a430886a9001a19e43b5860d1612251c254861106ae00041de87c109be043c51089cf05622ef449186ab1761183622986030bbe183c4918493176112b651081938f82114a05fcb0d0cf202a40c98b09128e02fc589860d0d5202a458983570cf2064c584882d095a22b41588b0f076e1672306c6a9156220b464188eb194606d4509860c8b3b0ce4401419383261aa2256c0a905822c4c1ab859d08522c3c5bc440f868a2c2a0c9cb13105a196a054c0a90a7e150c588840f185e02a429f8b1103262c3c5868d2f0959103e58a86b506d22c34123cb15154a2e7a0c9cb0d0cf22c440c986a9190630bc0548547156223ac1a387ed16260d2c59b800d0a722c0c29f8549128e13ec3b584c1095206d45c88cd70e52262c1f282790f821bdc22982b1044e177c19c860f00da32cc419842507da0fdc5bb824683272c4c0548b11001a064c113834b055e0ac419c8c70832730bc05484c116222c4c1a581b50952003460f8b370a7215245868b0304ae150c4a384fb08a60bf43e088c918ae1ca4655884d0612223c06188270f3903061548b12815302a43548c2f128e02fc5888679161a320c55888eb0181031e53e888911a503064a38b37036a262a054c0a9161a2c5435a8c2f1622225426087ed11122a945cf898901822c0c12b8b03128e13ec45489490102035c05b40a9897e30bc5888b4d185e2c4426080a90d8a1ad44548b030102251c27d894901ae031c06687ab07fe194418486b281531304617894716262c3433c882d16062c4445480810ed613ec3f6840f1606095c2608889154a02dc05481930cde1d7a207c94901ae031c06687ab07fe19442074ce981ee33fa661c115042905be6a9816e8237046c4104c839562220227ac0a309e931964b88bb09883283432343f982a23192123c3f507f221aa0c9c193048d30de35a8b14985f2cdc58444ad897a12b2123c247174a08625c6c06717f9231e4a38279118e2892585c2c108522c2a13ac27904ea1c3a5adc2fd0f82233a58fcc35151d250e4a188710d6d20be2a3882e95d32224574482f95aa20ba549c549174a1d5a413c3ff0ca10976224833304b912ee72a8826818312ec41140bb818202ec3234a7f853a2c2252ccc4518bd209e4138a9288cb251c2324a4d85ce186a496c3690db5183e06088410c1d196e58983570cb502fe05f80bb08c90bde6208f6b05ed17a604780a1014e17a23e5c7cb1611125e4b08953092d236e3c7878115090176581805d019e13fa2c7c80b0b1d13c62f984f111b6234a417c89b17191b264b086c890572c3c2cb8b5a8c2701c40398612904b352c54c861b186d132e1a5835709962c3a336c68f0cd91f0e63d87898f22331a0f6c1ed170d19ae44288d68b1b11242218b1e8b17284453f89e719d20852296c3b1176d12064498d83137511963b5858a87132c545a88c6e870b04e40b6431793ce085425381d284570cd42434047853a2c243e08b0d11420a74584880b0fce1e240238a5114b21e2c3118aee82c3188c6174047808e2c3445087e7027e2c0c14e8b09101600043e08317044605842c6822a862f31fc5848347128e2602170c76919f908ae3c58a0b0c4505863138149185d04fe586896313c9043e1f28ab2808f2c34554829d1612)) (q (ReplayFast.packedGroup 6 0x24e45878b13162a0d2c15882af01ce223463840e792722c3458781c517b62c4c14e809d0fda2c541a581b5156232a405dcd1716120d1c201895f13461dd2054cb13053a2c2415881b5013a2c3449c8b0f038a2f6c3f68b030d520c7c144888915a22b2c44a83e7185e1694054824705aa0b5c16480bb02020f7a05dc2f90e4e2c2444a8c7f161a22243b487ed15621aa40738769161a043c4e189c7195202ea073c2df014e17942fe80b30992039c28784a10a290f9e3938b09112a31fc53e8b8f05fe084445e88b31172128423e84da85f31d3433f884085bf2c241a382c596121bd448a818f094225a2144cb1510ee2d5a054c939161e2c4c1ee882d04720a7458482b1036a2c0c18f809d161a2f6c3f6808115621aa43d585a505860b14164834d07ce03fc1958a23089e0b7c6168b0507fe063c054886705f221cc1448346838b2c4c04e814712720a744108b09044a071439388950c850f4632982da86df02743b486a9001a32920e2c3d1055e052c5878b15177a31c20a8cf2f161e2d144ee835d12b20b6c216813f8ffe2b3c2448f4281df3cdc5a2409d927202740e2815116262c3c3b4836f0d6a04fc49c8b0f162220b404e80ef0c7e2cdc0da89f9161207140a8836f161a29f444484f912c6106417088e8827f188c42387d281df24e4587809d038a05441b78ad101de2c4c49c8b0f162202740e28151068611345de8d3281df24e45878b11105a189c59b8b09161a02740e2815106de29f40888aa90a221e3438a88890d6a20dc4b18769027e2c6457a87e711ee208c2ef813716e21bfc077892288332c34554436f962a2c4c5888343055e0ac41b78ab90d55054658685110d522c3c5888963166e2c2420c863f036a27e40a8888914fa265455484f912e90546586850516262c3c588882d08322cdc0da8b09021e2c34288878d0d521da43d2875102a213da282ca8b16262c3c588882d083218fc59b81b513f20ac41578b09021e20dc3c686a90a1a1e941328505110e0bf44208d1c8a0b14444b18b1112b62ce43ea4419962605243d2421f9cc21f5c65f82f2838b2c4c49c8b0f1622027459b8b09043e2c340e28b13079a10620e2c63f021e0dbc4448a7d09f207121b7cb1107e60d0c58a888f06dd106649c8b11161a02743388b13043e3a6c1548b371612051c4108763111229f4581805f04b602045878343046a2b941848947144a2e041c0421f96062c4c10f8dc3049e0abc1588b3c843f027474d8b1312722c3c588882d055234e41358cc701722cdc5848b0d0ce23dac20c888914fa13e410f8939161e2c44586809d0ce23a6c589882d055234e41358cc701722cdc5848f6b0832222453e84f90a0a28540e245059d622c4c0a38939161e2c4441082af02963d142448edd1e5e2c3404e86711d3620b41548e611a7209ac66380b90c82224c2c18b371c961efc584865f0fae138c62485f50fe22c043fd8f6b083229f44448b0312de2c745f48f6306ba10b416d8653177a2d4402184fb128e289423e8ae9000620aa10fc10f038b13ec0da847d0265027604e82a9162506460de8214813b2c4c04e8847043e064435487690c461f4a0c8c09d12721d2c587409d843e2c4c58886a9063e24e4587882d0ed20d0c5868a8b08522cdc1608a2d161216940e2878d0a2223f441b8505036a0abc158809d0c52189c17e863f13f225d204ec7d3013a064469541c592722c3c10f8b0d15162c443548b03013a07124f2c7e713c91c365848e4b0e191d2e3a58b02988f257c19487ab17b232b42904b7f96022c743fd8be90ff23d8c3fec2db06ba194a176c2ed0ff92d1e1768f52959f2b3c3fe4b45959e3d4a56ccec11dad1fce75f87f28f6f3afc76b463d8c7a1eda005c00b0f6d160e31e858294e7002c2c147b38f66160a3fccf970ff1198e7cb86628ca73e5c3294a419f321fe24fdcf990cc525667cc8652929713f42354195968a06523cbc7971619132e1a884ca82cb0594586492d925a2c5234ec8f30d39250e09c8d0c89bf250c58444cf899e2c5223ec76909bd107e20f8b0e840b11f458841f1840a07c22ecc07501121762486c07514e5177604485dc8e5b150c56c40ad815a2c3a18cc5e706311ab65a38b0e81f3062c07c45af8b5e2c421dbc18b13f50d264ac8b0c864f0d241db42b980ea1ab2116c20b057106462888aa90a1a29f44448769027e063c3f388bd1082137c0c8421f92722c3c5898b1106862cdc584882d0e5a31fc53e8769036a10f425484fb128e137c308898b165609e45ea409d96260d0c0a4832b055e0ac4116808107e60b04214825d013a0c9c6598443043d1d2e58980f700ce2082396c939161e2c4c5888343166e2c24416876907e62c3458a872d1d3619c43b1890d02921d443a5873f036a0ac415783d3021e09941b7851102a213da486cb0d0ce21d8c3d2c6a90f1a14e448344199cc22c2432f8e4b0c7a19d46cb87b708fe1f5c32084188ec72c5449c8b0f16262c4459b882d1a7209ac31e8f6b1606331c05c86410ec61a9c6e147638b062c2432f8e4b1cc22c44587847f0fae1fd420cc4e3112631242fa84188e5b2c4c49c8b0f16ae2c545e28b128dfb1cb41d24041858601020a8c5e50e062dc40a886fc8323258c3b485110f1a2dfc0c887e7042a259c4868a290bbe193225ac78d0a7212d2052c05f014a) (ReplayFast.packedGroup 6 0xec17383dd0a5913de5ef8a3689b72c243e78a110a6513563c58b0d12aa151c3118adb02c2241c57d8af70fce0d2424389990dca28ac4b644b19ed601b224eccc708db14e43c884458a0e16ac2d440099546002221bc78b0ede1eec229851a885b122c14944198b2a0fbc1e943f7993e2c321f3c0a301162c34554845f0a120eb45ec846c87bf1864255436f89122bf21aecb110fd22c441b48b111446081219fc605144612fc3cc845c86572aa451187ed0c0a0da44f14323869e208217fc7ed144606d427342f996221814511847508190b7e5b4809109450a7e6c1869915c60a7a16bc1fb18650af658a8aa905790b1658a8aa9173d0af6444859e855b0354581428992de3a6c2fa427f92c612c2133c4df091509165868aa90dd90656442819482a33aec04f8be91ec60d743f88a8316023cdc1768f4d05590296797806d12de04d458e86d911a602946218c3502a106565588194838b10dc5864197851a08520cac7ed12aa0fa20a8c6990d7a2a0a08dca3715e2197c57f40a59e5e0292019c033161a221408d8151162a2b546694151961a00cc08d8151162624e4587834b02cb0abc158831118e105462ac888514fa1274556411b962600cc58681510a8e046a02fc05f141a0aaa0a8cb1312722c3c0198b1106862b5415782b1062231c208dc22f053a2c22073c2ab163103362ef8b70817f1fc46008b7e81771fb44f040a99d76160461e40a59e6e054204ec5f500db1f6c4b78b010da100ce5868b13013a338401982a91625017e37a85e50dd22dc2019c939161e2c0c04080330f560274586805f162a2a9435a8b9f13122c4c14e8b0900da20b42f9406d92722c3c0368b03010200cc3d5809d161a017c58a8aa5111209fc56586b5173e2c4c14e8b09112a29f44a9896105620abc0da80a509f2033405d8b15161a2a9435a80a9173d02ee05f80bb17f903365818081162a2c4c14e8b0905620abc0da8347015202ec5fe40bf8bca1da453e86b510e60af436f84f310822dc4350816b0556091205dc3511612089462a8369098202ce25089a701222452054cb1513122c2444a8bef044a190a052c06d162624e45c68b0e80733cdc1768b4513ba1fe43fe403396260a7458481b5161a027402f8b15154a1ad40368b0304ae24e45878b9f04fe222453e8ad115961da405480a5061213e401981390612222414e8b09055e06d43f68b0304ae189c5f78c69044a130417f8369007221a415584a1068e0ddc60a403386a222245848aa50fda2cfc17f80bb07fe23dc47985e5006613344e289bd0c3d02a602f8b15160602045868b1305620abc04e8aa50fda01b449c8b0f167e0ffc2d8859317f9029615882af1719017e49c8b0f00da2c4c58182af0562017c05282cd17f902965868b1300da0ac41578939161e095c04080a517f9017e0368b03013a2c343f680b3154a222458981b512722c3c59b8b0900be0d2c05f8b13015201b205fc2e10177266420188e913f21dd2059c939161e01b458982b1055e02cc1668bfc816724e45878b1306960ac41578c7080bf2cdc5848b1306962c0c04081390236109451188330656017c1668197019a0fdc2228a428153051c64c406d961a027462e8b1305620abc0368b0d1516027458186a901522c1c006867f06d231b455a40a9961a03040da806d15162cdc584809d144602a427d80bf09aa11f2054c939161e03045868b13015201b45458b3716120ac415781b5013a1fb41a58a23017e251c26a886710ea235c4468c70815324e45878289162501b65898939161e1aa4586806d111202745588a7d19e21c9c0e28bdb053a2c2444a8acb15a202a43b481b51606020405987ab0176023c2f288810c4a183c39d84c1169902ee49c8b0f038a2f6c586809d036a2c4c14e806d15a22b2c3548889156229f467880b30f562c2444a82f91606020405d8165106502ee05d8b0d013a071449c8b0f17b606d4589829d00da2b4456586a911122ac453e8cf101661eac5848727112a2c0c040800d0cfe2104108883f016a1304194836f12e6063a05dc939161a02a458781c517b62c4c14e8b0900da222453e84f9068e02740da8ad115961aa45588cf101661eac39388950ed22c0c04082c5021e22da059c88916121fb455886a905fe02ec47b88f311021e04266406d80da24e45878b0d16262c541a582b1055e2234638406d81ce1eac5898939161e2c541a5809d160602040368165106501b604e8b0d0fda3354073895312c22c4c14e8b09036a2c0c0408ab10d5201b43a687370cfe320c10e884105ae1f045c88915067e251431982150652311c3b680d70cf21492036c939161e2c34073895312c21eac5898b15069602a43b4829d16120ac415781b51606020404e8ab10d5201b42f288810e0602cc3128b710e761e0463888d90a1e13040b586a3150a0ce41338773044e08443058ba680db02745868939038a1fb466a80e7162a2c4c14e8b09056206d41a3806d0672089c16b8b91128a2c243f68cd5068e254c4b0876915621bd45c8891505be2f4c2538a67042a1db44f785251382065216bc939161a2c3c0e28bdb16262c541a581b5013a024405f89a6832b1e0446d406d96260a745848b0f17b60d1c3d58b1506960cac0da8b030102169419a83231722260450a809104f20f4c4d3806d07ee13040ca40e7961a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c5415484a9128e0d0c1748047025206d4157882110ee11c404b82c7008a0ffc296818f00060ca415d82aa82370c3c56e81b519d218446cb8c2905be2f7c08d8eb10072064c7538f45184e1a64255878b0c5e186439c832a86eb01b43b78b0f006e0dd4444876f1612251c1f28a691186231455f81a917450dd631f814918390c3e3b78b090952251c1f28a69088a230c0d4811085771e040aa41298952251c3b7853d07ca29a42228cbd0c8e1f2446284530e7604a40978bb083472b4458484a9128e1dbc29e871507e62c3c1a186d3021e06d453483bd197a137c35b847104f2230c46288b910ae042c293826906fe2a441d981a3198900de586803716122c445ed891082cb05243138ae0817702ec58641238696106a04ec42b16260d2c07b841b059a208201bcb13161e01b45848479013a2c54504834b07ba06d46508a21162a0d2c1ee81b519422c4451182a90212251c2158b031a020ac443b8b0d0b3631c439783750fda2ac46308309006e30b454d8c30813b2c34584865f161e01b423c82a91cc2392c65881fb1b060acc0418d39041626ec3df87d709a23a6c2718f6b128e2c541a5842b1e862c44797867109aa3ac416782cd05960594158887710420c3c1848edd17fa089c08080370576048c5aa809c89ab2c3c23c8b15069610ac43b841489a32c5443b8b5688f32c345848b11112a12a43b78ccf0b5911164a383e514d2132432387c90f3d0f7e58488950c3a1b0c42087150ede12a44a3892d057a203c2a1861314da230439487610f022eb21ecc2770e190e4e1088af70bfe2ec208cc89b15521c22010c0210d26046213bcd831a72082c6c582771b061b6460242bb9b06331c05c8d8b1b2e368465881fb010626ec5818b4f0576160425542df9b06331c05c8d8b1b422c0c65882df170e205c00281f905ce12aa1bac093061e0d4a16fc0b91b1632c46d08b87102e2c2c1ef41519d4a30040a842b38106160a14fc0750d8e11e2144c18718dd09a65d98b70841b2bc40c9c7f316fe19c44b7406d80da0aa458941238ede31840c981228403122c6208b20838b16641aa419d89a22c5209ac6c704190296587843d056501b603684db053a2c4a03dc9b7198501b63118b0d0ce201ec58a8b0f08563cbc7308d8319620b5c6c581fb010626ec2c18d4b16260d2c1348b091c96197c4a387bf0fae3dac3c5861d0f6a3ac405284890926365c6d0806d1ed62c244a3807b162a2c3c1a5842b196228245eb81b502ca21dc5108edd0f3a0e4c09a406d9a721b643b781610a62310c1fb8bc919821f6c0368e4b1cc22f246a58cb10a622c2432f81fb1b06020c16b89bb0b061efc3eb8f2f00f62c546c586c5030e1d744cf8dc31dba331c6028b0117be071408d82011446264414f406d882e31bc397873d05960b3474d85f500da1dbc758878b0116026c16f835514be3d1426a83d880db0ca44af818f12aa142476e898b00da281c42a885306ea3d12052ceb10f6a2c2432f8e61196207ec6c1808305ae26ec2c18e4b0f7e1f5c4a3807b162a2c3c1a586710856362c6a58b111e86288c3028ab10fda1c84431899107860a4c663816b05122d843be82151dba28243e48d3914d21b644c585310706215462f8af507ee0b3c6458bc90836061c0ce8cc11b2e370c6d680a487b33b74036428995622c5466a82cf1916106c362811484d30a745894135962a2c3c1a28eb11e8a360c16b8d8b0fea365c6d0848903f6020c4dd85831c961efc7308b090cbe1f5c3388f2f026a370c0c3822118de1cbc4da8e9b09fa138c5b7806d05060f6209acd8305ae362c6cb8da103f6020c4dd85831c961efc7308b090cbe1f5c62481c5170e2c2c4d8898a814b3cbc3ed8b011c962c3c7308b871caa2f7c734811b00da0294526813480f71804586807b09b62c2430e8aa91112251c3c58b13161e011c42b86430bfe0a4c0b0868f18fe257c4c58853190901ee5868aa911121e2c03d8539096a14444b1844502c225d203dc601161218bc586861d0b7e188c589878b0d86331c3008b09161a187430d882f1dba2aa43da86710cbe398465881fb1b06020c16b89bb0b06392c3df87d7128e3dac6c58d4b161e3cbc244807b1d6231fc1448d390db2058430785311e8a317c1fb8bc919821f6c5bf896f146e2f7c1348cdd19b606d469f43f7969e2f8415d428991122c244a38b490bc606d44db83f7068e2f644c084e70a3901ee6638dc31d622c3433886011612197c7308cb103f6360c04182d71376160c72587bf0fae31245e48cc10fb6187430d8b0f09123cbc4178edd0f6a1b0c3c58f6b1626362c6a586d900f63d145bf84f7051101ee584862f06d201ea30dc62f16220d742d6460f8ede2c244a384a90a7a0584311862f0d861e2c3028895125a0da414984270ea61e7c31b87c90905180614e8b128b7f29dc40d41c790060b3458980fd104101ee58484a90e2a251c31788890c46288c5528291112a33445b486eb04222b44536860100f61a1450f848f0c6e122c0e3845b12a616fc10a45f384f220022d5c10b148d16a6511860508b916565888a2312f62efa2c0c5c715c50a7e14f86548a370ca43a040399e5e2c3c5868eb10ce21f6c4b78ebb16022c7454180388a2b207c22e44f79612197c5878f2f0a0a12245bf8c0509ee25ba282cb0f068610f4298861b1a72) (q (ReplayFast.packedGroup 6 0x1a22115c2a91625088658481291626070411083bf161908865848b57115a2c320e0cb0f161a15c458681c102522c3c58483bf18dd07065848129161e22b4586411385560aca02dc4fb128e2dbc0ce892300b60cb4089831b06010676194894709f6235410a83311915009658785e9004a2c441608bae81db2c24254877910ca0ddc27c84fb128e2a4407685c30dee128c3528a6503be0eea063c4fb0652031a0a8c19d02522c2416f8b09025212a43b58ccf02a2188c0ce81290d6a1dac5848221162612cc5878b0d1526011c1a582e10952190c06685df087e0e5459c844d03720ef443787e1036a0b04587822b03810b7e588800d11510aee4208211140e2162066c76b06ee13ec4a3849f14fa2a4453580eb019905460ce81290ed6088458482bb161a32a40a88ca9077e11345878345162610fc4a384c313be107a0a8cb110dba2c4c488814102a22c0a15dcb09044218bc0ce81290d6a1dac58683df161a0674094822116120efc58781c7077e2c3c589804707b22c0c1ee8345105e1ad43b5878b155223ac15d875b068e140c0da89a712ee12dc3d5837705820b7c21f831d055e0ac44d686d308920e5c4d28419044a08fc62d43df96220be42d786dd001a288c3f68c070b5a117c5d284ef09d20ffc1a381b512ee219c3d5881e87b31ad43b5853908c22fd21dfc58f0c5e1ae422f87770c850ef62848705102107062148aa906ae2c244c084710d6e09e45098a17176a09a41d9868d13ce1f840e0848712c2254c68143bb88e2269c51382aa86ef251c57442df8842110c20e402589f600920cec1b503390b1e5848b1106960cf4051836e833b2c245868b1305be2d5c09488ad033a2c443f68a23058e0dd417042c7961a08840ce8b110fda2c2451184e716260b7c5ab8129093e251c1a582bf058e0cf4051836e86eb2ac42188a0886df2ac4302878b12b90cf6194894709f6235410a82cf19562fca163c6b116b616ca0cec12905be2c34163819d19510b1e584812916260b7c5ab849f06962c3411082a3057e0b1c43a84b71446269a163cb0902522c4c16f8b57093e251c27d834b161a1dac3c5833d02522c4c16f834b161a30240a482c713f22aca19ec2bf094a12b42bf862d06dd0a8e5848b57128e04a427d834b0ed60cf422682a3059a0c045b78ad7095a089c410436f8bfe2c5a15fc329057e0bf464581b9066311045f942df961a2c3c584812905be15c2187ca230fda2efc2fd835108262df216fcc6f11590aee0a082ba858f2f945848b1119f60b3c24982bf89f6251c5b78ca90372187446787c10c850aee3138aee818f1f2406342b3950a23320baccb105ae20946228cdd19b600ec2e0817484ef15b4587422185522c4a105c36f1e59068e3e68ad88327056457641918e2627220b2cb1113d61312012c4c30049024e049861482a308845d286e282671774108411982322c32094c4db02372cdc01b40db8f560cc4201409786ee0aaa036c10103061c9201ccb0d12c622844f24037961e00dc06d806d007220b404b40e192862c4a04bc3bb142a025c58940db80722c3c01b806d105a1e341dd8b13142a0d0c1f981650da502fe554845f07ce064201ccb13006e01b45878039162a265c1a18821055e0ac41668c70812f2c541a1863f02962ef41578c70807301b401b8b0f105a2c347b5806d161e00dc01c80e10c7e052431380bf00da0aa404b8e9b196207ec6c180831a72082c4dd8037161e3dac01c80e10c7e05246e18c490bea189c0a3814b161220bc76e86710cbe398472582b30f7e1f5c271876f09123cbc2ce8d970eb20b7c0068bdf1d623d140a840bf8552025c74d8cb103f6360c0418d39041626ec6e18c490bea0384584882f1dba19c4444865f1cc2392c15987bf0fae138c38a876f198e2c0c587803709123cbc3618a4f0eb22bbc1ef81a90f1e3d1450680db07b202fa070cb09012e12a44a3876f0a7a0f941df8841099206d44448b090e2a1dbc08d813315420f1c41c4039961220bc76e8f6b0cbe01b41548e611c9632c40fd8d830566020c69c820b13761efc3eb80971d36138c38a84a9128e00dc5878cc716061224568803915a22c2404b84a9128e1dbc29e871507ca0efc42b84c9036a046a01cc63f0292051c0da88211b8611c462485f501b609dc5ef8ea501c20b3401c40e1812e3a6c03682a91962331c0a48dc3006e2c0c584871515a212a44a381b508e2036c13b8bdf1d4a07ec6c180831a72082c4dd8c490bea20bc76e865f1cc2392c15987bf0fae138c587848900723cbc584882f1dba197c1548e611c9632c40fd8d830566020c69c820b13761efc3eb80971d36138c3388dc3189217d43f88b0117a21dbc58780370912200c6cb82df1d622f7c4b78ea5163a3aec5678a831e6e2d1c4ee89bf13b2003465240db99ba336c44480db01c217242a0882b055629b42f9411b91122c24254894708e227e426f81330a3620e42de8c50812f2c3458484a9128e1dbc29e803700da0fcc587834316060dd45e88097057e0b0c5f786d3021e0ac41df8b8d10ae04a204bcbd1161220bc76e8f6b161e10f432f806d055239847258cb103f6360c15980831a72082c4dd87bf0fae12a44a3876f0a7a00dc6638b0309123cbc55481a30292189c6e18c491792330408d8b0f087a2aa40d18627028e2f4456888891612) (ReplayFast.packedGroup 6 0x52e45f814a8353298413441a18d520dba091c5bf1629027604e8b108047048c58a40178036005c011411b98f2046a0cfc6b31619066e1fd825c833301d42ee418385d6087a0c0cc4904fa087a0bbc85d0cf90396072821082eb23cc4a989410c11059622983ca827729d40124131962a1abc6884129962a29f435782bc81d71a3434886d481bf089c2d5883a813b2ac40b24025813a2c4c012817d02f62082066cb0909ce262a04ecb13013a2f14012409d961a033401286c516122c540988b13162a03ac5868b090c5e0be406683bf161e0d0c55480250d8a0274511860508ea0da406f8a1f07ba0ecc227810b121a109c22f8182813b009436280cd161a2c5455483bd195219d465881fb1b2e18f458480eb0cbe398472581751b8611fc3eb81810a72331c04e8cc11792031c62485c70d3e224c0bb8640813b060429c8cc7162a05d47b58dc31e8a2c240758b0d019a32a41df8b0f0c5e0be42448f2f105e3b7404e81810a72331c58a81751ed6370c7a280eb161a2c2431782f9019a0efc58784891e5e1ed44178edd0cea365c7308e4b196207ec416812905ae368434b864109022d3c72a8bc903810276758809c826322b44a384fb058a127c30e8a7d161e2c4c13d835114d604ec0988a3b0342067c1be4183903219245a94181819a05d458a878b100d05d601282b1055e26aa0abc19b03322fe20a5cb1307ba05041e983f516c1031e4a380c681db171408940eb85522c4a066c0cd161903962ff8516819b0334589887700490336066811b004a1b145848b150b1e10da071cb15128e222453b87cf087200dc29f84f0819b00940c18b13030a208201bcb1502ea169a012cb13006e009458a8b09105e2c3201dc7ed154a2c3c1ee8a2302ae10c4084844e806f00ec26d80370ed6009458a8b090952134c06640df8c5e134c22f82e10d6a0bfc1b780e312ca0da406f864281c714fc229836901bf281c3de40cd912a333c321403b804a2c5414b8acb15a22c2415484db006e2c3c58880cd00762c32066c0df105a2c3427d8b1514fa251c3c5862f0d6a1dac30e82c5111229ac532862d0bfe04c414980cd0531037e0768b0c819b060434e403b89b600dc5878b11068612247a28025162a3dac1068b090552197c7308f2f1dba392c65881fb00760f7441682d70c82160c0668dc3054611fc66387d7025219846248bc91982038c588803b01be0832071c6971caa070206fc0fd045503360128b1509b62c3c01d8aa9041a2c2415480370d6a178c0da8b4919520ef41a389a7096e0854075403b804a2c5426d8b0f162212247a28f6b16120aa401b8f2f1dba0b8401d80cd1612136c01b82970ea622a2066cdc30a52331c758809d9612197c7308e4b196207ec54686410b0612043df87d718922f246608d39162a027434b822d0b8e03ac30c403b804a2c5426d80370ed6188c5848b11052e2b2c568820d04b600ec58484db006e0a5c3a988a88077370c6438529198e00ec6248b090552197c7308cb103f62a3432085831c9611fc3eb8bc91982136c01b8025162a0b8431186d91a722c3c58884891e8a3dac35a8f2f1dba3ac404e82c501be06a46a5810f0296033201dccb103f62a3432084a91a722c3c1a18661045a337466d803b05ce10f407280e30b92172c29689ed04860802076c025162a222453e8b0905c2188c07642a38d6a11844b184bf18fa34c431887e71016202214bcb0d09b6009401b8a8a8457019c41040cd8a7e136c5878037161a08340128b15161229f427d847d019a0abc5c6420d89b600dc58482a9161e009458a820d161a08861ee876b160614e43c8891116220d0c4a1822107ea178c318847284432c0c25f87910a7211844b18b590fc21f9c42b82a6841b2c0c26d80370f222c2427a853905520b840da8b0d160612fc15289630741071e3f38b58825704ac2ff8d2682232c5453b811083833ac45868a7b0419067658a8aa512f629dc444826082eb2fb42cf415194ee19ea094ccb11a9614140ba40df8a46331c6588c811552171c06f40c7818e0852075c947018d037e3bc84fb128e222454880c7078e085204ece4b1cc22f2472a8bdf04190096012809d0252054458482e1161a32a406f8a51038e2c442fd829681bf2c24094809d004a037c5868b1319520b845f288ad09262c4451187ed06e9037e012834b162500965848b0f02522c34456809d19522c4c06f80251161037e1878b10813b2c2409481511626070458680eb013a259406f804714a218bc2a240eb813a0704589815114a62c240948b0d069614fc3a6800d162203ac160842913e605440e0809d02522c4c586873b0a7e1d3406f804708a6150c52883930dae305a075c86517ae033206fc2a916250276584812916260704586834b0ed62d5c27d894701be08ac58881c102a208845848b1316ae251c09484fb161a1dac3a3873b0e9a03ac0e0809d044103ae07582c681bf037c2c4819d178e0b3c46b87c5078d08ae1108b1303822c340da82a281d7129437b857f01d60c92110cb090252054458981c1161a2d5c338849f128e13ec74d82211e5e0d2c3b58e4b196207ec6cb86750c7a1e2c1158e610cbe0afc25b85c7094a1a7c25a80df092e15fc66387530e9a3b7407581771b86190423f88930fae312427185f505662c447a284891d6212c2159c6051446))) (q (q (ReplayFast.packedGroup 6 0x65c00480430e3625fc175821f0bea17844b78b1d09b606ea021c0331626188c0638b1106ae039c0cb8b090086106458681610f161aa40d582cf00b506ae073803302c22c345898623018e2c441ab81971612010c20c832900121aa455b8285082e0ef42208bf30429010e00480c716262c440cb814f029a081c19c84db19f62c3a004c0c716262c441ab80e7032e2c24586803302c2188c0d580c716262c441ab80e7032e2c24019816118fe0d1c5868455161e188c261800915521e2c046814f029a081c19c81b5079a0f3c410804303960cd45748981000609e42cb838083972c4457a895f090e279c00187ef0526165c68f41ab88320dda0cbc29d1625039e586803302c21da431186a9018e2c4c5888357063e0b0414e8b33036a0abc1588b0904ca072c0738b13018e2c441ab8b0d05820abc158826503960a7458481b5063e2ccc01981610ed2188c3548443081e011c1de897717420e8420c839514be177c11282ba81cf27f452b83bd161e0d1c493858a807f00cc31180c716262c441ab824b161200fc0cb803f049600cc0b086231622031c11e80e6832f06ac5848935161a22142ac880d02c21da43118357029e05341038339082e065c22084b7094e0e541e585df0f8204620d5c419030e065a08cc55b113d00fe0638b110512092c584880d161a255401981610f161aa40638b1316220d5c56a811911362aa4221887f0872103c48e83ad007e06aa125c29d162506ee7a28b11161e3cbc24482c4832f2c3409582ad11e20f62095c28f0ed1032658687e103760322073cb0d15522554261895f16260d5c20c81971611002663f8b0d15522c0c1cc812b0f3212fc288896307a200244e685b90496213c073423d961224d4406835d00660464586895518fe031c2618a7d162605340a783390c4e2aa45888357055a0d1c210823d07960abc1e788210006121c13c8c950086165c3f783a70c75065e14e8b12807f20340a6814f06720c7c599862716220d5c5b08215068e0fd400184a7090e0abc1e68821032e1fbc64a8043161e10a42cb8bb7073e00fc22740c78066031c311878b0c0a0a4c34885a9097a288c2478991162a2a9c3938161161a068422f8113162a1c9c22f878b0d5e0db42318ad10ab9118e0f7853f10fd0db658a86af0be225e43a982a106d1044e586895308cd031e588811306da00cc5898b1516122c340b0862308860d0c63f80c7083310645dd4375958e0dd220cc09108250db614e8b1283c3239c3a98128822700cc0b087690c462c545868113162a2c345548207162605340a7803302c21e2c357808d063e0a741648b09036a20842d2822517060ffc0f0843f077a0ff41a385ff0c5e2f3a0f0c7b51619044e53e8c7f025222245c987531596044c14e8b1282272c2443284a906ee119427d894702ea1a942e184710225077e586888918fe0584311803912c610dc231866c83572c243578aa9077a0d1c5b08487012206aa0dec7ed006618143138405162605340a7833f1606288c18f843f059216940da83bd106a21ac55d89f113ee0a4414788710f360db20cbcb091422104c20c894e82572c3458183990f3212fc288896307a2213c0c78975037a23cc47b868f12ce2eec513819703c2077c3234119961a2c0c4738119007218842a64119961a226c5548b030732239c01c879902320f44409812b0a9911e614e8b1288c32c3c4c187b087632c0c10a83b1000a1304610443594461fb446488d9096e10d222ac7690c461f3c4448a7d09f2162c47a88008893117c201444591362bca221cb0f0ed2115221fc14d008220820cbc5b5032d10e63f08ac8886f14445548974884317ac50889350f9e0f7c467441b9a7231da156c955181d031626084bf055a031216bcf430ae23cbc16b44198bca2d92203c4a7108905de42f817681533a6c25d89d51d3625bc3db80a90acd0e9e20383a68827129c347893707bd0d761ae8b0e87f731ec0f643e781a2033c673414b96260d2c0a5435d96121e841ae43df894e33621ecc9350cd50f463cc8a0a87972c244778d40878f2554584880d126a06543f68a2310da262a1ddc78709190dd654c8d4b1a721b6463d893086df1eac687435d96122244665853717810bb625384d682632c54554813083f307e434c4277963a30f41ae409f84ba3aec4b78b011506027c077836f05da3d0c244827686bb3aec54182f506dd0bb6176835c86df314c3ff829905b6194c105c2a5057a082c4e5435d85320a941e843458db207b2198cb1d065b2fa4152420b84163cba083c29b14e500863608a72803b05bc3604019820e007400c8597004107b652c81ed16ba205a0fcc2b711a607e218ec01504250c6e4b78670861f255456042df9cc208b41218cbf13a909a67308c3f05bd08361068b9704d10b9e2448f4313950b8e194869b0d390b7e58f8cbf03810b5e58e82c585ea1fec15182c505b50b1e52c83f681cb2bdc07242c597d20a944ac403b9622165401d402180320074010429f962a01c414f407780e601dc1ae416f953222d40b742bf9eca27ea15ecf6517990ace7b18662854f3d8c4fd42a59ec62f32151cf6b14810a667b587f8852f3dac270427b99821fca134c7d90fe5097627187f2848733043ed422d8fb21f6a115ccc10fe108363ec87f083f7311433041c185c62a3a05fc0bf1619) (ReplayFast.packedGroup 6 0x2c243e78d2484971c54311842c8493360c45a8083153226ec6a58d390db231ec163423f817220b469c423d95522c3201fce61007d05ce0b984d6845b18f42c186751b06020a01fce4b0fae00fa114cacb0ee22052103c35910a202420d0c1a11531069e63d81a195c2331a0a5caa9161901862158d2280af015c030406b941201ac20f413586962f1a011c42b004504a6589829d0049002e586800b0f69039e58184bf04c6153c4b18791039604d41da400b9d622c340cb865f1cc2081c76e80090066352c6e186750d521e2c1148671045a2c3c79781291b2e002c11e80090066352c33a81291b2e002c5868ca9045a3cbc587867104521aa475881970cbe39841038edd1b86161c725847f0fae039c04580a3077a068459c84cf1d361784580814b163a25bc2fa8c491126127400e40e78b0e2c340948ca90f16081c0cb81a701ce0dbc63a40e7836a039a0d3c1970cbe398400480331a9619d40948d970016370c725847f0fae2c34654822d1e5e2c3c33882290d523ac41038edd034e08b45878229058221dc26e41a79d361784580814b163a25bc2fa8c49112600746638963097e143427d8947096a34c446a81a7074108f65888f4315622fc414e88eb198e392c11f801d08fe224c3eb8c491792090c58087fb05460b6c4ac82a517d22c744b785f51d360b045e284dc825308b45868197047a2c445588a230fda04a41708431141104a611e8b11045a2c341148033032e0924045812884932c3c60f8b1114462c34302834b0f160cf425b845c847f288c302878b0a0212dc22e423d845a2c3c11487f4845b2c340cb88ad161a15c411482af05620e22114c009161a065c0e5878b1812201c528837908a5053e61e8be9054a3aec4cd814e843f0a9417382bc843b1e2c3118754840f00245bd420399521e2c354897116420e4c54e87e7077a1eb20f0cb710916243c07541cb8b1e011c58741c1987e2c7c15a81c0838f3b1c764852b1202242420984a7142e08020dec243146608b20ddcd4b083506ae47a876c82972c447a284890295065e584829d1625052e3fd8be90546052a0abcc5302ad053e14b814e82af0a944e582971ebe053e17b82da82970a944ac82da82630c3c418824882570ca42bc8a648253028c0d04105960612fc58689631086141c2f7818e81ff24d4063c89b0ab624ba02dc3290b720aaa021cb09186208544c589450a4900c658687ed10c212f42698aa50891002658982a9161a2c4c0048141184a016c58180430e0600c4114808d15621aa431a82b11a41016e0218703006200cc39087450ece2c32021c031162600243c5804300b632bc58480ff018e2c3207fcb150696055c5ee81b517ca2c34073c6a91446181455887ed145e2ec410e83bd09ce1c04383848712ba30c44a9896111be27bc542860b11ad031e0188aa70d5e32bc584805b162600240a08c251446181404682290f161fb40da82b109ce34844ae8a4908ee0454365821d0fc61c044ab832b06d2254c4b088df13de15742928abd1595016e0198031067e2c0a021cb0f16f100c60198161162600240a08b1100620d5c02d83dd0da60ac415781b50bc6055c02186a919722c2406380ff16260024018805b011a0ac40da85e3008632e4584804701ce2c3207fcb0d020a0b3c16689a5072e0c0407f4105962605045868bdd06ae0f7436983eb02ae109465c8b09011a2adc08283bd029632ca082c141047e16345c540ff89f20d1c4d384b70652235c2bc8a6481cf130c53e84f9068e25dc4d384b7097a2ba4464821116d60cd2063c0090066016c2f18cb916122c0c25f8b0d038e175202dcb0d00862c3c65c88ad1611010e5888b1300620d5c354800919722c243c5831f0582010c0ab85e3081e06d45f28b0d1552238c59983bd12ed010e5868b1116262c3c01882c106ae22ec65c8b09077d00c60188009045202340218b1302821b9c6548b0c80870784586403180622c32020c94d161100c658a803114fa002465c8b09111213e41a3804102521d4c33f8751162a222453e86b90f9e048c50384bd0936010a020cb0f0bc606d44d384b706ed00c6586805b00122c4465c8b090d522c545548041077a0d1c589803111ce0c7c0a0808d07ba178c1a181b50da609fc4d389770562130425b84bd0f56169410a88a70592001411380ff018e2c54584858f026208444c7850f08d615d44a740c7820a113c181838d050e080c5ff405b99722c2458a83bf161d010658980090062239c11480410f462082021c329100100fe4ea8b090cbe17842fa896f04ed00260198d4b1a7209ac36c8bc30d82002419f8cc718f607ec5818a230c0a031c0108e610cea2c347588ab10fda1aa43c5862302c2123c2d486851322257429584bd0d22028c4e78501008600cc0048b0d16f22c3c51186230f1626440b08ab10d5218144ae80a31626031c3f684cb011a053c0a6820700b60ce40de803f178d016e589829d1611010e1ba8479169e2c2472582eb043e2f244378b6104863b740218e9b06521f242fa876d12de27d402d8c07001a134c33f8d3c80b70b5c4e18b3505fa114446789610c15010e18f82c1036a2ccc435403f98fe130c5868ab10c0a189c0a7814d080a0ce40958b0d15d20cd43dc4009807e3b7406380331a9634e413586d9178600843608675161a3ac40738e9b0ce2)) (q (ReplayFast.packedGroup 6 0x2ac18880cf01961e2c0638b15027621dc0558553053a2c2418881b506ae05f467d8b0d156e2c3c44282d70de60d242ba80f515ee156c42b8c10819f2c44586819f04ee0d2469e40cb818e2c5409d887701560a745848311036a181c30285f9076e2c44410835719f608945868ab7161e24d4647888505ae0ab41a4857501b20462063c0ab05522c3444d830702760c442d284851622154c14e8b09036a05f414b84390d860a5c1a48b0d1136063c3c582fd15aa1be40aa838b075a07742ff855b018e2d841a38215126624ec5cc8a1d174219a432c8b2102e61d82055c2a9053a2c241ff8151144602ac08680cb161a2864187819516c217ec20640cb81560434362815107fe0aa41898311056204ec2c9882106a6089c5878c8f02622c32055c15107fe0a74584831306220ac40da813b04da05440558b03061a0c4c14e8b0905522c3454a84c10b3204ec1ff80cb01a2033c3f6830f144606d456a8aa5088a08dc10982e7113603fc53b8a8885cf11d446e832a84db2c54140887706c60bec596835308822c3c49a8c8f013105463c58b110c462c3414e8b0904da2c345d583ff06260c4404e813b06ae0a0443b88211926181c0a8426d905e2c520cac6c5053a2c2418982af06220ac40da813b0b262144410835919261b0c12f8c71072e2c3c44282d707da15d424c417d95ca33e204ec09d161905b60408cb4813b04ec0198231027205f458a809d161e04241ee842b069605b40e282b1032a0ce407c831c832b05f458a809d161e0ac41a58d0118e102760be8b15027609b4492891b124224a443b831104ee0a74584809d0ade15d41e082d706ae0d9411e8b10813b04e41f18ca3162206543e585fd013a2fec1a8877485af0bec2f6880484ef2ac45928ab684db05f458a826d113222740078af884db151c14e8b09125e0a7449e8b08847b21dc41080490fda2b120bec82f053a2c2207fcc4d01fe2c3c58887f5105e2c3207fc0ff056205f207fcc4d00d62c5458781c515aa12bc366889501fe2c320e2cb0f07ba042469a89ae82fb04a4587835106960d3458a817d15aa2c34552889b0b42319a0dbc889161906965818c5506122b920c3c889139902ce1948b0312be063c3d580b282a3282c5b682ac829706d448a412b89860542075cca318060f94561883a801f003c58687b481571444586400f8276003c589409996122c3c5088b4b04da179c0554055961231fc4eb400f853a003c58784da80a3034c211858d0839003e0078009030e088c0288015008a20845894051962606945868b1305522c4c007818706962f1c02a81c502961a9c36180eb0e2e28f451c8a3f085602640238161036e002458986a7096e000c0e2800f030e0d2c5e3814b0d8603ac38b80550f1610ac11186230d1e2eec2d4829307ea178c58886070b0e165c1cf812b035e014408583df05ae09da0dbc215036e042c2ec85ce836f188c00481870446283c0d784fd01220cd45b741a5853a2c22095c053034a29dc031837e81d700240c38b13044606dc51880490202208202ac009030e2c4c11182e7001e00240c38b1306962f1c0e286c300aa052c353842b04461c5c0758a0f063e0aa4470810b02c20d1c2d281b506d625dc2438b1117421f841d0831700060b5a075c1c5001e00240c38b130d4e015411182a906962f1c261814b0d861c5c311878b0856058409582fd0e2a052c36187170c460d2c47b88f311ea08f4075824b06aa000c25b84a70c0e2c442cb884f16ea0e8c3b2858700c606a2095ca6509fa06bc028810b04ee04ac27542e7836e28c4024810110410b5e5098a11176d09de1a5809b000612dc5dd868f07be0d54109868707ea284c5088b11075e181c2c3839b00c60e8a02ac00f0012061c589834b178e088c1ee89b51942130c4a38054847b23d40c88c9106510716589800f15ca0abc675400f85960b340078a5f162505de52c827680872c3457383290fda181466a8451077605dc4a989610085033658689550fda20f44cc81c481670ffc284855514c502463c58a0b047a257a007c99d0c4602cc0da8b13053a2c243e78041059a0b5c00780cd06be061c16080b301320b3c0da8b13053a2c243e787f7049e089c3ca8b0d05d6024417b82e7161a1f9c58487cf08a2212c38742e794160b9c32142fd95a2289c55786c885ef282c19442eb96121f3c007835f030e089c3fb824f18561e5458682eb05ee1f9c3e88a0b05fa1cf4220851a85fb2c34194818f149630c44c6812b192d0bde586821115ee143c4dc82e685d7061c25e89d3181a1c94085883f0e623332173cb0d0652143c0c7873d088204ac46840b3859a0b5c00780cd06be089c00480991856061c587842b020230642af860705ce2c3c0da87f70f2a2c343618c7f0d962ec43898b13053a011c5848211068e12f405942e78faa0e44356837f070609e45848a130a65033604c87f7049e1e540da8b110c0a2c341678a230fda2c4c66a82a9053a2c243118bbb1416033441a829306aa251449f8961066e122a16bc2cd10422c4a163ca1113d10b164dd8180856b2c5453b8897164d00ce0198128852f2aa4586428993562aac10742878172352c36c83fa850b020c4dd86d9178509fe58589b118760d1c253868f168109de6c186d907ed098e5848b0f14ee2844131426596122ea44c04263961e) (ReplayFast.packedGroup 6 0x254c4b08045008e02b44cb8650808b32cc19a882110ee0a0402283ff01ba063c47b80f307ca28345cd8383012e1d9460d40f3961206d45c881550f02116c254891481c3011c09d80ad01e2265c32884c3001a2bd463f8b0d00c60a74584800f0276020465980a91e5e02b42448047006608d4215819b123e197c72586711d363b747588dc31cc2360c6cb8d3904d62f2c0418481122e31240c085f50bc225bc5808b1d159e038413c80f301523cbc0318edd161a19c47588e9b001e130c0068d391796370c02380331b0609ac04184810302178458080ad09120a7462485f512de2c745678d97122e2c244cb813b0cbe392c730829716162e1c4ea8c3d1d762a0c0ab823d1e8903ce10a800301e631fc68740f39e8a055c5418ebb187a27545c38a5b03ea0f541cd40f18066265c030882081c302a479780631dba2c343388eb11d36003c261800d15ea31fc69c8bcb1b86011c0198d8304d6020c24081810bc22c040568489053a31242fa896f163a2b3c6cb89171612072c07388410cbe392c73080e109862bd463f8d39053a2c2440780f100c63b7458686711d623a6c14e8b090cbe3984725800f1b86011c0198d83001a365c2618bcb122e2c2c5c389d5187a3aec54180a91e5e09ac04184810302178458080ad091231242fa896f163a2b3c4cb813b052e08f47a2815681e3288410a40e18422032c58585db170e0ae44ea8f45029d032e10a81b5144102a602380ad132e2c3414e8b090396039c261813b052e1f3c07088410ca2032c05481b50082257c2f381990afa333410840a9961228443e78297090602a4250813312bd032e50887cf14ee16940da83210266059a056c13b053a2c2448f8b0d00c6072c0738c7f098602040238b0f14ee1f3c0568b0f008e104420582cd177a300c0da80eb023a01043ef40ad996601440748335015901460cd8b090102342411883e1019e06d443b83e507ae0124028894701962c8a074cb09161e1f3c53b82971422332c5038211008212844af85e70326074a073cb0d0c39033e1b0882081532c2450880ce80c7003c56a86c30a8e1e2c43c4047801e0aa414e800d0f16188c0d08d9701d204a40058d83122e282c6a580211b861b042408c490306398436c80f315aa3b745298b0f01e22c442448f451d622c343618f2f052e2c2472580e70cbe2f240238e611c962f24584865f0252002c76e8b0f09123ac41a58f2f00c2107c504806b04f20ecc01a824316021fec0d88b090cbe392c7308eb1161a3a6c63f85f5068e25bc58e815715063aec61e89d5170e30a43f081aa808f34e402389d5163e09ec58087fb00c6020411a8a0b161a0d2c18f82c118ea26b40da85a510ee0ccc21c83ad10f608541a389770c0e000c25b83f50cae0eac0f9859680c73a6c0548c3d163a3aec03140f38f161b0c3118aee80c7018c0ab40f1843a294c5288acb15a22c3400686c30f160a5c30281151446287c3118355091e044c29240e9961a003c3c586c30f760a741548b090396114c48340cf894e120a031ca830ce22c3201ec6cf09d1003653f8b0d007a2c44603800f1622003410b847b0b5e288c3f6806314a20812031c6231661011e5e58d4b1b860a1c0f68cc70f22069a01ec2a9001e04a401e80810a522c0a01ec03d1606003c294403d826204a40238b0d007a32cc166829d161220840e5822708a500f609482e904b6018c06782350079033e09480470ad20ba458784c3019e011c17480f3053a02b2067c5cd053a2c22056cb0f09862c246658a1102560dc450380e880c7018c0bf8129089a0d5c21589b3059a002c067882080c72c3402380630396332c2294063853a2c22023c2e9025205445288a55148a002c078804702e60f941ab844d02fe26cc166842b161a0a7458481b51042085c5088227023e033c0808327070602b410881e9079e165c1d980630876000c1ce8a23143e17ec618417386ae11340bf80f113660b340238151161a29540b9829d161206d44108217044e0c9c10883cd087605ec2f380ad04f214ca0bdc34717222f4c387417382e6188c14e810d161100f61ab844d02fe26cc166842b03ca07ac226835713da0eac1f7858707a6208408f803d0752018c1c340f185d205445288a451472130c0784163961e284421940f1961e2c340da829d04c62c245e98217199628440208b3b02c60ca40c780f114c905ce09480fd02e60b34410417395ca20820a8c151001e188c10b8b0d039611ec3b7875682a30a7458441318a8e2b54098822f161904c614e8b0881ff0d5c58783db04e102d605a829d161102d61888b150a8e027440680b516220d5c586825f089a03fc14e82b1055e21dc2cd8c71082a2c3c2208935045e28443e7872b150209945668ad308b6179c09887810b461d0c39c41318bce04363b7864481ff2c540078547124a227444c88410ede1d6205ac547161a25543f680ff161e1fac08682a908a223dc05a411994220d1c20383b8821b2c3444240ff86222c541a58877178d02d658687ed045e2b4c566880d12aa067c55883c508a22104108883d11e602d44a88319099903d64cc849504a1036623d8b14819f05ec32e40cb805a02c42ba86ba818f04245a140ab8d860a5c385409d818e2c5409d88770156154c188809d044e1afc2ff882115ca1c2c13b8b0c813b031c58a8877013a)))) (q (q (ReplayFast.packedGroup 6 0x322201ec0dd0a7e00f458a408b811e022c0ba400b9626002c094423d84e208f4159424584e2091414c40a38146026c05387ab11d1010e4c8804281eb03d45864221832e088458a42db97aa065a02fc05f032d0b5e1f3812881cb188c07241a5832e0efc58a4087810e06920c3c18716190b3e21c8b0c84cb1e3c13241bd837a0b7a163c19706ee2c5215fc8c9032d0af60048d30815702ac58a42b986362c32156c60d032d0a9e463819683eb00240fa41dd801e0772151c0090f5e2c5214fc009190d0a5e27c8196830b065c4328b14812b061404a428f851e065a14ac009114509a600487a88383070413442898966065a140c2e1032d093e25b8a78801b3cbc5f48b091c96197c4ea8c3d008a272c12782db057a00320bbcd8302ed09ee58689cd016508be2a3822e84ef2e4c3c580bb0d02175c17142739a720a1a138c00d05b509b61678d1880130024094400d8ca600344ac407d801a01f2028c051162900960128b14812f025c58a426585fa2c5202ac055162906de0db8b14816b003405a4187830e2c52048c0911629098e58a8ad50f161b0c3bd829f15bd097e14b8b1480470034011422984522c520d0c1a11629092e1258b1484a310dc58a41df83be2c52127c00d057d091600682a2847b0034153403b80762c5205fc0bf162900e601c8b1480ef01dc58a423585f22c5210ec2451629072600681c8841320bc58a4205801a0e220fec58f162907d64038b1483e7081458a41eb8b6e2c520f4c5af162907960068c6283bb1b0c58a41d3801a1f520e5c74f162906c640c8b148357003420b41a798fe2c520cfc00d0b35066e15c8b148333147c58a4195801a33ea0c9c51f1629063638a8b1483030034638417b91fe2c520b9cccb1629059e5708b1482c7225458a415785de2c520a8c00d0fe9053e0068b56829300345f24147801a2ee20a2c7bb162904d60068b2c82671b2c58a4131801a20a2097c55d162904ae25c8b14824f131c58a411f89a62c5208ec45f1629044e2398b1481f30ff458a40f3952e2c52075c8a1162903a65378b1481cf29b458a40e1946a2c5206fc295162903764528b14819f224458a40cb930a2c5205dcacb162902be5688b14815b2f4458a409393122c5203ec1351629018e1358083137602ec1044045808a2c32028c7c3034d0096589800d004a2c3c0ce8b0c804b014458181b5004a003409482af053a0ac45848c6d112a188c031807d112a01c40378d3c80fb01f430b82970c0a24b407d878b02c221f41498409022a18e44eb407d99d608946688b0c80c71d245f54051853a2c2444a883708f6009400686db1312261c2a581290012088c157829d05622c2441b892d112e1f94112850b12960a22012c0510ea21cfc3998753001a288c03e802519da2c34444819d00c62c3c584821712222c0c04981b50085028605080a716e5024e1118b130292211c127821905f206140a2402580c6009203eca23096e29e2031c29d162501461548b12808f04a40048b0f030a33ba006c00d162501167588671187100ae03e8722801b003414b8047008a2c0c3c6806316221b0c0568051177a00cc09d808705020ffc66f81550de6024c14e8b09106e0634112862707e6130c5868c23007227344b187ef01d20844001896714520e7c215812f0b2e19343bf802a815b011c0288147104102a6581845716190146023806316220fcc1ab800f008a2c0c02880a900a2011c0318b11132e300a054cb0f058e300c19d8877044e20ec584810b106e058c23080df14a2152c2c84051808e018c588813b09860114581800d0f1a1b0c14b8087053a0b3414083ff036a0554054800d052e011c0228b030f1a018c58886c3059a04ec043828107fe0554028829d161206d42618a7719ee1f3c4a3812681532c3c0878b0d00aa27344b189668127011c0318b11027601442618045160600343c686c3052e03c41b08b0f14ee033c328808705020ffc0aa813901e22c3c14e8b090cde1f3c0da8947024d018e0228b0317e101460228b03001a1e34361829709862c3428888fd139a063c4b1892b12ce22cc45c829d19e50116154800d0d860a5c586813b008a0a7418f82c1161206d42d28877098631fc48f8af50e2a2bac03184c300a22c3409d8045053a2c240e5804710ee0c7c16085a5036a014c2178093008e051c09d8045053a2c2438a891f09862c340198877063e0b042d281b5085e003436180ad132e040460c8b110152157c3038683143607f45fb40ad89b62c3a049c093008e051c0088b090e2a003463f84c3161a072c18f82c10b4a1b0c14b8279015a011c0a3803301f2130c0068af5123e10bc58686c3132e09cc0808c19162202a4109855f0c0e1a0c50d800303222fda056cb0f01d228440208a770a1e1c7c4748797031e2c443c7878111e627fc075409385e223ec58c86830a1e2c444cb80e880c7208404983ff0af622cc45c8981019621cc5f1815480a3011c019813b008a018c040887713b62c3c160831f015e29dc410809307fe2c342d2829d135a130c1b9805116210116022829d16122c340e580e7012d02a65888683161a1fb4361829710d6100c43985fd13422fda04bc5af0c85011609d829d1612247c58680630396039c0068c7f098602043618047052e066c056842b046a265c05480f10e2a210407087ab12c6) (q (ReplayFast.packedGroup 6 0x2c0c28682bc8003002c00087851619000627d8007001600ac0008197031a0f2461b802d0076177c31781ea8077065c53287690c460a041ca86df03c224fc092403186520b8c25b887505d900b60cb800100160f245328007005606343b48623005a1e0c02f8b0c805b002c61b853f052900ae05787930545001e00580070f0a2c32003c29d000e2c32013cb1d0059001e01380010792065c14b802b068e001c0cb862e800f001c11282bf096e00c400083c9052e0ac40cb8347036a0abc10384a7122900c60da89a6800f00ac0cb800107920a5c003880b140e215c3b485df0062129c347864f103a0612018c21506521f24400402d8a260182003c25f005a2e841fa802b032e00041e48297068e30dc5cf859f06a2344c05d8b0f07ba18c401881970002002461b8b9f055e00cc6898b0f0a0621441ee83c9025202040038e4b004e3a6c6e1865f1a9639844b18cc7003a00ec2fa8c49112608c40be8049060a32d40a982a7009e20aa01dc0091b8600cc6a58cc71532008423f87d7186e2e7c6898f2f0ce2037474d84e51602018458e8eb112dd00c61d084870fce084409b809b00662e8450e8a2707920a5c0cb8129094e1a3c43d84d70f0615cc2b580ec805b00ac0cb800107920a5c1a389a7096e0b1a015c03302c1001e003802d09e604a4040819707fe03ec311802b032e2444586402b806213040fa879509fe035c015403180661e2c431402d80de01d40cb8163186e0592003c19702c6001a015c9471291009e3118b11186e00ac0168b110126000406f8cd3017602bc0198a23079230dc0cb8a0709e6299458687ed11e623dc0138b11006617ec5c28535024d009e15f80f105c612dc0138912805b2c440498001032e058c51183c9161a1fb427380331622288c3c586051a7a0f0c149816b057d00ae1238b0c804f1cec1924007832e047c32140018016000458681a480032c340188b0f000e002c5898221032e06d4013886f0002089c0dc806710410006005819700022c4c5878031044218bc108803d00560d1a013cb13001600040cb862f004e20841138211023a114c1504027832e002c000800702522c4c5878031044218bc18f8225058608442d284870fc2019c0dc4007961e00c40cb84b710ea009c04e8b13161e00c4005822102520c7c0408143027a0b2418a8333096e065c0da88cb0b4a32cc410804b044a0a7417f8b110686000c1ee8239025602ec057862f0212022c510844f1a3609e41268597000e0df402c820305ba01e2013c503036a269a000c00b01d62c4c587803104420f740cb862f087a042401d803100162c4c3b58b0f044200ac0948053063e02041188cb5087a1f9c0cb880b00020f741a180a506f60b5c65b89af04f202c411983b3005a009c1a384870e5209d42d2856905860b2410380fd09ce269c10a878b053e1db433388d901f100ee58882350362019c191837c80572c3c1ee8129046e00ec6548add01fa00aa095c00b0f160a8a08dcb1f057100ae18f8053046209bc0338c4b00550276018809d162503a6121867081bb027476e40318c461da414f800b0a8e2c340948b130a920c7c09583150062258414480dd161e25844a980090a9204a418f819700662c4c18a82c3186e34e46a5811b04d61b645e187690c460a046e1825f0cea08a407483410066288c4b08953001230dc31182810f1608a43028bbb091e0a4c4ae85250d22122c0978971120503a621e8b87162215942b08569053a06d44108931068611c40808d9712e20d6c0fb83cd040204bc1c1837d076609e4595890281bb03a458787690066188c7638ec901ba0b4c168890512161e0c1aa8a7105b503a61448f2f161e2c3401880090a9204a418f819700662c4c0958315058634647588edd1a9634e413586d917860084320811b03f6370c62481830cbe398464d81bd160204d42a1853f025215944b08953032e2c4c61b87690c460d0408f81ef19c6114c05d86eb0c9206c415880e9069a122c0d4413580c22c744b78b1f13aa0a74725403185122c340948549162600c4588831f02560c5468c8b0f0686097c21e81b5059e0b540d382da82572c34094819700661eac31182810f0a04ac5d081a715ea02441a389e7094e158426b412b8066188c5dd809080630a040cb8a23023e00c450380fb0a3204aa018c031162901867978b0f16223d14244806080a334e43118050823725ac63d40f3961a23dc54e818e80fb039c079859e80c72c0409a40618ff6094200ac13b10ee00cc138807d177a0d2c215865b00c60ac411883dd0212288c03083850672005408d821280c709c4019887700fa196c7a18eb10696052474d8b0d0ce2071c32f82a91cc20a74725800f1b86360c05a82cd17e2331c45a80830f6611fc3eb85e104da1fb466a82cb1dba34e405c8063189217d44b78b1d0a26136c0c58917056209da109c1c5042509de5fe8d9683173cbc0c54271961e0a7426d4259836a2c3c586897d0fa104d63fd813484a30cb412241c7853a2c22098c13b002204c45c4882110ee1eac413825880c300cc09d80611a022d441078b0d1a5a302a0c5cbe9027e00341228b8709b20a9209ac3310489004600882c1085e062c09a41758f0a09dc59740f1832e10d415640dd832e0a3c0e3408f8f0a258c128404d844610fc026408581e204ea009c0850026) (ReplayFast.packedGroup 6 0x28425e80ad0422026408188dd0fba085442a81c30aa10286511804b0f1602845bb829d161102fe3c680cf0c5218ac3c6807902322c344b188fd0a2212d405f41338022009a098c00d004d04be01b802681f32c3459b80f9161104ae1a380990bed01663c5805880df00140374129800a064a03ec00500f900960028024824f00140b1409f800a027a049c005012504960028174812f001404b4051800a0142091c00504c901560028054823f00140db411d800a061a048c005012102ae00280aa8237001415a4119800a097a08bc005049500fe002803e811f00140474113800a077a01bc005006d038e00280e28223001408840bf800a02fa01cc005007101de0028076820700141958b1481ff001409140fb800a087207cc005041103d600281fc81e300140f440ef800a11a2076c00518e62c52075c0050395039e00281a681cb001413040e1800a066a06fc00503310376002818c81b700140bd40d9800a05ca067c00502cd03360028156819700140a240c9800a04ca05dc0051a3102d60028a00816700142e940af800a116458a40ad800a0472052c00501b10276002811281330014671408b800a039a042c00501c101e6002840080d700143c24061800a032a02bc0051651013e00286ea8087001405d403d800a02ba011c00501590086002859e801f2f24758800f0035007e74d84bb0019006e75882b8802b314c3ff820b048900467308b091c96197c4ea811a801f360c0f689d5038207e408d4005800a2c4a006c03d1619001e581854b11cd0016002800716220544587829d09b5001e003834b161e0a7458487cf142214ca003cb0d002219c474d8eb1000a003c6e1813b0552398400080150fda360c6a5817f05360a745848e4b12222c0c6638081153226ec62485f512de003476e8885152a255440684c1090e188c003886f1562008c18580cc801b2c343388e9b1d62003c6e18d83002a352c083847f0cbe1f5c2f0813b14461fb40028b1d05ea0794136878b0c0a2ac45bc8b0f0c4610ac0a889910d0a079c0e483f9016500161548005001a2c4400d829d09b5006e58788770329001658680790ce23a6c7588e61016a0a74584865f001e370c6cb801b1a7209ac1168e4b08fe1f5c2f080011b06020c76e800d003e02d414e8b09001a06d41368b0d00f219c474d8eb11cc2197c0078dc31b2e006c69c826b045a392c23f87d70bc200046c180831dba001425f89630a2203246148a03189217d44b78b1d05ea018426d401f998e02e42408c490bea25bc58e82f509b602d476e8b0d00f219c4758829d1d3617d44b78b1d00c1006e00d800d16220a740428b0f09b5006e14e801a803b152464e401b90ee352c0068b11161a01e43388e9b0002360c7308eb1001e370c26d8b0f032a006c587819505960b341ab81d3085626bc1c882b11349006e69c826b050a31242fa896f00360c4476e401b9e5e2c343388eb11612197c6a581071c9611fc3eb85e116022c74030400d853a2c3403c86711d363ac400a8d4b17e2331c00e80011b06003c6e18a99058a178445a82851892288c3f68ab10c0a39843c58b091c96013c2fa865f16f23b744b78f2f05ca2c743118863132212f4006801516122c34443880b0085003657b89b7022a01ec1a383290f9216145048d39050e275461e804500ad0016586800501160264587842b0c4600843f68a231562029400681470f1618141aa807b19aa221c12a400d9e86006c00f8099161e06cc79780b51dba00d415b800f1b860aa40008d830116352c14d834b00d634e41358c3313763124730809d198e0a1c64d82c500f23a6c445822b16021fec758829d12de2c7400640a5809600860078dc3055200046c1808b1a960a6c04c8b0f069601ac69c826b186626ec624801b003e06cc7978b111e8a03fc010409d801e370c15480011b06022c6a5829b01322c3c1a5806b1a7209ac61989bb1892188c00d801f03663cbc3c8809d0f22188c505409d813a112c7a2858700410276002846d0429026614e84da8043003c6e18e4b0116352c010847f05e601e474d80b51dba00d415b8e610bea2f241158b011d621fec4b78b1d17d20a9411e408b802a2c4414e82af0562022c58781b51155022e1ab899706720602003cb09161e1f3c5088935110a01e44aa87ed1446001c40681f1150203d454381190e5621c45af40799626004621782c101160ac403c80110a8e0a745848217055e21dc410819f029e08941a88b0f04b20392045cb1110ee06aa03cc2c1056201e41578205162204c203ccb03058210bc03c8ce1161901e65888877035501be3118d4b02de1e240d0405f8952043c32381b504cd01662298906805b016409d819d161e2c4c1a78367005a01244104059833a2c3c58983dd021204ec02c8c2502760674587810916862c4c1ee87ed14461e141a084410ce60d441c086d3071e10c40da855714ba0ac42738b030b620ca404080db14ca13f408183b1022e063a02cc02d06fa0124158834c80af3cbc58780ef027e087c122404f9612188c02b804f1619015e067816304c5013e3c58a230c462c4c1e380150521012e511824e807b19c4635403b961a3ac4074402d821208c40d6871c8057015c65d400b84ba2e5c2724007961e2c2440687cf01310006589800b0002001c0008b03001600e2003cb0d186e))) (q (q (ReplayFast.packedGroup 6 0x1f3c19481b50081004e03c80131612085c08f800f023200dc3a940139612085c0078753001301e415880170036009c0048b09161a01cc03887108013003c0a68b0d0ce23ac476e8119023e008405980091b06352c0838e4b053634e41358c3309021efc6cb8917002601941648a5f1d360894154864b005217842fa800d0069004e007814d0c4e04ec0738b09023e003c08c81b51042004c3c583ff1416063c1a388ae8053003c00482490226331a013cb09045e2c3200dc01b161208bc586401b855e04ec007807f04461e2c08c80b306a2047c010808b0882005c0048b0f05622c244d5821b0432188c129801b07ca009c09d800f1356046408f8021088200245848223009206bc085810c804f083c03681010c0e157c05586fb07fe07fc4f6823b065e031408b8a2708b9006e09d800f004a2c4403f82231356188c10c8edd0f1604640598351023e008422080091b06352c0838e4b053634e41358c3309021efc6cb891716120aa43258a0b036a006c5878101153e0f4a00dc01b1d362c3475880e70ce217841a388af031e144466382490bea0034013401782762c3c158800f00fe047c0048223023205040ee83dd02121e2c01080b308820d4402381c5135e30944d5862304d226940158607000600a405586fb0322056c1ff80a301b6005a019c11f0232015c08d8061009d007e03b80f112d202ba00dc13b00a60b2410788e5017a025200ac13b0ad215f43af40119cc2326c76e8b091c96197c4ea8b1f041a006c013400f962602fc66380790232365c00f80331b06003c48b80b91a721dbc09c8ca50a8614fc008878b00f204644168503162218140258099037d004600a8b0e801f04ec3b78011001e01e465285630ad2370c5c38b0b13622cdc5868b0900d62354001813c803f2c4c037801f1b2e245c6c182a90001007e09d800f1626370c0088b8700f21e2c48385690ac2158c4d88161053a2c2413f8003161a01ac46a40158196046a008cb13053a004426d8b0e80232c4c00882a900010046022800f1b8602fc66388b51b06020c008806f04fa120462487c71d362c4c00a829d1c9612ec00580790f1603e476e89070a7e014400f802680a32c24311878b00f20464302804b1446049c04c829300f6109c3e486370a650116589829d0c5e2c2201ac099025d00560088b1300f2046402b8129009e264c14e80cb02c206d4020802e802301e408c8015002204a405a40119b2e02fc66388b5045a370c07c800f1626004414e8e4b08fe2c2432f882d1e860aa46c180831d363b74022803514b6280c7588c49007d01165898015053a2c24093804501260142022cb13002204241ee8015008a288c4168119161a039c03580cd0ce61742022c0151626004414e8b09024e20b4158834d044a2c2404b8b0c802b00444168b108023003c58982a91cc202fc66388b51b06020c07c8e9b1dba370c69c80b909020b14624888b001600540078d8316260aa46e180bf198e22d40418d3901720b1474d84811892222c09d878b023201e4025800f0c462c4c1548e611d3603e476e876f0022241c79785650a7e2cdc5848e4b0cbe049c32189d5092230f42b38eb1013d00567a28b371612392c32f89d5187a068c58e82f5008a0052008c0df0169003e589800f00f21e2c3118aee801f02fc5868cc7001e01d40448055161e0a74584801100de08fc04b40119b8602fc66388b501f20aa40008d830106120462482c51b2e245c02a800f0c5239847588b0d1dba2c24725865f179203a40088b0b0bb62e1c0708132802304ec05f8b0d055200046c18dc3198e22d404182c51612197c7588e61090231247258bc901d2365c48b8055001e089c096831f00221fb430180bb1a1d00467308e4b17922c2407c8eb11dba370c08c802700222e1c4d8812911d2000c09e40558196003e586800f161e0a7458480f500a301e402c402f9612284458680f50232039c0948329068e063c28788ed0295003e14e813b014202fc66388b5160603e415480011b06020c0298e611d622c3418f8d97045a3b746e18b091c96197c23f87d7001e02fc07c82a91cc22c2432f8d97198e22d41168dc31c9611fc3eb80a1162200046c180831d622c3476e882d1a7202e4240891718922f24074802f000604f400887a7004d00be09d8d97017e2c0c04082a90002360c66380a1162220b469c80b9122e2c2401e8043161a370c08c8135170e36b46d78c3b050618bc38c802f01a21f843b780ad0c46017c05b400f9a9601bc0b08481122e31245e480e900aa04ec6e180bf198e22d40008d83010601bc2408c490c46014c18f8b030102365c5dd84a710ea12dc34784d701ae003c118850302a602c2007cb0d1cc2197c45a822d1b8611fc3eb8eb1179203a436c806f1a9600046c180f91dba06ec02887a7001d015608a8011004e284425481b500a9003e0078026827b04ec03c8dc3170e1dbc652856104fd017e0ae805e826b2c347308b090cbe365c05f8cc7116a08b46e18e4b08fe1f5c75880011b06020c69c80b9090231245e480e901f23b74008802709b5028615480a0825b04ec18f8d0b0b4902ee09d8b0d02321424145812d0a421cd405d85a4822b04ec0b78dc3170e0d1461d8c7b1a7208c40b640cf82d20a744a9885b109a2c245f3852e81432c3403c81190f1611d4302804b022a) (ReplayFast.packedGroup 5 0x34e45dd8a0b04d60ca461982c513763124008801f0a1e063a003c0070276002412b801d0f16039c00d8b1104b60fcc0908013014e08dc2fc85bb098212fc25e805d004e0ffc28784ff01fe034418180d301aa2c3c1a180691992111c4f6882a804f029c3c580e70bf216ec345806b0232008c01e8043031e1bfc47981710a5e033c59f88490482283459b8b08802700243c580e704ae004c04d84b70b761bbc2ff8027005201ac011829d17b22c24273880f10160592013cb3700522c240da8976800f2c0c4b184bf00d61e2c073803915ea001c2ff85ba802704ec01480090f16039c00d8b11003a01ac08c811d04f60ca4474818f0de21eac14e83ff0a1e2c2406183470982269c3448a0700320362008c02901f200445dd878b14160ca403581190a1e063a008c01100d61e2c08c8023007a010c3f6801b0c0a004c28483e90dfe0a4c072895303b2122a008c29d0021007e004806b0f16015c07f84bd0cfa0494378400f801200a4007803501fa352c083829b0ce201ac08c81b5053a20840828b091c963ac407389d100ce197c23f801b198e3a6c7a2816f003d005601a8029001200cc0078d4b053601ac3c58023002a0024035878b007a010c58d84bf11061a0417186f0802b2c0c663827302de2d2416289bb1892009c00a861d005603f4073801b053a20845848e4b00ce197c5e48e9b01da2e7401d8130805703c4015402d801200041a18b11000a00b201acd83000300a4000403380523982015cb1100ee34f2014c2a91625009e09d85770ac60272006c62f014a038a005c00f0016003403140218276031c004401f982600fa00dc01b0c0a2c4c03c8119161a01ac5118123053a2c24093801f16262c3400d8605053a2c2409187ed00d6143c07d80f312a6045a00fcd3d10ae01c4049890d0526264408180e502b223a40eb8953022d006e00d806b1619006e5f8800902762c4c03c8119016a2c3c06080f7036a0a744108087161208942608127161a1fb451188670e5a0aec420812a801f3b7407c4009961a003c0048b030f32047c08c807901d6258c01c80a90ea6153c2a5813701dd00260048b12802f31ec06d8cc6802716a425e809880130a7409d82b1001e00241578c6c80131e2c586801300f2003c00f8017161e0d0c00482250192181c00d400981ce2c2408f80091016281c48c85ff10f62bd442a885308b9002603c8013161a005c00480e7161200840738b09023e17fc3108bb1052621ec505868f0d221a343e48af50fc221bc47a876d1316078c0ed860a804308443e0862314160d1c4a3898080370abc4108a5f00d9005e08f81190066143c0aa818f1612)) (q (ReplayFast.packedGroup 4 0x2c4c03c80030c461e2c57740079a72005a002c9630a0e16d416c40038c462c340048005143a010c01e8003055623d447c80070f16282c43d83290dc2170c0fb400b9d362e74005400380062c3c003829d02221e2c03580610012282c07386f1005e026c43d4003801204ec007800507ea288c5888343053a2c24003806b0f1600f402180e7002623ec47a80111352282c018887b0652035c30386ef0006165c37e83a50f5607440ea8a6280272c2451183f5027600243c5806b0de20a4c0738b110232282c43d868f00320d1c3f087c904f61db40e881cd07660e92008c00902761e2c01e804311f223dc47988fb13520044004851112c6288c58883f500d6181c2fc86fd172a023a008c2930d2a0b8a007c007000a28743c5803d00862c0c1cc800f11ee073c502805a801f2c0c288806b0232063a003c29d027600240028a231622199458484db161e20b41a180070ede12a4323853b021e057c04340078cee2874035878b0232008c01e80430a221bfc0c788f3055614bc0c48030800b001c09d8009003a01ac3c58119000a370c5dd8a0b01220ca43d5818f0de20ffc28a4005805200d46a5829b00d61e2c08c801500220004035878b000a1e2c00a800e800b2c442b8802b0fda006c587800511f213b4010808516c5001600281f28023) (ReplayFast.packedGroup 3 0x16262c340018005000203d40064005853a2c22000cb0d161e003c000800519722c22002c029001204ec589884716922c0c25f896302f2023462787950282140c1ee8911005a2d6458886d3036a1f9c3f083f116ce11ba000c0071e5e003c58780251622122409d80090002211c5894001806a00a401980791612037432f8e4b1a7209ac0418583004a3d1436c806b186605843118b1302461e2c00189bb000201f40c18bc900162c0c1cc84bf109e0014146808e801704ec004804d0015001e14e8b128003000401a86231a7209ac0418c331376352c0bb8006801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400002080000880a0002000000004000000084008000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400002080000880a0002000000004000000084008000020000000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400002080000880a0002000000004000000084008000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 75, 86, 91, 122, 157, 173, 175, 183, 187, 207, 213, 234] 0x400002080000880a0002000000004000000084008000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ false
    have hv : Q7.OrbitH7.ext p d 37 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mpr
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
  · change Q7.OrbitH7.ext p d 106 ≠ false
    have hv : Q7.OrbitH7.ext p d 106 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

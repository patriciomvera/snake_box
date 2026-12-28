import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xe61ac33863) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x102131) (leaf 0x1ce38c63867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61d439833) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023e460881)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf21a432849) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023c4778b1)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d459893) (leaf 0x16bed029c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x2023045f8a1)) (.fork (leaf 0x1ce1a433847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1422744d81d) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1ea1d439855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xda1341680d)) (.fork (leaf 0x1822c4578ad) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da374688cd)) (.fork (leaf 0xda1942682d) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x15e2b4558a3) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023846f8dd)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1558fa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2d44e83d)) (.fork (leaf 0x1ca19422825) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1722644a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61cc31853) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2102202402803004)) (.fork (leaf 0x1de2bc5582f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0x12581a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ca354648c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1021e434839) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c456891) (leaf 0x1646c1580))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1de1bc3384f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1d62bc5588b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x14224447889) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1da3ac668cb)) (.fork (leaf 0x1f22e45a899) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [85, 119, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ca1b432863) (leaf 0x11b806))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239c72869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e6354698c3)) (.fork (leaf 0xee1cc29833) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x5702e)) (.fork (leaf 0x17e2c45788f) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d232462889)) (.fork (leaf 0xf61b43582b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xea1cc32863)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x19a324628c3)) (.fork (leaf 0x1ce1dc37867) (leaf 0xc758730c))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xfe1dc39837) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822c457831) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc35867) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1d6394718a3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1722dc5a899) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x17e2ec5783f)) (.fork (leaf 0xd219c31827) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d88b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x14620c11803)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d633c6584b)) (.fork (leaf 0xda1ac3284d) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1111a7) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ae324638c3)) (.fork (leaf 0xd219c32829) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1de3ac678af)) (.fork (leaf 0x1822844e821) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec3583b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1a233c64851)) (.fork (leaf 0x1021c437851) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1622b44682d) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1ea3b472865)) (.fork (leaf 0x340580a012223846010) (leaf 0x1378be))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1ea3cc728e3)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1822f45d8ad)) (.fork (leaf 0xe619c31823) (leaf 0xb5563234))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b6354698c3)) (.fork (leaf 0x1e61d439833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1a232463889)) (.fork (leaf 0x1d21a432829) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0x2a43483905a0ac14c21012) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62dc59893) (leaf 0x14f8ee)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1a631461883)) (.fork (leaf 0xce18c23827) (leaf 0x11f88e))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3646b897)) (.fork (leaf 0xf21dc39867) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xba1540e815)) (.fork (leaf 0x1822c4578a9) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1da3746684d)) (.fork (leaf 0xe21bc35867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x15e2b45582b) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ce394718c3)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13583a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x15687c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 41 [43, 45, 33, 57, 9, 105] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1822fc5b8af)) (.fork (leaf 0x390360680ca18822024) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d638c658ab)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12d82a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1de2bc5382f) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d633c658c3)) (.fork (leaf 0x1d61ac2582b) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ba3546689d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722dc53897) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x388390660c818a30842044)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422744c821) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1ec3983b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xde1ac1782b)) (.fork (leaf 0x10e1b1) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1a233c66891)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea39471865)) (.fork (leaf 0x16224446889) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x17e2ec598ab) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1822f45689d)) (.fork (leaf 0x1ca1d434865) (leaf 0xb956b236))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23a473869)) (.fork (leaf 0x10d197) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1b635c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x6704e)) (.fork (leaf 0x1622bc4782f) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b633c668cb)) (.fork (leaf 0xf61bc3584b) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023e440879)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1dc33827) (leaf 0x120890))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ee1dc33837) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xda19416825)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xde1ac2782f) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1d639c718c3)) (.fork (leaf 0x11018f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1de39c678c7)) (.fork (leaf 0x1722dc4c839) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x10d1bf)) (.fork (leaf 0xee1a433847) (leaf 0x11e88c))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfa1d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x19e1442784b) (leaf 0x15222414809)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15ceb2294))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c4684d)) (.fork (leaf 0x1da1b43584d) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d22a452889) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1be36c6b85f)) (.fork (leaf 0x19a2b44888d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ce35c648c7)) (.fork (leaf 0xf21a433849) (leaf 0xd159b244))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1c629451883) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1b235464859)) (.fork (leaf 0x1021f43d86d) (leaf 0x105603262))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xf61dc3a873) (leaf 0xeadce252))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023fc778bf)) (.fork (leaf 0x1da2b45282d) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1d239c718a7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb155b2b4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 0 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xd619c31823) (leaf 0xb4561234))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1de39c63867)) (.fork (leaf 0x16a2744c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ae35469893)) (.fork (leaf 0xea1cc29833) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x5)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0x1d21e434865) (leaf 0x123896))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x2023c4768b1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x2022043c861) (leaf 0x10760740c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xa213c2684b)) (.fork (leaf 0x1762dc59893) (leaf 0x16ced229c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31827) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x17a2744d81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1be3646b897)) (.fork (leaf 0xfa1d432855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1b42682d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x15e2b45588b) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d639c728e3)) (.fork (leaf 0x15e2444788b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1857032aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1b22844c889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61cc29833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2bc5382f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d63346588b)) (.fork (leaf 0x1d61ec3584b) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e2bc538a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x1de33c5788f)) (.fork (leaf 0x17e2e45b897) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x121812))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1e23bc678af)) (.fork (leaf 0x1822844e899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1b235c6a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e22c456831) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1d62ec558a3) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1e63ac71863)) (.fork (leaf 0x1a224447889) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1de3ac678cb)) (.fork (leaf 0x1f22e45a839) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xda1a432825) (leaf 0xb8569236))) (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1b635c698c3)) (.fork (leaf 0x1e61dc39833) (leaf 0xf15db256))) (.fork (.fork (leaf 0x10314b) (leaf 0x5b036)) (.fork (leaf 0x17e2c45782f) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x103115) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61b43584b) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16a2b452825) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ca324628c3)) (.fork (leaf 0x1ce1bc33827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744681d) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1ee1dc39837) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e22c457831) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1de33c6384f)) (.fork (leaf 0xde1ac3382f) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1d62b45588b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1e6394718a3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a839) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 1 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 1 (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2dc5783f)) (.fork (leaf 0xde1a433827) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1762744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21d439865) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x12222408809)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d636c6588b)) (.fork (leaf 0xfa1b43582d) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1622a452889) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da394568a5)) (.fork (leaf 0x16e2cc4b837) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x122894))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1de39c678af)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1b235c4c859)) (.fork (leaf 0x102a03) (leaf 0x131832))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762d4598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1e234467891)) (.fork (leaf 0x1021c434831) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1da2b45288d) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1da39452865)) (.fork (leaf 0x13625c49883) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1ee3cc738e3)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [91, 87, 31] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xe61ac31843) (leaf 0xb6565234))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1b635469893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12b826))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x4f01e)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1a232462889)) (.fork (leaf 0x1d61b435863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10c153) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec59893) (leaf 0x16fed829e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1c634c61883)) (.fork (leaf 0xee1bc33847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0xf21dc33837) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc54831) (leaf 0x1606b9296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3344684d)) (.fork (leaf 0xe21bc3382f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62b4558a3) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19e2bc4780f) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1887092ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 5 (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(inc h 50 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1d638c5586b)) (.fork (leaf 0x1b62744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x17e2bc4782f) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b633c6588b)) (.fork (leaf 0xe21b43584d) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16e2bc53827) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1722dc4b837) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1151c5)) (.fork (leaf 0xf21a433865) (leaf 0xce595242))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1c22844e891) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d4598a3) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c2344678c9)) (.fork (leaf 0x10416f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x110a1f)) (.fork (leaf 0x17a2c45682d) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ea3a472865)) (.fork (leaf 0x1a228448889) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1ca1a432825) (leaf 0xba56d236))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1422644b889) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x6d05a)) (.fork (leaf 0x15e2ac5388f) (leaf 0x155ea4290))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1b6334658c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x2023fc4087f)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ca31461845)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1161ed)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1021e43a869) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822c456891) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xfe1bc3382f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e639c718c3)) (.fork (leaf 0x11518f) (leaf 0x115623444))) (.fork (.fork (leaf 0x10815f) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45a839) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023045f8b9)) (.fork (leaf 0x1ce1dc34867) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744d895) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xea1cc32855) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x7a0b40e80d)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da344668c5)) (.fork (leaf 0xe21b43282d) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1be35c6785f)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ee2dc53837) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ce33c638c3)) (.fork (leaf 0xe21a432849) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x114a27)) (.fork (leaf 0x1c629c51883) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1b23544c859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba15426845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x10e1d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12a824))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2644a893) (leaf 0x138840))) (.fork (.fork (leaf 0xe619431843) (leaf 0xb255d2b8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 0 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xd619c31843) (leaf 0x11a804))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c460881)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14f69752c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ae33c63847)) (.fork (leaf 0xf21a432829) (leaf 0x123816))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023c4768d1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be36c6589b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x107607262))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x16c6d129c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x2023045c8a1)) (.fork (leaf 0x1ce1a433827) (leaf 0xc4581300))) (.fork (.fork (leaf 0x104139) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4681d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xf21d432855) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622bc56891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ba3446688d)) (.fork (leaf 0x1da1b43284d) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1161f5)) (.fork (leaf 0x1762bc568ab) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x2023846e8d9)) (.fork (leaf 0x10f18d) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x184f022aa)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45689d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1722844c889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1e636c698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x610a212422843084)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b63346588b)) (.fork (leaf 0xf61ac2582b) (leaf 0x12589a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13623c45883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ca354668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1021e42c839) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1622b448831) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x112a23)) (.fork (leaf 0x1d62bc5582b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e63ac718a3)) (.fork (leaf 0x16224447889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x1be36c678cb)) (.fork (leaf 0x1722d44c839) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xea1b434865) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1e635469893)) (.fork (leaf 0x1e61dc39853) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x5a034)) (.fork (leaf 0x1de2fc588af) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1b234464889)) (.fork (leaf 0x1d61ec3686b) (leaf 0x124818))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1c23746d8d5)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xee1cc33863)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1aa324628c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x17a2744681d) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee1cc33837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622bc48831) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be33c6384f)) (.fork (leaf 0xde1ac3384f) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1762b45582b) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e6394718c3)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x1ba354668c5)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0xee1bc34867) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x18620c21803)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1ac3282d) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1622a453889) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744688b) (leaf 0x134838))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d21a433865) (leaf 0x122814))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1c22844e821) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3583b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xee1cc1b833)) (.fork (leaf 0x16e2d459833) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c234467851)) (.fork (leaf 0x1021c437831) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023f4768dd)) (.fork (leaf 0x1da2c45682d) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1da39462865)) (.fork (leaf 0x13625449883) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xce19431823) (leaf 0x1de3ac738e3)) (leaf 0x1762cc5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1822f45d89d)) (.fork (leaf 0x1c61cc33863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xf61dc39853) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x87)) (.fork (leaf 0x1622bc558a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b232463889)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x108153) (leaf 0xea1cc2a853)) (.fork (leaf 0x1e62ec598a3) (leaf 0x16f6d729e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1c631461883)) (.fork (leaf 0x1ce19c31827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1ba2844e81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ae34c63897)) (.fork (leaf 0xf21dc39837) (leaf 0x12f82e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x13a2540e815)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba3344684d)) (.fork (leaf 0xe21bc3384f) (leaf 0x12789e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1762b4558a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ce394718a3)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1358ba))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x1568fc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 87 [88, 85, 83] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d638c6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235462855)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3746a89d)) (.fork (leaf 0x19626c45883) (leaf 0x10de14266))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10f1c5)) (.fork (leaf 0xe21a433865) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3ac738af)) (.fork (leaf 0x1822844e891) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1c23646b859)) (.fork (leaf 0xfa1ec3583b) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1a233c66851)) (.fork (leaf 0x10116f) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x107147) (leaf 0x10ea1b)) (.fork (leaf 0x1622b45282d) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1a224446889) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x1be36c6b8d3)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(conC h 6 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ca1a432845) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1d239c54869)) (.fork (leaf 0x13225c4a889) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1b635c69853)) (.fork (leaf 0xf61cc29833) (leaf 0x12c828))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x6a054)) (.fork (leaf 0x1de2c45782f) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2a4538a3) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce19c23827) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x10e1ed)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1021e43b869) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x15a29416825)) (.fork (leaf 0x1622b454831) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1bc3384f) (leaf 0x128820))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d639c718a3)) (.fork (leaf 0x11318f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1822e45a8a9) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(bitC h 53 1 0 (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1141bf)) (.fork (leaf 0xee1a433827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfa1d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x19222424809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba344668c5)) (.fork (leaf 0xe21b43284d) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1722c454889) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1de39c578a7)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1121ef)) (.fork (leaf 0x15629c51883) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f23646a899)) (.fork (leaf 0x1021f42e83d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xc214426811) (leaf 0x20230440841)) (.fork (leaf 0x1762d459833) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xee1d439833) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1da2b44682d) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd619431823) (leaf 0xb1d5c2b6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 51 [52, 59, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 0 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1822f45d8b5)) (.fork (leaf 0xe619c31843) (leaf 0xb4d62234))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ae35469853)) (.fork (leaf 0x1e61d439853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x85)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1101c7)) (.fork (leaf 0x1d21a432849) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12622c41803) (leaf 0x132834))) (.fork (.fork (leaf 0xe615429813) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x14f86e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x19631461883)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xde13c1780f)) (.fork (leaf 0x1622bc56831) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x19a3144684d)) (.fork (leaf 0x1da1b42682d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc568ab) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1e639c728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1de3ac578ab)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x185703604)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b22e44c889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x640a813024043084)) (.fork (leaf 0x15e29c4782f) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1d61ec3582b) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266))) (.fork (.fork (leaf 0xea15422815) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2e45b837) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x121892))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1c22844e899) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1a233c668c9)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1d62ec5588b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1da39471865)) (.fork (leaf 0x14224446889) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x17a2ec4d83b) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(up h 93 [94, 77, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1822f45a89d)) (.fork (leaf 0xea1a432825) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1e23a473869)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf61cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x5d03a)) (.fork (leaf 0x1de2c45788f) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61b43582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ca2b452825) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1c23746d89d)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1aa334628c3)) (.fork (leaf 0xee19c23827) (leaf 0x120810))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xfe1dc33837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1762bc558a3) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10d18f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc54839) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0x1ce1bc34867) (leaf 0x11e80c))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21d439855) (leaf 0x12e82c))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1322240c809)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xda1ac2682d) (leaf 0x12681c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1722a452889) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x17e2dc4b837) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1de33c5786f)) (.fork (leaf 0x1101a1) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1c23646a899)) (.fork (leaf 0x104a07) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15a2944682d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea39462865)) (.fork (leaf 0x16626c49883) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb0d5a2b2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xe61ac31823) (leaf 0xb6d66234))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1b635469853)) (.fork (leaf 0x1e61dc39863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5602c)) (.fork (leaf 0x1622bc5382f) (leaf 0x15269d28e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b232462889)) (.fork (leaf 0xf61b43584b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd219c32863)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x1706d929e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1bc33827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13a2544681d) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee37c6b897)) (.fork (leaf 0xfe1dc39867) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c457891) (leaf 0x160eba572))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21bc2782f) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1762b45588b) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1d6394718c3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x188f0a2ac)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [55, 59, 19] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(prev h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1d632c5586b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ba35462895)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12620c09803)) (.fork (leaf 0x1de2fc5782f) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d633c6588b)) (.fork (leaf 0xfa1b435865) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1fa3746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10e615266))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc59897) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x19e324638c3)) (.fork (leaf 0xd219c32849) (leaf 0xced96242))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3bc758af)) (.fork (leaf 0x14227448821) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1622bc1882f)) (.fork (leaf 0x16e2d459893) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e2344678c9)) (.fork (leaf 0x108a0f) (leaf 0x129822))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239462865)) (.fork (leaf 0x1a22c448889) (leaf 0x13783e))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ca1d432845) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22644b889) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec39833) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x79072)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x17a2b44e88d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1aa334648c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1021e43a839) (leaf 0x130830))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xde19c17827)) (.fork (leaf 0x1822c456831) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xde19c2782f) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e639c718a3)) (.fork (leaf 0x12223c46889) (leaf 0x13683c))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1722d454839) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x2023045f8b1)) (.fork (leaf 0xd219c23827) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1422744d88d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b235c698c7)) (.fork (leaf 0x1ea1d439865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xba1340e80d)) (.fork (leaf 0x1622bc568a9) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1a23346284d)) (.fork (leaf 0xfa1b43284d) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1ea3545a875)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x116a2b)) (.fork (leaf 0x19a2744680d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21c434865) (leaf 0xd259d338))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1161ef)) (.fork (leaf 0x1662ac51883) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x106605262))) (.fork (.fork (leaf 0xe214426811) (leaf 0xda19426845)) (.fork (leaf 0x16a2cc51833) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf61d439853) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc60881)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ee39c71867)) (.fork (leaf 0x16a2744a893) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe619431823) (leaf 0xb2d5e2ba)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 81, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 0 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x106e49287890c5a17e220ccb1906ca2e0c1b04415914228d21b2c3651631104e1278564813f027c30a8b1484eb09d458b44118a562c7a207c30706060852206c425085a0214237821887eb2c440a684d505ad0c26185830883df25440f7895687d7090c3be86870d010fa60a6845c87cf2c7c3be83e5955a2a521f1c2430d0e1b3434043e184ea2dd413743df92b22f6c4ab43dd839e2c421edcaad15620eaa1e9c9dd13be085a1dbc5530a4d0ec64d889b716550e9e4b083a6875307c449b83a792ca087a184c30904290e8e58a855307430274111439d820a0e36083821887172afc556852e87132404482821687072c541168b6104510e0604e8ad516290df60a787bd013a156411141f1963624cc0f8893686f70e1c1c2821486f30f6458e837791fe262a1b9c36906de08621adcfd91fd10b7616e8e1686b30b7470a435785ba384a1aac2dd1c210d4616e8e0e84b7096c693434d84b634921a5c25b1a450d2612d8d20868b096c68f415182a234621a0c1511a2d0ce60a88d14866b0544689432582a2344213dc27b19f50c8e13d8cf8864309ec67b431f84f633d218ec27b19e50c5e0058cea862b0ae464e43138572326a186c2b919310bfe15c8c9685fb0aa463d42af855e31aa17dc2af18d10ac61588c5c85770ac462d428b989a0aec1458c3e85f30aec61d42f79616221217acb0710d10bce58585d485e32c2c2e942ef9616173a176cb070b810bae4cf8b1c85d30904301890d0bf10b9607d8b0c85bb382c0008e0c85af072c58842c1961a03dc01480fc857f29ac58882b580be2c62156c08f01110aae4f089e3042d00be194802f06610a3e6398c7505071834589427b99de090c67841519a1a343c0a7c14f0d5a054458a414f829e2c4212eccfd16b633fa0bccd291a5605e212dcd1b048e3472065c63501962c5a0b0ccdd19b62d5c65b400b8016332c66c400b857e058415c8c9f056e324415a8c81055e31c413d825d05060a3c155825b00163f9c7f28c008017002c607425b84b63072155c2ab184d0a3e1478c3485070a0c622425d84ba315213dc2ad18c5058615c82b705520abc1588cb3196a32846518c9d191a323c6418c7d18d63174160828b04f630f461f8c39185a058461542c1989a311c0798b0c857f0ae415b82a9198e332465b82bd195e32746478c7b18e62d2c63a42bd996e32845a98ca285770aec614823518550aee13d8c2c8573324c1228c94856f0aa415a8c7e85530adc15c82a9051609ec6278c51189230f461f8c39185a057c61542b98562317a15bc2af18d90ad615a82b1055a318215ac2af18dd0ac662b800318b10abe632824118cd0ab612e82a918a50976141825d18850a0e147828318650a3e155828f18490aae15582ad1fca3f8c5ff42ad80163032155c25b18350aa612e828b18810976141825d18610a0e147828318450a3e14782a91fc63f845fe42a98016302a147c25b18310a2e12e827b185d0976141825d18410a0e141828b1fc23f7c5fd428b80163022141c25b182d09ee12e8c1f04f60a0c7ee8fdb17ed0a0e0058c0484f7096c609425d84ba09ec7ef8fdd17f109ee0058c0684bb305412dcb091821002e5828c02801300245ce800a84a300245cd800a849f00245cc800a849700245cb800a849300245c6800a800f00245bd800a800b001459d8006848f001459c8006848b001459b80068007001459a8006800300045998002848700045988002848300045978002846b00045968002843f2c2c5838b2684332c245828b24842f2c1c5858b22842b2c145848b208403002c580800883ff2bec00541f1911e001a0f7c88b000d07ae423800283d3210c00541e79082002a0f2c6b7000d078e31280068393188c00341c78c3a001a0e2c5f30005070e2f68006838317ac00341a58bce001a0cac5e3000d06162f080068307177c00341738b4a000a0b1c5a3000505862d0800282bf167c001415d800e1674002415b800e166c0024159800e16640024157800e165c0024155800e16540024153800e164c002413580061644000412b8006163c00041298006163400041278006162c00041258006162400041238006161c00041218afe002208fc57b001103c62b1800881db158400440e58abe0022071c55d0011037e278800881af0f9c00440d587ca0022069c3e30011034617f8004819f0bf400240cd85f60012062c2f7000902de17a8004816b0bcc00240b385de0012058c2ed000902be1608000815b0afc00040ab857a0002054c2bb0001029e15b8000814b0ad400040a385620022050c2ab001102560b1800481270584002408782be0012042c15d0009020e0ad800481030564002407f82ae001203ec155000901ee05b800480ef02d4002407581660012039c0b1000901c6057800480df02b4002406d81560012035c0a9000901a6053800480cf02940024065810a0002030c0830001014603f8000809f01f4000404b80f60002024c0770009011603a8004806301cc002402f80e20012016c06d000900ae03580048053019c0024027805e0002012c0290001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x1a061218680844f089c58a422984522c52112c22516290ace00382b2845708ac58a467f930a2c721afc35f163119f61288af486cf0d9c58c435d86ba2c6233dca99163d00260048afc8cf32a4c58f467390022c5a338c797162519b654d8b1e8ccf2a5c58f4665952a2c7a329c0f9161903de07b8b0c8a5314a458f464f84e22c5a139c273162d0f861f08b168bf309042fc464d90062c5a2c1c7fd162d11e63fc8b1688eb00242c1432188ea11e4594430d84861dfc10386810d4a2c52158c321061a33940b08ce7161a332c6678cbb056232840658ca2861b332c186464b852e09da288cecf0a223b42324cb170ff62f143ff46479626182c55686950f2d0c3e18783110429190e407860b0cb905fe588817f028e0b5a31fcb1d130a2f7c2c2463d9abe1d1c6b043fb87f6085231ac0090ae2160a07ec0fd161918a6535862794722f8451845d78bae312a186c30d19a511fe23f8fac8c4b11fc7d5428f851e31da2dcc5b9190d188e52f8a388c433e1c2708f888c3f136c2658b288c3b39f41b88e7e8c3736cc3ea8db48c333b3c4b38ed08c2f0a7c4dc80f88a372c744d1851b130e228c10b41eb963a261c0f585888c2b0ca405b832a8c1f1d4c0fe821f0c1b001410c46059be20a7c6f745fd9b82370c6d98db51b4e2ddc6cf45fb8f7e2c522fbc99f13320c1419445f595ae2b4417084668be7053423245ef86622cfc19645ed85aa0eaa2f5c2d5163517a658a822b0b92119403580c283a7074c58845e7853e20ac5888b0d09be017c16b45e5829605242f1cb1510562c422f0caa715422caa2efcaad15622c6c16a84248bbb258c4af8b2a876f0edc58f45ad85a211bc21443bd85aa14f421242a789b205b4255429f853e2c34153883116210a7e58b829f16190d8e58b827d09dd09b658b827d04da0c5e108820f04290c4e58886ab0ac50bf61de896716350af61b18b1885731b943738216856f0fdc2588424855308d42d6427b8dc21b6410b425d8d161e5a12dc90d1212085a0a8cb1d13122fa44c2400b84ba177412d8151055e342c13d831305fa002c15482b7057233ac67682bd062e328c66e863d18e90c5e63d8c8f062e328466d8c8301d22c3218bcc9d1916326c6588cc31996335217ec2fd19560c5c0b08cbe86270c5c0b083131986335c0058cec8bbb05e469a425d9a92351c2ee825d1a7117761578d0706820d34191c1791a650abe19185dd061a335c157831319891776674830d1996334a186c2af198232fc15e82b18516329a157c28b05fa32b2145c30d0bba177c15782b10bae0a2a2efc28f18f117762dc8c888baf2c346238063189117566fe80071bfd174e71b80051c71174658e8e45116e391a2e7cb1d1e1a26e4785453f9efa130c7bf447f88fe3ea429f8fa688ff11fc58f45cd9f9209447e543159fa200247e9431385fa32c418a85b9056e323217ec3130b9a0a3c17e45cd8b72322a0bccd2902f22c5c3748d2a8b972c6471582e71c5117261118b148b8f0fb420645c5828607640e945c19622077402983dc8b73320c04f8c848b6b336c66e81cf8cde19a410f41cb9622072c03e81ce8b372c7c485859a8b671a8439c45af922618042fc45ab92622c6a2d4c7951625169e6d98db50fca2c4a2d2c1fd036508b61168b148b4728cc5e38a3a8a5b14b458f45a196320dcc10c859f80aa10622cecb1f15a2275c5494599939e274410b402f866200bc2168425019e16622cdcaa9138e2a6a2ccc0850431165e0a582228b2b12cc1fc8424818711bc23882188183030406182148b27001407880ed0601164658d893717aa24e22c7c07f012a118a2c6c3730655162e136827716f220122c4c9331635161e29e83f70a6516164c58b1c8b032034589457f8cd619b4595457b941e282c5048a0d043e19943338b2a8af33d745088f5e8aef0dcc1b24575931e2c722b2c74f1655107e09b841e8ac71ccc588456188e204dc214455f88e204dc21542f5963607c449982d905e9157658b829b02d20f822adc6f303722d940d9406380c62c622aacb150a4a144c111423f9b6608fc6da454d8ce219cc595454196222c6425184d9091e0d740e580b300fa0862290c89d042d146e58e8923113a261a28acb1d0c5a24944c3447f9f4e3ea423f8aaf163514464ba896f043d143e5ae81d08a0f276c4ec821686c30d8458c45019aca35ea07fc0ff161913d61ea8b2889e724ec58d449987de1262278c95b175a2562277c26d162d13b658881d516be0f72080cb0d05360402275cf9104963e4a274cb7104d9139e58684e38542040226ec1011619135e10f885f1275134641a82e481f72c345a680fa813f027c58644c99d423ada124cf1904923c6a24fcfb3093d12e6586829b01f512d65c5852e895b1f2458a44a9962e18cc3ff44a3963213641b0447d88fa3ef224fc47d1f7512765058a091655126629e853084272c541098b130f9e1f2224bc6d1147112563ba868089232c74319898a891f2c4426c83dc891b1d043a28b2a890b3d742398f5e88ff3e9c2a38fa888fb3edc1278fb888f71e343c5821688ef0f4c54941e5923e0792234c6d1147111663168658889b2c5c103826a88831b1c51e41e5923a085a0eac1d5162107260e481e5043d078e0f1821e88632b1c5678b2a883f10a45c0842a84df09bc58b43a987522c6a135c26b162d) (ReplayFast.packedGroup 6 0x2c523e5cb1b10c62af42c447c9935216ec3e3c60b103619621b1c6e306c5084e34f82128f8b204436d47c3859608522a3cabf0a8e2c6a3e0c4b700860ca23dfc80d0db71b0c40241bd836e2d640de46158c2a1e940db46d78db61b5c10b43f387e60fc410a440b93ca102c58f47bd86562dfc19747bb9392272c10b47b990b215f23dbc80d0da22012287c5470a7a199a1fdcb110a1e0f721fcc3f907f51ed6164869c8933126458f47b3826e06ea3d8c20d041608523d7c03b0f451eb6165821502660ffc10587ab828e1a3a3d4c409080e08523d3c1b316c606d23d2c1d903ba08623d1c2d509820ca23cfc3ff0f3b14f4299479b808207740dc47998072061c341479593a6275410b4793963a22d433f4791933e0f3458d4789963626642c44723962e1b0c406867286ab3cb478083548e333b54775471586a23b12389ceab1d891c467558ebe8e1f3a0c74c42fb85f639b22eace571cd917462ea85d08e0f36e46e747059b723752381c3251b451c066c68da28dff36346d4431d863a35ea0bcc1791aad19de69e8d568c0b05e46a845d39a7a35422e5c5cb0e323b5a2e5c3510e2a3b021a8c3510e263ab21a8c3350e223a6a19ac3350c0a3a1219ac2fb0ba639ba17dc5cb05f60cd41a88e208b97172c72c42fb8cee0bec3878de68cef183c3838dd08c1f0d143828dba868b0c943818da4864b0c943808d8e864b0c7437f8d7c863b0ab41a28d66855b05e41928d52846b0904009837b055905e618e81791a7d00ce007800d046a016c20780328bb71d340fa860e892b1b5c4e582430d4e1a2c24a45d994fa176a2e6caed110d14fe576867689d72bb42ec428b85161c8a15dc28b199e0aec2e68ce2863b0a2c18e853f19a111fe275847e8e3f13ac38f471b8e361c7a3bfcf5b1ed91da67ac8f6c8ecf3d6c7b547659eb23daa3b1cf351e911d8679a8f468ebf3bdc1ac475d9d9a3b8a3adcecb1dc51d667668ee08eaf3b2c770474f9d423ae23a5cea31d6d1d2673c8e8e8e8b39ec74747419cf63a4239ec34b1cc50b766ed82dc8e77377416e47399b62371239bcdaf1b891cd66d88dc68e67360c6cc47319b0a366a005c00b1ae51c9e0058d708e47333c18e428b8e460a2c6544723994a32f218acfc106290d367df831486833f047e243239f7e3f12157c2af1ab50be61578d5880170abc0058d5c85630be46a042af8e460c8c1a6834105620abc684472385f23512390c2f91a850c567e1831488fb3ed423e447f9f4a11fa38fcfa308fd18967d086248e3b3e7c31244eb9ef613aa38dcf7909d5175e7bb85d68b9f3dd42eb45b99ee216e21accf0906b10d5e783835684933c1412485cf1e2509261248f208e333af438acea90e273a5c388ce810c0b39ac2e9c5cb1ca90d2e713834a869338941a443399c460ce22e8ce1f0669172e1a885d10ba638742e58e2c8ba7174c71d45d18ba2392216ecded05b90c7e6f5831e85ff37a417f45d59bca0bea1a8c70f06a217546f186051be517562ea8e008e1f3734383cdb70e0b3684381cd8b0e0335e437fcd63068b353c192c1791a750c7667082ba82f317340bc8345064a340466f831c82f305e469645cd999a14fe6528cb8851f30e4147435b986e0a3a18ac35b062a17347e74315862a3f5a1adc35b0a7e17347e6453f862a3f52275c4eb1f1e14fc7c244eb89d63e622ebc5d71f1a14fc7c145d789d63e5a2dcc5b91f1614fc7c045b989d63e521acc3590b9e3c5a1acc2491e490d5e1ab85cf1e290d5e1248f2286ab0d542e78f1086ab092478f434b86960d542e58e3486ab174c721434b8ba239421a4c3490696172c719434b8ba639021a4c5d11c9d0ce619c83490b9638c21a4c5d31c7d0ce62e88e4c866b0cd419c85cb1c5d0ce62e98e3c866b174472542dd85ba0cd43028dfa866b1754704431f86b20c7c3028df8863f175470342ff86ae0bfc3028df685ff175470242fb86aa0bec3028df485f7175470142f985f20d2c1588d0506710be60bc8d3085770aec1a48335063e340a15dc1791a5d0a3e17f85b9051e0bec15d82f90bad1bf64ea868b0efa1a021eccb0d07b22c622b2c96312be15941d346ef962e05dc1b145b396221cfc2d945eb95562ac455685eb0859177e51c84e1163104b612183f3026604b2044c2410176027404445af9556177a2d2c2410b5d15fe02085a4883f11c420f457b9412282c2bf857a8587000416583f105851bb6121817d029204b2375cad115aa2b5c1f48b148837090420d4213840e084a111cb1508a2115411146e9853e20da32dc6390eee0ba2298c65b17521982138cb1709de2d9c1384165848e11c40a181d9026e0592295cb1f0a622dd429540fb81f603fa05cc24501711b5639b8b108a5f14bc58f45278a4e2c7a369c531163d1b3e3e38b148d9b1f0c58a46c98f362c4a35fc79916251af63cf8b128d771f1458a46b98f822c5235bc00710891ad639c8b108d671cec58843ab87562c6a2bec001109d092e1258a8884a309442be46b18ffe2c5a357c7fb162d1ab649c8b1a8d4724d458d469d80020b0a34dc937163517c600185f08d33263c58e4697930e2c7234ac98916391a3e121812c875b0eb458d43af875e2c6a1d9c3b316351a2612386be8d0b09040444683846a00ca0e8c1d116210c06002830089ef092c27b41cd839a2c4203cc00300f1))) (q (q (ReplayFast.packedGroup 6 0x1d9474f871b1d6611f476388951dba127c779871d11ce173c40ac8e31029264e7b385ce8b8b1714588498d931a2c72483cb1d0c6e241a4c7c43b03a5263634c8bb10cfd21de5568876931721dc58d4989855622cc2be40b9873a02e248ac9151232085a4c3c8b3122a1a5a4c2c9190c2617e24bfc5e50bcd25f61c2897b85920c0c1e645fd9b8617f46ce8da68c7f2c741ec89170c7d22c658e890b11611b1636285b1055125e658e890b12ef267434b44778ee211da4bacdb311a636d24b8c27d036d17b61968b7d0655104e4b384128b1b12c42c641fb8f2226742f68b1a83ef07dc0fd8b2892db02ec05e821492d30f1c594495f8f2216124aec8e31e850ebe5be83ae92b3052c42749558c0e087a4a5c63b0c72085a4a3c0f7169e194a49fc78712772b5454e493996360ecc5a483ac8947017c25149378f221a5a247cb191622015c26c83610092123a49ac05501f524ce1b9832c9263203c3058658925f12dc495492d8ef22ab454e492b808606d22c6c3050b19034e0698b28925304fc347808508c1244e43f857c92232aac54e47b993a61ee2113cb1504562d34113490f80be2c320e8cb1103a22d0c0e9490d963a18cc483c9a30d2d22761e587c08f7322743dc444191421102391c723162d23f643c895491f70a8416b48f9938e2b4454e472390561c8a47bc139037123d609b8471085d23ce172806901ed1dce58f8559122e199a104c77304122c5244ccd5f1ac207d40fe821887b70b541ed489785aa12c4194488b93461a5243ac2cf06612196084810b16511ff6068821888ef2c7c569847685cf0b9c58c47fb8f220f6434c445d9622050c0ec81d080fb1174233807d0ff91d8658d8aad10f51a8e58d88750d451d7e58b86330c910d6e1ad886486af0d6c44b88991cee1d0426487570ebe1d843fd8f431e660d5c7798edd1d8e3acc74f8e8d11150ac63108d4d162234e40f082b11aaa35a2478c35b0ff51ffe1ad87fe91df225c3af43559132225c1aa45b986b616e2124c89704911c8631087208ba320c42e8433990620ce2307c621051e183c6ea434990620d2239ec8310e790be631082f891db18841584179851e18840bc42af8c420aba1a8c28f106218841a88ebe85f70a3c310883105f51c0e310828f0e050d16310828f06890cd6147862110620cd474c4605851e188430248eb851e18843078dce863b1884147831c855b188414782ac82c318841478160864b188414783251b511cce00587328e63002c39847158c4220c414787148e370d6c38d447f86b611fa38fc35b0e3d175e1ad85d68b9f0d6c2e7476391321d8a474c8990ec1239e44b835686b3225c77c835891cb226479848e391323cca470c62b0c5e085a46fc9af0cf92376315862f0555236e0a5868e830305f40c0821491b30534115418d8316063410a48d78bfa361c6c848d5947e291459548d38fc61f7c10f48d18d462f4c34d4877933a21da467c36f007e0cba466cb1f0f0e2b5433c48cb852a09ca0e3c965038e255a463cb17052e02fc32748c3933a18c434b48c1939a19b245fcb1704fa05dc13a48bd86d60db459448bb86e60b7c1b348b193321a5a457c7710ef22c54104829504e922b658c861d1d1522ae44c88971e6e39a458c8e5d1ce23a3474f8eb31d8e3b7477983571e663d0c4538f3f1e6209247778ed91d863abc74e88a98c3a3a1a453c35b1eae217c3bf871f0b9e226e23e871d093e225235cc6b9179217ea3b9c77316251c9e5238a3a80171884393800b1a960782005c2f900152266793840b1e51188667e8cff02710d6e3108b18851f0d6c023828e912f3bf40e18efa912b3f1c18a47d78fae2c6a449c0bf02ea2202448c177111f134c255488d8c7a34e2445ce691ce11ece0ec87b28ff32c5c05f87f891132b4c4eb8a9c910f085c28386a907c5220602d8880910b273454e4883963e245c43e4881806e1a0a43ecb1f15aa199a43dcb1b05b221de305858890eb2ea4279487389aa12aa220ca4f088121c616683cc90df2c4402e8b1109be05340c082d6879b0b8434e41c3879a26b458d41c18386070432b486d962e09f40bb826e90d30a6c58640998aa614ca045c0990115219e39f821e90cb3d5c3bf87ff10bf12147b3485d9ea23d8a15dc63d1a9a174a145c4bf0a8a09420b0c28b02c20aea42cce8710ab396c73841e19abe07846b0485384321e9401e81bc90a315642a98666909f11845c18464832b0654588484d86460d32425cd5f0ea63582424cd891b21211e146829d0fa521161018205042902e604d80b890873a9c75748419abe1d346b047fb9e9612143b28f551ece1ffa3e9c46d0ff506563558a6b0626065435947cd8f9a1f4a41fc39d020520f63408216907320e458641ed83da13da41cc29b01ed1f4e3e98b2a906f3b1c76e408b81161a1241acedd1de520c670c82d91c350b8e171869c889b0a5c22648199486293459548159e86200e7aa8f6690030bf410c47ff8e36173c23e871d0646127c1a647fd864208623fcc7f9162d1fee2358b288ff309f42ae4213840e2c543048bad04251f463e8821e8fe30a5c58647eb949e1b1c5358a348fd336446d347e58c0617e2266c46b099a11923f0c5ff0bf11f6658b826b16ca193a304cb150d3e1f3c36744d796360ea41d3860909ad1f5e1d3821f10be1ab2109c2070426) (ReplayFast.packedGroup 6 0x2b543b8867895d32c6c556858895cf2f343364ac584120c5c1f28b1287f30fe425884aa92772c5c14a826a8a7714dc29d8a94912b2c744d18515158a1a5a40ac53b04a108864718d970e6a36ac16e88491129087648b893a80c3088410e82d680a3014403085c88e97396c73b8ae50e823a7c3a58eb30eae3b1c5058edd0eca239c40a87fe95cb39dc45643e5963e242c1f24ae3963e2b8648b867893a3274451b48499b8217f430d884893cf130c4f3840b08492b6e3c883cb0d2e242c58d48d391a62c4a56bcdbf1b0e1c02569c76b0e452b360ab815b0fad25564aa8b1a80ff2c5414b822900fe1722565c085085925564aa83a892c3208433846a3963625843514ac380ea08a24c0c09b140125461c581c5153902a60548b0c9113206428945cd86f21682289c4d30bbd13ce58c8367168a0af2057c94309e502a6057851d070a2c6c289852516260e2c0548b15163a246c00085cd015e14741c28b1b0a261494589838b163a246c3bc899d0c66124430586970d3622d44a289430fc20aac49645cd962e0a5c2e6473f9482298c51e45cd96262c6c58e899d0c161a6c2e68a770fb1173658e897906ee22d44a28943038a1f8456541c58efa1e0410b40a9963a246c1c28b1b015200045618b13038a25e45898b1d1636261c2e68b1d08362c6a2e6c63105550bde34687cf0e7e1a220f7cb1909be017c1ae41c595aa1dc444288891636261c45a88a10556184c4c281c5130626044a881ef05ea0bdc2e6886a95970aac54e4ac58c620aaa561c38516362ab45894ac18d521a02458cb1d114222c255fc63905711fc63f887d8956f1dc4444448b89c2122c51c43e989be0fa2558cb1f124219e2557c5470a7a262a471cde11042377a157c8e3055e2a946aa42af855e35b2552cd5f1ac235345b78d4a95372c4c555867095332c4c3bc8aad0c1604e44078670952f18b417448818dba270a1f4c55307d105ee0bd88808ef71dec5894a9583be076c5944a93939a11ec54e49538c0217e24a8c95117ce254a230c013001e1ea42a9814b08c12a4651d8bc314612a36014803103992a2e18b8a110d1d2a267598f671d8e3d5476e88e712b925de69c86771ad235ac0f08d4b0ba513a658b84e904dd096e58e825b12ed11362268b1688ef00040958317108a2c7c23b8b14950f2c4413d8562810f021c1b9406380c62c32542c0470551256e15f82d690c3242c58e46a390c21a8a43cc3a7043e21e44ad4a838b62198239ccb1709de2d5413947358e721cd46d98db51b56367c5bb8d9c9503284429e852a91df22d451948c7840e231a474c9bb0d5d162e2c586ae8ec723bc3b1435986b21d8a19cc35911d10bfe17f833885f30be46b648e3855e35ba3b1c8e30ec50d2e4718f4486930d24418834b1cc929fe1a48e6094fb0d2472f4a7b81962c3253ccae10ab22c52270c4e1163129de0658b0c9043208458949bb81962c322a0c9bb1639123e247854094bb166452e4a57802a295a4f6c12b13d9289e0938123116a26aa4d3c129134d02e601080b8842708241094a198256289a4c3c90314311dce2a987729187261c58e48c191822c7a440c0bd110121c64618b1c8f330fc443843638dba0d8a185c30b0f3117ce2a985f2846b003411a4887826a221a4bec40712f91ee649187b891a3234458d428b87920a2a365c7750d0e1b2c34046778e4219da20dc6010c26106a511cb0d013603f24c2c76f130915ee5118b14893b12742bd88170cb91ae614f82970d722c5253ac553162929ce45a88b3042d29c6568866c81ff2c3407f8b550ca52756586829b13a929b628a82aa897f12fc25d8b2894d32ab4333440595aa199a06fc0df1651100e20184050429299e3bc866494cb20ac3c387c491cf3bcc47343e7963e278c1f34a6180ba1a0a52ec21704f61a943b68a3694b72c7c45a82ab0cf12966065837694af1ea41e644bd897a11ac2164a51963e240c556887d8ee221f250ec903143916f62dd85bd065128de3458680944f049c480887f13d9288e14b838294432aec33e4a1d855628665568a178ee224ea509c887042d28461fe83ff04291e7e3ce879f07fa08524d0cb13134219c24c2c6031309221e09481250eda221a1bbcb1d133a0dda507c0c701920852506c5990b45282e47788e894130ab418e850103c2352a1e1c3c30c322c6a502c99d1635280e4ce858494032c3407e8b4509b9239676c824991ca3bbc12449ff902227e24fec1131619274e586805f0971197e32e8b9f0cbd219e3a188668c2f274c30b47838f0a1e0c10b43c39d9e0f0c76849fb99ba336c0898b0c93f3160c5e786ae906b3b1c41a88e693ef0b642be49ed8b32216c2be47198e320d524f4cb1d123619fa4f2cb17116622d445182170f061aba4efcb29099e077c1ee48a391660ae2290c8a30a41277679b8f3e93ab017c32949d380be2c424e4c63b0c72141a4e3c6e513b628c24e1cb1708f22ebc33949c18d762ee436645478a8e2c4a4dfc471028a213a4dec6d914d6276c51c49bb922a085c459867e93731dbc30987e08c6f18dc6518ccb02c126d6586829701f926ce10b89af8c5a17fc3b78984935b05c40ba8214935729ac13d8a30934f0e243f249a1979216a2066c0cd0431267e58a8d9d0c3626566d38dbc912b1cf46eb8749063e13241a487571cbe23bc73a88e91d16)) (q (ReplayFast.packedGroup 6 0x1ac2066c2b90b3228e2024c0490199307e6b487ca97df307c194455b946a2fbc51841f583ea156a617c59904f628e2616ccb71a7214041aa88410b6930ae0b88aee90eb0da443a4c29852e09d2613ca7310e130962ed8d6098473a1c5a74c21963e2ab43c0866492e3010c4b84c1f866e0c9a49bc937065130762e98500916f22dc58e4969917a25a260dcb1d0c5a096a4b4c9690ffd30661b48300890f121c7af49c38f0e270a60bc7050c4130562808d9293cf279c51a4c1393e627c42c4484d8a021c02312c84d0b72127e312849e982339747384c0f8e022d5a606c2491cb63b647388ec318173a1c5a78eae915322a45a74c099abe358444c82450e992e766c98b9c910320ac4404bfd92ba3e745fe4b9d9b3a267c6d38b9c980f3b0c4724c059ba60bfa601c21906e60c02600c04106de0cb25ffc8e70eca25745fecf551ece226e2e7889a97f7130c51c4bf9963e07141f24bf7823a2ca25a0c9c50e4d200e42c8b4e8fff0cc45a0832e89131d944ae88030ffd121e243848904312fa614281b6956f1aa451b430b80b202f418547ab84161eaa2e1c4eb0b8500e65568ab6806700e40194be592961a5a55dc6a70d951c3e55d8ab516550bee17d861d0e1d24b64eb8ad1125917562ea870e97c7215c4894be190fe09ea4a3c9471619299e58f8aad14cd2f7e479821896ef36cc5bb8db487c71a9c1f14bdd962e1b443bc86ae97b72c74539897897b31a943404bd796562f564138b9e974710b4214854717452f4e58b8bc196462c0a3c2c78517812f464158804979f2c5c36886ae97931a4c4d04bc7848629ca4b0c209040e1aba345cb1314ba085c588876d0d1625842ae4bbd9a962ef458841a5834a197212ecabd04b921667348b191ca6187442c4bc58db21a944e84bc3933a19625e0c61312a52ef63028bbc8c0f0e9c30385908c87182c3214bbf96ee08625dec501111a0d52454ce691632397473888a897771a8c4aa475390b616223a6c74d0ea6087a2acc5590aa619b25dccdb31b792ede5158664974f2ab45894b7996f22e9c32e404d976e2c5a01ac03500992ede13c828904e52dfe0c2865696fb18b44dc4b699d623b0a5a1c547071610cc2164b2790b6262a504c4d316311afe3ea86be91e3336c4fd802d04311c7638e849e81bf0ca419680d501bd14d658f85350a9614ba471c5350a722ca2418c547157a10923a5cb69168518865be8b7f0e9508865be8b7f0441172e5bf834b11e10d565b48b2714110a3e5be8b2716d2238c1aa8831051e18842e58eea86b72dfc1ad48a796fe229a1abcb7d16fe0d5a455cb7f16fa22aa5d4cb7f11e11ffe5bf87fe8e1f2df4387460f964e2da4307474f96fa1d3a264cb7d099105e6593817886a32df45938b6911c60d4217dcb2716d20bea381cb2716d21c0a1a2cb2716d20d12302cb270c0923ae5938b6911d50c765938b6906390ab659382ac82c32c9c0b0450196d21402192cb69164e0c92399cb690e65002e5b4800b1b06366a38acb7d16d22c9c471871488fb2dfc23e449f96fe127a5a7cb7d1d3926a65b48d808f972da46bf46d396fa3a7a2dfc5bf169e0cc22dfc9a90b7e1962321c9a90f9514c6305880f0a62069432c4531901e190c5d485308d0710b421986d2809b01343414b73963e1b4c5b98528839307c40e44b4f83862d3a5dac209040e19223e8c7cf0fa12ece58e899d0c661a5a5d8c03b00652ebe04d86529753011c5d3c1c306512e96099868e974704e43384ba18522043c511413d827a1a3a5cfc6331009038e21280e308510cd65b48b7d164e39a419a489b96fe1c7c44d4b9d9b7e3624380492b898629244954b9b8e021c1638282fe9733010c09f4b978f16278c5584b8d970a0c9a09fc133006313040da4029805200c4276412f827e04bc3474b8989820c9a5c3cb1f121629a25bfcfaf14f23ec25bece93163a246c74a473196d236043984b7b9b5a17f2251c4a316312de632e8ba10cc12dde3ea823d16292dbe371816f1621072633881c90d911eae09987aa96d72c6c47f899d0d352da66ba82091aed235e58a8d9f1b56235a5b3c1190ca52d7e020836f0bd92d764ae8f5496b71b743144b4987962d2249ec99d12792d5e38385d08b1b086401f858c96a30b545a84b55860a225a5a9cb17052e283c3ec4b518a7a10b25a7c0470cb12d2e16a8330969300fc1994b4585aa108a5a1cb27113227ec5044b3b9b6608e46da4b39847a361c6da8d9113292cde14b817704fa02fc2b98276966b0a5c05f88be96671e9409b81b8966308dc45e4b0f8c662c3a2bec217122a15f2597cb1909b20c141ae4b2d94e628c2590cb21164f328465180cb16191dee6c98da715ad0826104877b162d2c9653e8e748b572c6c4d4860b0b55229644f88a5042d2c8e3ba8777042d2c866658160961f20442c14b0b8dca1a02584c2d905aa21da016c02d008a0cb2583c1050226197a536c87114d92c1610c82d308192c0e58b880f0c912c0609c89a095ff2c5c3bc864895fb0bfc6de8dd295cf2b9c33c4afb87de0ef257cc13903692bc64ce8af095ef1aac5034af5826e11c4211487790ee2c6a579c133084901ce1d5807307652bc6305893c95df052c09642ff91c60bfa2e8c8e30ba10c7e471831e8e77238c39d42dd91c60b7217dc8e305f50cd6471833495db14f41f7842c95d7) (ReplayFast.packedGroup 6 0x113662c844c943302fc63f49ed98c22c5a4eeca81163d269e6188b1692ef18cc58e490f972e2c7a463c207166d229e0ae8acc90b32c641ec890f06c120ee4638b168f57049c4f647318246269a008c01114ad02e600f80b88cdb0ffc3d5464393962ada300c76d178900ce05e80328b37190c58d448b8986122a17fcad3162d0bc603182f085df018c17742e3916622d42838cbe81972c4c270849d188e22d44598b0d0982111c21b839f05c6137c5888b1701962df466040cb962a081c64880cb05fd12762238437073e0b8c139447796022e42139cb6f09be2c442238437073e267458b8b0d02ea09cc589860b161a1b8436c8b6f088e10dc1cf8b1709c22df46138c95042e29cc2618a1908ee2e445a18c4a84e7136c58b845108aa2c5410382971922013413982270446032c079827f00d603d434b88b708322cc41b9439f963e2b444eb866d0b3620ea171cb1309c22c5c1718c47116a22cc1cf862d042e090c6138b0d02ea130445b8cc5052e137c5888b75133a115421b84470c1632fc1d1821512fa295c27f8c49084d0e7e1718b17198a2dd458982ff962e2c340ba84c109c2311c45b8c01116a22cc14b8d3911da0abc39889a9164225dc3e58d970e6a372c16e8e530e7a1874734874909be2c446a585d319961d2c6c98b7b1bae0c7c53e8e751d161b4c3a78ee5133a11442298455086e111c30c860b1986367c1d1822704461dec75d806b1ba61d5c17f8859169e3ad47638edd11ce0d6424e897d042a26b40978373073e300a24ecea51d5e3b0c76c8249069612747ce8ad113ae07142f58a9c893b3dbc4538c4913b90e7e1cf87fe82eb05d45d842e3962e2c34662829709be2c445ba845108a6115421b844709c22dbc36c86e119162ec41d18227044601ac171862d042e0004096821485c72c5c4ce86d9192626dc4d88b0d16de2ec45ba8697116e28a453986011626331c55e849d15de08544be8a5705c6164427f89671286281c3508bbb0006300c26088f4998f109c57784ff079a0852662c4df162210dc22384e1162a322c62384c1116622d4662862d184e2c4c65fc21714ba32fa662c4e1188e22d445984c1086e2c4c661c9b9198329746138217197f2e443b681391581322e3558adf162e2c344ce8b6f0db21b846498c8b14f618b44c18217098228645c8842d16a22c4c09c85470c161a6c4d0894510421ae41f04c8b933a1a5c53989b9162500f601e810703ba014c03c45d199161742452c50711492dce5088b72926b2c34083893498ff09f463f4cbd813a085265dcebb1069073e32b8acd039d32e653e8c178e02305a65ac05502320b92659c2830d090b6e16d869c9963208413e86ae995f027407b425d84ba2c4a3f2c6130fc932b60b58167042923ae47585d08907286415c44818906120410c4487890e3d725ffca0b1dba2ffa5d7cb0d13fa2eba655c82b0ed62012654c5c900d608aa2dfc5bf0659329e6de870497432e845864c7598ea1dea652ced919473aec7614a898da62a22650c9fd06e5183e30782fe96e714f41bd8b729077151c21345d98bb220ea64fc62d0c62085a1b2cb1906e6086416d836485c72504171837b0b21327635386fc96d317545b44c9b962e2dbc13d83e10c261ae247ecadf0fa20e9c47e4c99869e0d4c07b48a5914a2f8c10b4c978a021bfa613c9db184e141a64ac9bd14e628ea06ec0dd01f52bc655e8af099272c742c28c8d1319324658b8297040e1f62647cb7d14b932363168a729917361c475449d893a291440f8a2099132c7459ec99911421a62543c29f0d72184c54341bb963a228461e8871188e18b413d850717c506e60dd8b3d03710ac615887ca990f25dc3e54c85853e19ca641c95d175132063e98c70987f102c1f78a6697832c743198bb3116a22cc58c8bc1187d31fe4d6864a98f3042c63c4c7d84fa05c45cc4c7b8c7229ca63cc3ef11c6103263bc76b163a203c3198b1909be2c445e8c6dd17a131d662b8dbc91bf292c40f88de8c4b09247b38f3f0b9e3d4423f8f6308fa1892639c899031e16b2638c8e3084d2ce6280800516722262637ccdd0232336a636c857118a09ec20a4c6b916a22cc52e4c6980860f442628bee98cf09ec37e4c1b8252306a5accb1d1626182c4ce89a10c8a1a5a213c42d16b2109a625c7390272312a632c54708592ec60648bb08b13151c29e858898c70a6c13b4c618c6630c262fccdb17ef046c5fb41c98a8e14f40e44c5d8a0e189a62dc953042d2a1e10b8163150d316658b820716a6051c62a4c578c36367a62ac0c70192283c0998a8a819b196c46a80cc977f01045c442399b6636d411c8bbe8f57059c3d54c53854203da622cd9f1b7a2b5c62289748e0f17443838c519b6636d44ba823d04721832627cdb31b6a08f411c837297d3076c5f44c4d86963d52179c06305e5312e41089a0989327146098a38988f2c744ce8a310d2e21c43168506985b29dc31686310d152ade3b68ab6972310a45c884228e9732dc69c8c2d0a0200143a545d59ca62c64734861d0ba931164258500834b069432c4c43962235340f08344983b34e45888d4d03c23072620cb1d129622c261fc4df162130f658e899911421a5a018c043006130ee123821898730aac13d8626986f0a3413a4c359dba3abc4738ec306b223942e54c339bae0c7a618c76b101e)))) (q (q (q (ReplayFast.packedGroup 6 0xb743a48b131b0e03b42608b17163a266473484e107de30f47728dcb0c323dbc0dd860b0c5a3d2c63680df0266086c07242219b6636d42d387dd0761086e58e8c3d0c6218b44508aad1872086c3a740ed963a2284393855b139e1cec13d40e5955e3e746c884851e6e109c219846f0a560dec75d8ea5114e132460487570a02282c37f876518ea1c6c602834114fe0c5473a871d1d162a242e740df877a20c43c4402d805a2c4a050c9ad07c100b60db8f4b0c3a2c5c58e8b75045e0fbc7298d3911da137c6a58d5516222e0c77285691b9618642708f6f055e002c0168b0d1996010c13e817502c2174c3e58d970e6a11f406f8b1716ea2c7401681b71e9608bc1f78f6f0141037e58a8d9f11ae0a5c61983e114fa1b8c0b8874501be035455e855b116a095473482151cea3aec34e897d0c163a2c28e8ea50d462dac36989a91f3a25943ab8273184639c472d8c050ef6035c28040df88262c3206ecad51109035e6af874d1ac102860218d3911da137c6a58d55199605842e987cb162e3b942b48b110c3218747298dcb055e26bc1cf8e691e6e03542608485116e0d4c1a78bef10e203741e58a1d1b3a3a947ce8ebb044100b67298dcb1a7223b4157800b09be352c6aa8ccb02c2174c3e58d970e6a11f458b8b0d02ea08bc772856907de06dc7a58b1109962e0c26d86191ede18743a5899d1b2639a46d685fd0e9230cc53e8e751d161b4c0168e691b26267477286191b9626bc1cf8f37090a361c37f8c75180a396c7388c2314ae1d645058765079a0d1a016cb151b3e154c14b877b180a396c7388c2314ae1d640168461048605c40a58c9311b60f8411583d90142069c0d480ed17de037c594835301ae03ea016cb15161a104c58a8b0d09be2c445c184e11ede0c4c12083a3013a10d40a28383140201d405183730ffe035c30f80e501e2164c60185a1005a1fec26188b3116a30bc213441399320274207431386260852069cb15161a137c58884cb1706136c27083a3013a104c21a814507062804020807501460dcc10c8c030ffe164c0694413962a2c3412083a3013a30bc0a283831402131c03a893284e708544be8ebb1d4a3b1c7578edd1d86239c76c876304920d2c13943cd930e287445a8a6c868f12147ce871b06820c5438e85cf1ece3d544ae88e71dba3aec76340d58982158458684cb09b62fbc19680d506860d1c1b988f3108e0a34638439f935e2af46358871191e216c10d87aa84ab2c5412083a3013a16640a2848b0bde0da41a18347107d08be5898b171a7223b426f8d4b1aaa18dc2e987cb07de06dc5888b831ede0e7c58b83ef036e3d2c7b7822f017e2c32117c61b14ee261458b8e690c3a394c6e58d3911da0abc00584df1a96355431b85d30f96365c39a847d0e92095477285691622136c30c8cb7133a1a5c5868ccb116e31ac5398175018e1d2c79b8243042a364c26084851b0e3aec4be83cd1b5a17f460086ff1d4a142c27f851d186631d42648427084a10347ce8a7d180a1d5c21a846d13f6088473a8a0b1b3a22ac04d8b57045e0d141198d5f0336037a1cfc39f017e2c321cfce690c3a394c6e58d3911da0abc0058d970e6a11f43a488d7186629f473a8e8b0da62c542a98d9f162e095453b82631e9618644ce83770d2e2c3466583d9116e1d2c3bd8c051cb639c46118a570eb20e7c494814b0b9203cc04d8576873f3b94507831392fa0f3475d8ea50a3a3b1c7578f9d1dba3b0c4738ed90ec60924171c34b04e73d542428f670efe226a129cb15052e05d41d187a88463283c586421b931a182c4a0893c836f2c745898447086e0e7c58b81b7040e032c021827d04e61304228845509be2c442658b8309b62c3405f829710760f840b88231052e02fc02184c117de0f1c13e839f09c2094c56f8297008602fc634839f116e0b8c19682410c2626141a18347135a260c07d89470d3a255c432821b0939094e2ad84270852238c0c781090566086c50042318746103c1968c6908a2115426584db0456088c0358373046e08c44b441b79626137c5888b150d562b7c065804304e613045f783c705d62c5c13e8447086e0e7c26584db09c22c3405f81b70626137c5888b170982111c21b845109962e0c26d84e1188e094c58680bf162a1aac56f804318d20e7c45b82e3065a090430989850ede0d0c1a389ad13061b34172869d12ae1f5424e886486270c4c58b84df16222c3405f8b150d562b7c0218c69088e10dc1cf845109962e0c26d88b705c60cb41208613130a1dbc1a18347135a1ae44c186cd05ca1a743ec89570faa219428284128627156c5188697084e10a44ec89db150e151c4718139031e1f6408482b30412182c35f41b7962e2c3405f8b110d562b7c13e81b707c20a7c35c83130d66027c308861300c6176c17181050ff603fa24ec4ff082509ce5898273093a2c5c13e84df16221b8c2238437073e132c26d8b75150226245864a8180862c5c13e86e3073e2c5456f86ab161a02fc13a8c9b051a21fc45987ab0982109c5f783c711c5262605f8c28802f005c0098a8a8e9f049c09589888e77048c60d43498e760d2216ec2dd06911cf639d873c88fb0b7439e434188fa0d02191c47d06451b4e369874e94af1b4c75a49a98da63aca17cc2f913510abe15789a8863f376418f47cb9ad61f2a110c00b0441) (ReplayFast.packedGroup 6 0x9bc0738b0d0216211a0b1c67116b1042650486d7162e1c9c58a80cb1626186c6ce8d3911da0abc6c38d951b5637046a58d55019a174c3e58d91133e0c7c6e58c0514fe2c74450899900161cdc1a48ee51ede00b40848b0d02c62e9c3b888950439058e79b86191d4a39a473a8741099222b44d4875914162c5c13e8dcb162a0fbc589861b1b0e2c446ce8f9d02c63cdc30c8e691cea1d0426488ad13521d645058dcb162a186c5888d9d07de212c0ca8501053e1c043ec8b571d76141472e8427086e0d5a0b1c1631d5e169c5ab87010a02357c6b0884103fa135c2a38bab081a09143eb41639f3a3cdc7648edd11ce25741ad8f3f194a0922084cea514121b5c58b8727162a032c1f78b130c36367469c88ed055e361c6ca8dab1b82352c6aa80cd0ba61f2c6c8899f063e372c6028a7f04fa2c7445089991632002c39b83491dca2c4430c84e11ede3cdc016867102c600b40658a0907de2c4c3388ea50dae2c5c3938b150c36367469c88ed055e361c6ca8dab1b82352c6aa80cd0ba61f2c6c8899f063e372c6028a7f04fa2c7445089991632132c26d800b0e6e0d247728b110c323dbc79b834f06a60cdc7348e7d1cea1d2474584c913521d645058b0d021213441098771112a08720b1c0111cd239d43a088ad099226a43ac8a0b161a224c18b826d06c6193c4d6829f0482084c64488b10ee22b5451a89b1136e28742308a4b1482058c3e686d50d76159404f8cb311a1084e7528b17162218647ce819509ae084c2238cbb12b906566e58b150c362c446ce8619109614043808b570b4e3abc7648edd11ce25745d4819515be1aac37086d9193604ac4524727817e2c3236bcb1518ee2c4a223cf9d088e2ea235fc80f173d127658b880f0c661272312ced90c491ae61058aee8ce3151c55686828c9b317c66e46118e0a315c3074609863e0d221cfc0bf073d083653f8e74819728240654089841a02222fec2871029118658a869f0f9e11822e5c6d7107912b65d684ac8b7333742a68cda8b4f39a458c8e5d1ce2187461145779ce22d5c72e44ff8dfe31d2263c63b0c72252c3dd885b12250d363b587d10f41078e34881e286470c8c1a6449f962e1de4407875e893b2c5c3b5882b0c9911ee507864a82a7054c5dc4461895a2eb43044451933e3012223c451088e149a22acb930a5110a60ba897d062d104e260842e873f09f40b48c62868f05842e943139d1626a212ecebb0e21094e04e868484372c5c0b488ca819b332c0b040cb819600b4129825d1626182c407821b1632137c58886dd09c2156c4078b1d178231dc3198a73161a2c5406689610482101c50c42539632032c270802d09be2c445898abd162e09f40218b1d161a20ec58a8601135e29cc2ad8b5909822dbc57c40cb8196138418940cb819609741294313963a30f4450862d0c621664393425d9552138458e8bb3133a18cc45a8b1911661244549847b09be26dc4d88ac7129e2c444a986dd185e23544058bd484a7032c4e68aa916262c5c4c38b15040e154c305802d163a26745868b1919220fbc53d8a590d2e230c45a81c512a2250c4a78b6b05d225f45ed82430461086e589877504b9032e75d8b1909be2c445868b1d09c200b418980cb073e111410d8bc11625032e1f78619163218747348e531a7223b4157800b164219dc26f8d4b0ba61f2c6cb87351622332c3a58d931b5a17f439e87491b9630cc53e8e751d161b4c3ab8b1d01962c5c4ce83130d2e22d44618ee51f3a3dbc0168b13191e2c546cf8553040e0edc3bd852f180a2e2c72d8ea5068d086e203840b0dba05d4562825304362c4a1cfcb13019b2c6426f8b110dba2c744ce8585136226dc34b88b51186138463b880f0c162c8c58a8bb5173e154c1db88270a5e2e2c2c88963128a03321a3ce711352308c7638c3486272c6430e8e691ca634e447682af00162c8433b84df1a96174c3e58d970e6a2c44665874b1b2636b42fe873d0e922c347728b1d1f3a18647b7802d0c6629dc6e580cb192230cc58a8d9d173a29f46028e751cb622b473886d318461d5c52b8ec71dba239c3b185cb04923b647618eb10baa09ce5898d870c36303a016c49b0059099e7a08f511ed2173c23f8341062a127c2dc84851ec5095602a8078845f126c01641f99d923b72069cd5f03f23582016c0d3005a2c743198c3c837708340dd422b8ed62202084c1050212041c63c421b8ab6180463588b312962612069c02d01a609a45e08b1283772c5415083a282a7367c58a8c4516722b5a076c633116a22cc5e940e582b2054c4aa40d58c561e12069c02d163a2ecc4ce8633163222dc45a88b3161a0ddc26f8b1101ca2c54589880f16462f045da826704b215a40ba80d50c162c5445988b5116e267455e80d304ba19c43d48a7302722a5c46d8945042a25f434d40d587de035402180471261039663b8b12805b00b458c40df984a357a016cd3911da0abc00584df1a96355458b802d199605842e987cb1b2e1cd47348b0d09c22c446e5861d02ea03b458b802d161a05d430e8d3911da0abc00584df1a96355466581610ba61f2c6cb87351cd22c446e58b1301be0e7c58e40df9b0e36446d685fd18660b743a484e1162e2c741f78d87098226647348c3d1dca372c30c8f6f135e06ec3058631143a31b47a580df02660392076c8d71866)) (q (ReplayFast.packedGroup 6 0x14422ecc4e11471119e411867c88c7119c5b0846285df1ba42ec82ee94b30b4c21348019da20f0c4004a5580ae0f724e1c9c3162d17b625b85ec85270a4c159c10f056528661b4832f064e22dc18384c3115a264211bc39d046e219223cc583179611e2456c8ad1469169e2d38a0996c607324f3c14f05ad22c658c84df00be22c40f74971896e25c215ac2b51619012603980490765273e58f8917080a2fc44664089811e022202ec215030201740eb499589622d2a161c2e1058526463d4898985be0fa24c2cca31dbd26061ec8917131925ce02981d692d7291c2d14969983e18f464346df82ee1b7c58b496592d625cc59549598aa62562449c9c51125255e1b78bbe92a31e444d18330886f2c6421b83690bdd0d4658c84d305c20d72147c3510e320a3c49fc6191d4d1f763ee8218927b0864168840c856f0b2c15b49339db60922488c779122124a615080b6895312a458945bf8bde16fa0e8c21906e60b7c279407b96221e9410c814303a101c6038807a8e8b0c3c3a244a989522c7416c82d510ef2c6c485887689532c641828b19126613640b68b1d12521e442b98b170ef21474281899d093e203c4d1807309521ffc14f85c506e524ce58e8573093e2c42494cb1d122e15cc58e89290d2e2c5c3bc8a2f06c524a62b98b170c662c7247cc4b315e523ae5558795153900be039802e91d32aac47440b9817208cc11d8b2891d3245c47c48d9962205b426c83fa8b971a9c2e545bd8b7a2c7a0bfcb1109b2017c0bf46178d62192430b48cb9632138415f835d11632e141af4415882a22b65f98a32915705a45b78b11112729ac51c43af842a103c1d7476d8eda2f621d7c18114c101ee58d807b075e224a2b2c721162235346aa85649117364446b8dad10911aae58e88a11115028658b827d014103fe59e8b1c80ef053c35585c880df01b407f807700de0eb2036c06700da0eb2452cb1310362f2244dc60b133a1972449c07b00e20eb2442cb1d1636267447f8b6b12821612192cb210e42355460f8d93064a31d45894881857227e2436c5bb14aa1c222fcc7770bf121865248a328c230d14308485d9b3e23aa41fcb0d013a314a1bac37509ed20f604f80f681030254040822490770dcc2f6459d963e245c2ce43fb83ba015c1fd4833962e0a5c42287d885c73d2c17147d7896e22420fec30503f9033e06780b506bd16f62a9841083fb1f5c58f8b1303fa102c4818a6683fb1f5c58f8b13155a1de440684d90b7a05b425884ab17ba07f45db8bb28fbb030c16f84668b7b18cc58e411f823e16f23ebc7d716261dd43bb8b1d11fe29cc5d940b3961a0b94059839c87130e2445247d7963a2044319816d0da20fdc26c86af0ae612c425547d5961a0e7410c80971401128e5658424816702cc25147d1961a017c4e98c8505c902ce059835c8f770b9c1ae45a7853e169a1c0c3810b9104ee382831f02751e2626487568f0b0f640a8476385be117a3a6c16d0e971e940eb474582f60852393c0a900211c0e123893282ff0a840bf46e1933a2eea36bc2df04311b5658f877907c904ee53e813a87372c7c3bc8aad07350c565868baf0629101658f878708091a4647086ae87430a841d0467180ae0d82327c3d90921189658f877914d104ee72d8ae51cee26a43a08ec70da61d745ff4017826204ec00b45fd85420fd22e1c639130916ae7a5848510b9169e0a7872505ad13fe58a82a109fd15960f08c1e8a0b050c0eb450194e6264227fcb150aa605342e444d7962a154c46c44d1901a2c8c3574481932a3012153c4b7054d0aee33b8c1f05761f2a230c3d3122502de5868105130102c605880b706bd111e0a18471109d10de05880b709e5106e4e6893e879b361c6c884ff16250e6e3338bf50cc90e5e13488e886c7203c31986ae86b736f418f4357857231721a0ccdd19b604641a04353881628c21a6cccb02c10d064fd84810c990bce2e182f2866f0554348834c862b046410c4037806e137c58c42738c8629cc2ad426f97ce16aa136ce8b0da509165ab861b162508be58987030c362d5a109c9e7146107f62b98861163d00de58e88ff006d06de05f886c832b2c5c10880c70fb1042e635855a821336444cf40cb90561b7435f4009936e2b744198008806f2c5401b8c77162500de2608d3911da352c6aa80371642174c3e58b151b3a0abc6cb8dab10922c440ca8b1f1412332c3a5877b063e372c6028a7f0196042472e8ae500161cd41a48e770e821b4c7b7822f0b4e2c7c79b8f9d1dca186452b87591416042c76e88e712ba2ea41ad84371e7e2bb41248ea51db23abc75d8ec2832b2c545898163963a106c4ce83cc806f058c260803682c72c545288b1282173aec76341099b3a09cc58a40d386820c52066c8a1146900de69c88ed1a9635546ce8b150196282424283ef0c323dbc79b802d055e002c5898d870c36365439b8dab1b823b9406685d30f9636444cf831f06922c6426d84cb006e394c63480430c3a29f47348bef0e8a39d41e583c71d163a9464086d31352034c3ac850114161c043828e5b1ce2308c7578ec91dba239c4ae876702122c5463b8b128213372c0db8b571e9617547aa87130c4900de58e80cb07de2c4c58a802d11421b5c58b8727021214f45768425027204cc0b18b1704fa0e5c1c2839b070e0dec2fe89ad006e) (ReplayFast.packedGroup 6 0xabc0058c871b2e1cd469c8f9b163e394c5898c01101e1a144008a931e6e27ec5bb8d8706aa222c1e6873d063e29f431087050e02310c3088d9e827f2c74450890682632bbc5d28b1502921844588409995de2e9458a81491626032c588401796322c744dd80170d5622845f58906802f2c3458e80bf018e03240538b1b04d2099412f82571376093400b8269014e2c6c5868b1d0192099412f87910956026458e879116261de45868b1d09561afc0538b1b04ca097c4be8a0f0bca2e9204cc4b50a520dec589809912fe29d204cc6bf0ed6154c58a40179626005c58680bf101e029c58d82d5163a09a4132825f1376093436e87f30da212ac58881310d2e257c26088a307b21ecc2ff87e10cba196404f804713aa32841964017802e032c58a809912360dec19e87770fc21afc09f809f0bca155209fc5530969026658e80cb01322c5200bcb13101e2c6c16a8b1d161a2c4402f8017008e196414185ff067a0eac18d85310831005e5888b1316362c7409f81bd0bfe0cf429487790d7e14c45868b1100be2c6c16a841900de005a0decb0d1622017c4078b1b05aa2c7432e86590b6204c434b858511660f6459186bf037a2c6c0378baf06f62c5412189b2837b005c20c413f961a017c58d82d5027e06f4260821506f6076419687b506e60cec03745318262193a19ecb1d12360dec5e38696802f0dcc00b81cb042a0dec19e87b48263246c48b8528802f04c400b85e28a5f130c2588a388957029c58d82d5161a0324132824d0dba1b4458887ff09821ecc1b98073070a0dec0a48c548923151c29e867a88f70f2c02187a287c712c426c84aa87a719845bc43678f3225f455842c79622077452a423189be0b8437541c987a627e2053cb13014e2c545868b1d0196203c4ce89bb0ed62c64461860306f21e3440241b58a0e2b02053c25f04ca06d458e82690bd226744dd88c311fe2ecc61e88b509820b1c5778553076e08c4589852f014e203c305889b164614c40e442c7836a2c64132825f15de08c405482c2847b0b1c16d42278eea276c1f1400586aa361c3808b2105760f345898705044e2ddc4ba8005113106d658e85e9163e08f454c899d04ca26ec12684c1036a011c4988b12847b26ec1328269163e26744858b0d12f21e2c24883d91022097c12686d1173e1e345328b1508f62c7c4dd8b0d1216267424883d9102225e43c586d1173e16743c68a65104e22d44d889b71632097c170823d06ce253c5c38b1286cf254c52d82ab158e222211ecb1507b20d9c1ae846301e6030c11e857a88f711ec32388da847b08f4364478d9632099412b8b1100be137c45882d705c21794118478b8f1a1e2c53945e9817e2c3209ecb15029a17a2098c13102790aa645a82a89603100454d4af99d863b74572ced90fc7239c124835905c5176e6b08d5f1b6636d45bb87e30bb52b8625b830516bd2b7616a8956831f07340c782d68eff1dfc13345fd9b0e1bfc1a6c34d1839000e5bb8002865f0b3c19741879622061c02c85fc88cb2c7c2328a7915c11a1e4dd867e806304e43438030920b00840118b19060a0dcc16f84d309e51fde1f787d30855000e30d8975162a000c59d82188c070ae43fb8603120a184c2fc490193b2240256bc8a1159903fe07f8b1c95a70abc590872083a72c440e98b4703a92b3636888ac947727644598a3a95972c7c2a88b1f0ade081c297406980d2089603a82248a670c5c2994ac5916622d45fc4281840e04265898d870211094614082508d0b273434245118a22000c40046918d222c5a364cb13155a182c36440ff91fe03fa55bc20f17492abe169846f17452aa63198b1c8f2b1e5458f4a9b896e0c144474a97962a367430d8b9a8f2b1e54342caab0cf5023604680970d092a4e20f892c880b151c29e8404951718cc58e4a71963e0c5c22a459583b204dc0df42cd859a16522decb1f0a7a0fbc2de4a598aa60fbc4df48bb917608624fccad114e22f3433c425d8492097476d452d853e0a6c23c4455963e115429649c187de24b610c80c314b103463638892818b0314068842292530a8402f81d6910312cc20f4661808e19820dcc13703b206e2439c16d10e5192632486af0d622c4414f805f05ae05ba308c78717a1183e27084d31521172e507836289df208440784ee85f30be46af82af11da34e45b68d6085db011c17644c78c222c4a192c1250b950c7647f84c6844f183c0a2c31d0649025658a8145044e0254427446191022c5a19bc15d066d04ae095846081bb245c06e45fd8bfa2c421fdc3fb1621248e4948b0c915705dc4554017801e005a1b1c363162d0a9e18282a68fcb24143f240cb8ed6032a115c22b162d03960ad80e4920324045f14527920624b225acb1f096a149a33dcb1f0cf62fb433246cf93822c5223cc479162d02261c3808885870c0c16144ad962a12b4367483d853e20f23ddc3d90f750c464fc8b1682f70c440bd48df954e237a06ac90501a91d3e491874e90032004767496992d2159215dc2bb190d013658b8207009929c65388b1e9513007400c8898924b24943f045af8a8e2ab42d78b1b171e2d12543cf3719052a0616c8ae894db27344b5436786ce00ac1ae48238082208a534c6191d4e1c42529ca531546119a268cb170da21342530cb130d26071440d8a9a90470dbc3de46e9848e))) (q (q (ReplayFast.packedGroup 6 0xe024a9cb111a9618f437e4941911630ca49dcd87111524865018b1c83a72c440b481d2923718cc5e1490f94f2143433c48fb830224ea45dc9a30a29204e373825a9017074c58840279016204c5954025804e009240ac87f0af91ba63748800815b02b4767446385be11bc23144c59b3e369a13fc27f0ad2131440a489987b226323a0c7411cd239d2447cd871115174e59085d2906320c435643cd879a332c0b04889829a144a427c2d90d590cde407860b157a0cda418c2d910610f366438281079a30744448b151056213c58e4889990e0f3460e82810412081c58986dd06c62c72441c633134d21863198b02909f1b7410486bf1625210e588814d11f5204653586dd17f5054e0a98c0485032c5c6e5828118091f065818b128f6b27ec6378c3b0b691bf66aa8c1e8ddb30cc18f82811b911b6e205840114650f365898d87079a301454b82071b9118de5398507027514a641586da859b090c37e8681042a04e416644ab8042008c00e853d1381086e103821a885f275c5ad429995a2240c54e428985120a64594433d94e62c64121897d0429019618284aa80272504578400f962e003c58f83ef0a7a0b54260833d163e0e14009820f141e2c32009cb1f070a01944d683ef0a7a12d421783ef0266004c55b442f941e2c3219ec529041e2c3450782c316310b8e4d2833a802710ec217400f963e2b4c0058d871b2a1cd45898a7b1f3a372c58b82630ae62dd47b78b1d1dca18dc39083ef0a7a0b5426088f51d761aac729847d163239a430e87b50e92004c0078133156e1ae4376842f162a36746a5843b0c3626bc6d58d5513ba0cf46e089690f2226746198d911d4e29f44cf84c91cea3014745880305c51ed658f897d141e2c323d9cdab1b811e667578af88f1b1664430478b963a0cec2c2891914e50b8e4d48ec70eba3abc761898515ba239c400835911ca0b8a355cb1d14f604fc5f586aa8ef7228419d4755914225aa34fc8b716bd0e56523839485ef1a7c17b435d963e081c16d4025804a0d723a8cd5f1ac21d443aa8b2a8e0b209440246eb85921f02364c99d0cc7182c331469594d62bda342c8a1168111a652484688ce32c74485899d0b0919864cb85848cbb22dc182855a83a705040ec81d2872b010c261839483af015c0ee81d68c8f27e458f4643898612dc51c462196320b840f745138a262c42307c6d1173d180e4d782b90d7d17a658e899d01aa178e539833a8aab2c4402f853196220524289c4df05ad0e565c68394892f186442142db963e154c25a42c5858a0b6a1dccecf07723b42218cb1906e6137c33888ba809301243ff44178f4a01721fcc5510787139423a432f86d20cba1cac4c300860ca21b3ca4510262694551867c86a3298c51f8a3886771a545f5869686371a4c3844269859e2862132c8a1148e22b212fc6e50c85095e51b849513cd09363428b1e846313844ad4213809e0eaa056c9651da1005e00b80c71619005e00b8b0d01920fca04cc0ad004e085200bc25f04ca005c58680c7163a02642078b18837b2a84563866682771b745358a308263276454840a7961a014c5b34085949e2b5a00bc9bb163a005c3558beb027d005e0538b1b002e14f458f8b130ef22c742ce8f4b090a394c66581610e420abc00580a71636005c6c38d950e6a14f458f8b130ef23e6c5c08547161a2c7477280bf196e031c0648ea704d2099412f8b1909563dbc042826504d22c642558f6f014e2c6c00b853d163e2c4c3bc8b0d017e151c58e8ee5196e332c753825f13761edc0988f4b090a394c0b08721055e002c6c38d950e6a2c4c29e8f9b163e2e042a3897b1d7624841c8839511061a142878ecf162a367c79b8a79046202546a584c11aaa0cc44b48369189e235c6c888f10e7a369c5de8dbd0e0204ea098ca0f0bca25fc3478b15082e1dcc4274085990e02642608d911116085439e897b1d7624841c8839511061a142878ecf0ffe2c546cf8f370ac208c41b48c4f1b4e23c46de8bbd063e32e200bcb0d163a3b9405f8cb7018e032466580a71d4e2c6c13482651376005c58f8f9b163206f4368881105aa093409882151d76245c18d82e109563dbc042826504d22c6412689bb014e2c6c5868017037a031c0648131042a12ac58e8b1f05aa204436882570f22265c4d282130ef22c4a109c80504260cec417882706ce27342608425065206b219dcb191622137c02f82d7029a2c544d78b1284272c743688811100a2c644bd8b1f122e084c45a8a5b05562b3c56382311622209c218881914c6144c1fc8a3884272c641708b1d163e245c00086d1130219fc45889b71622209c1e180630e560d44260833b04250f0e36282170556243c3078ac707f2206451940858c9e1a5c2c288b10f1626c44db8b11100a18444138085139a294c1b3408582c21c84157800b1a9635544b48d970e6a394c46b873d1b3e12147a58f3709821094216808508de23c42d08bbd07861dec589831f16ee29f46c38c1686cf0d9c56384311032298c24b44ab8962223a19dc1ad06510c6e58e8b1f0b3a1de458941319376097c1328017163e06f44088130849b2c744dd86ab17d604fa0dec0a716360b5458c8017163e2c3458e8ee5017e32dc66580a71d4e2c6c134826513763aec48b81bd0ef22c4a0dec13f09822a6c7b7859d11ea12147a581610e42) (ReplayFast.packedGroup 6 0x2c7a03dc07b162109fe1e4827e88cf29344d2846686770cec58e4581913e24020e4c76f0fc905560aa81c88acb02142b28e53163a268c450833a8acb18cc58e434d90ce1a343844035806a15940428e53163a22844b4423f9a9a0be4158823f1b920b74619834d0b0115966e58d4d05f2332c4e0816105ba15946198d971b0e222a294c91f137100d601a849f163900d601a8b0c836f1cd44a04035810a394c58e88a1006a245c44a410998660b7201acb1d017e18fc6c38035010a394c49d810904121de437741098e6606dc66581610e420abc6ca873502121c844a98a8b0f7e1cbc22041099116182449d817704fa010c40684b11b0e02fc6c88109118e192c36a8203040a2c6c18483cb05aa2aa419985291b3e369c6de8c4f163106de3998dcb0f2a365439a82dd1866183c14b81b6806b18fc05f80851ca6243458e893b006a08243b88b15052e22fa01ac63f010a394c58e893b0ae6245c5738ad5114200d458a494192820b7249dc6c71275243658e80851ca6245c450890c9277293c439c8a1146518fe31f8c871996058231fc63f1b9634e447682af047e365c16e8c331b0e222a31fcb1d010a394c4508917121918460b087208b03365c6c98b7a857710044394085810a372423e82bb134d0bfe6658161190e0bfc2b242bb855e1c846658160810b021447682af0016361c6ca87350e7a222c2c082ba8c1f2c546ce861b0f651656082809101cd1606665816088630b442f740859632021421885810b2a2c7c58e860f1a72184431f87208c2322dc4a98611163a18cc5868b1d0112281419d46118cda103a307cb150c1e332c0b0460f8aca032c589458192e6365c11f873d1b0e222a218cdcb08fa26cc00587351b0e3652042cd3913861c84157800b13ce183c58c8169010a27fc4f389c30e420abc0058b1d1276159469c85811516184458a8431162524ee6cb873512761cf24ffcb1f0ae62c02307c9531b2e1cd439e88d71116362458e876b1a722034588882b0c1d26ce1578721199605824d3c00b0e6a361c6ca4973855e1c8466581608c7f332c0b04595916e13045c2804316262c7448b863312d22c2456d8326847f002c6cb8734810b279c4e18721055e2c7411f8b13163a279c2188084847f2c546ce89a70e7a08fc2b280cb162510c60b4827d1632010c38289170c6613042ca8b0906e610c431f85ee909313042ca408593ce270c39082af163e021458a8d9d134e1cf411f8b1d0aca032c589423f9b2e36ac424408593ce2c644e18721055e002c4d98b1d1626361c6ca87350e7a222c2b280cb1b3e36ac6e0823f1676313c5bb8295002e05a413e820704ee15a42b78b1d161a017c31989ff163a0224042899109be053410c829b02d21e944b949ff963626741bb837910b212e42678864810b34e4042847a93f318cc2f449e793861c84157800b1b9611f439a8d871b29270e66581609383002c4e08734936726cc39082af0016270c6e481751619270e23e87351383361c6ca49b3999605824d3cd9d162a002c39b87350c3636246ca499f87da118a4bdc9d7144d04b60a4812c868b17442ea4245868a09124bbcf370eb2282c41a8a8692d32c744d18633067524c60468218920f060c5bf4231857e138458881cd16c608c22d3cb11053e053c2d348f99056270a42ec639129629cc48943c3854a0f5c1e1418f82722b043408b15029e0a840c74245848a2172469cb0d00be20fa403ca430c4518364fd8c6f0c1a16d2382cb0d017e0a5c05b452594562b12291cb0d017e24d2284cb1109be053442182a100be2822095c13503ca04aa07dc969163d01163b588070e0900ae015804501f509ae53b863304d511d624a8636861b0f5c26d8474858b081c24f8b1280df2c4c4698b1d135e2c740378b11093e234c5868b1d0a46142445a88b314ba09ec53982ab061a04e40ba84c1062e0b2c212406f91a62c3458e88f9042222d4037862d143a2c6c0ba833c80df148c58e88f9114222dc58688b500be234c2928509041226bc1558917043a28745558b09163605d4260831716be00bc25182c512be08641ec806e91f3234c58e8b170c66203c4d789e491a72c3458e8209162a081c589849f11a62c440b788439622017c26f884291a72c5c4bb880f0d5d0fa617083e891a3085401d83ae8d4b2c5c36886a48cc326c433048bb87760ed454a4795855e2c84390407b82da008c00f801b09aa01ea352cb170c6627fa31ac6331261155e4228aef04290fae52f8a4114790b3658e89e313c228ac5f242258d4a0faa0e4c15d11a503f614b84d307ae155c31a4035963a268c19d8631122e22ec0e48b1909a60fb4483898d161a0a5c1ec88950cf229e456a89bf006a0274102838301fa0b044bd4035963a245c4c688950cf2268c19d8631117607243ca83ed163229e44df894d15aa234424884d3120e2c3414b83d902ee12cc01a813504860c3c47c805f00aa016c58887dd04f608940a782cc844b2c5419d8a77044923e647982e508320114582403589a62c3410b857d00020b6447c830f042a00d402d88f30fb925ee03a87dc91a3245c58d860b170e2ab44a188d0844b2c34511809b0449094e42282528c4b2c7c481862492d7282416b496988020b6a4b2ce69163218743a4495b91523aba2cbcb150aa6165a081c10700aa040a1c0ca7915aa)) (q (ReplayFast.packedGroup 6 0x1cd414f80630a6e183c39e8749033e3b941c281730fda1b4437288a304b6155c6e482ed1a723a9c6198f9d068e13245928c150626114476388030eba3abc4c28ec308b6137c22e87e3058e1aea0cfc72d01b60a2c4d782f316322c34319829f00c6137c4be85e70a6213b422e85a7058e067c0b987ed0dca0bb42ab88b108ae12620cfc2f306c627442e58175062e29cc4688277067602340cf81a103860dcc33146bb90023b621c2c385070e0bcc1b1801712fe234233fc83d0d75198e10c82cf064d155e1ec85408a6f142458643c385aa14f4039428b8e5a0a7c58a806308362c6206dcb1d07de2c6406d8b1b0a7a0b542608af30a6e26bc3198b0d101e198c06d82f30a6e1cb40318b1b09820ef429e82d5084e2c3414f84ab09da179c0ed87a5033210ec039828b0786155a331c38706f6103c0ba87af13ca070c19d4557878a1f4a0dacb1b09820ef409c89af0c6614f416a855702be0eb42c581c30676228c0da458b89822c6c29e82d512ae01cc3fe4557935e18cc29e880f110e29cc19d82e3159a265c0fd84c314861f3414183bd02721af21d5cb1b0796023c1d54537962a1cb414f806308362c6224dc20d150d0f0676783c11da1036e06d816f02d20d8c58e43f59cb6198a06dc3ef1632036c0e583f503fe2c721facb1d0e5a2c6403182d702be04320ffc72d07ea057c086cb0d101e2c74319899d021a17a41bc86e51411036e06d8b1d0e5a18cc4ce8183101e07fc0af81e70d91036e06d8b1c87eb23fc1fa8b1888b72c6458685e708b622c21fac887161a0354305829f101e018c319899d153229cc280818306f20b9456689b1107a043452186f50aae2a8c3d042d796322c34368829f101e18cc4ce8a9906c60de447982e516322c3414f85e709be1b3c458802908ae1f7206dcb150da2203c3198a9906c625842c58633133a060c58c872d101e0ddc0ff83d903ce286406d889a83971cb414f8063123a1294250849b094e124c2b985670ada0b5c1ee81cb163a0d8c31981730dca28b4517825b122a0cec58d867f03b6070c58c87bb10b222f41b98537150a0fd458a89af0afa0b64039832900761b7a542c3bd0336225a48ec16d064a2c6245fcc1515090bbe60a8c9683ff2c74319837703fe0bba20dc14d09be25aa176c80f155614a420d891d08c1057e0af82ec8cc7219c45f41859b0e2132086c99d0c66203c0868634830706140c186629237010c023891a90db1a4c43642ed83060bb21ffc3ff15e50bce0b782f2946f2c6c16a853d07650bce0b4836285db0bcc17649cb939628da1d5cb1b05aa14f41d54aa98422083c187445388a6116c4b54aa59b96005c6e44aa3905a20943874005999605846c38d911b4e2c4c5868005194e2a6e6378c509533005c53b8bce952f081c03f4a8b980229544ab47c184121f024d4cd4b1622166c30289a8898b2c4c6c387711b221312086c10d0d912a1e30e8312950b369c4b94a03961a2c5404d8a0294ff153c2a48b2894fb0f6449a4a7585aa0cca4cfc99d0c9d24e6269899e8673397473488a91ce23abc44f8ec90eba0ce430c8edc87430e8458a43ad876624e41d682830386203c32c4229853e20ac1144a65896606e252bc8b707b219fa52ac8b70f221a5a02bc1dd00ae01e2529ca6b0cb928f63078d891115286600b89d294130c4400b87d08cc7203c331456380c6158a192c3f70649281610b82b91581280e5618a00939f010c1e8828701cd092676c871104921c643bfc34b1eaa1dfa299c53d0a651b7e0a68149162a0dec4e746cf89be2502366c701109a27ec06f418983121b7c58846bb8d761b3c2d386cc93ff187458c49538cee254c69c459b9a96166a45fc8bf13cf39a473844e3961a027402f839d0176138a4e1c8b5150910c61b48430938322f419649b386d20b4419649a9982a22343ca49a78412081c1f28b12836b22d40da8a728b070a7c14b85828cef19dc60f87cb154a174a49ec55f127925ae4b58b1092e7361c5898afd100a186c6cf884c8e471dac39149718a96154445e49419622017c14d81ca925f307c0f0408392e2020c497456380be158a486cb1d0a4225a22cbc20b0b2d24063248b0c91fb1f3c46b4291852208cc04d822891f722f427946138ba621322fdcb15105617ea2e4c09f0c262c3458a8297040e1722452cb130c162af4452486385a230623fecb5109461ff2399cda706b511960a685f308c905860b08c1f0f962a941a3459b8c2235543e589531a720d1a137cb1b10c62af4137859a836f1ccc0db41098dfe1f3c39a860f021123e637f87cf0e6a235c084418f831e2c4212bc9cb04ad05e63088178917f3a344d4489f9d1a295a369ce8d0da5220e7458a568e8329fc3a0486794fe39da404ca7d0e810c7e6df831e900b36fc60242f985f236523f2c2f91b2d002e17c800a855f0abc6ca47cf855e365a37fc2af00150d561aa86fe8e030d54380479586aa364a33bcb210ced1c86590872082c3058433b434d82b20d32301c76b0c05155e3e788fc898f23ec58b43e3935a155a129c00d04a50c9618283e2828b05142634135826a0c92361c6c3104e2024402423194d608c2360c6dd11f1089636082248cc3198458e476f921600e2171c2e31639192e4418b168437086c58b463f87fe2ada076c0ed162d04b60b3812c8257049c095460995ce) (ReplayFast.packedGroup 6 0x2c34019847502dd02e603d8b1d008a02440a48b1b00862c6436e8b15161a0a8402f803301722714449849514d6204451384690c6e1ddc1748cb1013e1e9c4a383790f2210841ca40b99632017c58a82a10dba169c2a9873308f21c94397855b116622d459189d114e6090405c416f80be2c5415080b902cf2c540a681ba8173264405c41498796010c58c86dd162a169c58682a100be00cc044826901722714449849514a620445138a49072a18dc1648777195a32c4407861502be02da05ccb15010a05342a984df02ce082c2234091808a2c6458a8509161902163d483e90429011658e80cb00f601143688d3911da0ac43e786e70dca05bc6a681e1163a1dac06e8f9d1ca6021431989af0bd215045868ccb1d4e2c6473483d91086017c1a3861d09be1d24458860f08ba305426482df073a18d450c8dc908a208ac5868e531ede017c26f8b1d1dca18cc35d836305e615144d7864b0dce1174753829f0aae0fd42e0845b1006200475d8eaf033d01163b58b1d00f618cc40789af0d7e0bcc0228cb1016a20b40488a73163227440a785e681232c744d782e3067619544cb8651055216645198a3f125623543e6813915661e8203dc5a7161a0c2c03d84d5080205b458c805f01722c64586805f060a2c7425b804309aa02445178a2d0dca1b9c48a86331372263449b82b90f7627da05ccb15029a154c150898907d21ec42234091963212642b9876b06c62c7203dcb1d03fe2c7c58c89c5161a05b424c857300f62c740ff8b1f163212642b3856d02da2c3426c814d0a1224a4048849503b22c6c05c82ec80f72c5412f83bf0ed612642b98b1d0086017c18284d9079625f444e880f065e0b6418e86af06222404358807b145e1b9c0a4829f073a24544b6889905c90efe58d80b90b86120c53984790f0a116a18ec63b122a2172176cb1d0542017c18584b7008605b418284d9086e1e941ce84e30136194c1bc87ad0bed02e663d831c81230a8402f830b00860c1426c83cb113a0cbc2f686eb05920db41b5814705da1d3454a8091077e02e21c0c3f107e621141c04733962a081c0a6829509be05a402f81750746264422342f9898226cc17c412d841e04b231acb151b3a186c39945458c661aec2f444af933a18d21e7ccad1251001636480048613023410a4251895e15141e7825085f32ccc10c40bb80161cd46c382f8814b02ec4b68309014a0ca23aecccb068e18cc3ae42ed89b205b4176814712511bae04483cb06121bac10a45fd9a72332c0b08d871b22372457e8b030bf91d765818d4c814f029c10c474b95fa1814396cc6f0e471b2462846f596460d8a06cc4c1086206e4021805706e6214c06c87bc8ddb279c44f46c999ba19bc66d403d86de00f2097c409025d1aee3ba86e506c51a7e4ec8a3089170fbc16a84c10a7a23d2029c05309d90fee1fd84e1091628c4313869e80af0dcc02b82188d5f1b74655468d84fa010c42445cb848229ca0aacdb502aa36ca2d3cb1f0ef209322a1c7cf111e1bb2244c8e71f3a1222019c16b006514de3918d4c8907228c241453180860f2c16a847b170a2e2224cc401054d09de13b8da688af02743d4444799521d2a211c7df0d1a16a220dcc9712e50f264a08930870b355449743378f9a12b2192c54308450bb6044874485af367c45f427783c23052139c16d0649093e336883f042907fe3bc88e8816b02d43b58b15053e1cb40318b19083507be2c583b28397308c44f41b5822a01e205ac0db016905ce22981ee82bf26ec00b86ae81b72c744508968816b2c7406d8b1f049a057c5288b1b05aa2c3456a8b190e5a0a7c4078063135e245c57182ab0a1e296c20589e313c2137c0b989810d22109c50c88b1002e11c405a843f151a2f7a0afc72d00c6057c58a4183888e1f720afcb19053e106a090c19d032613b2086cd871115036e58c861d1cd209dc58680db03963dbc7298ebb0e5a35340058ccb0c22355449787e50e6a0a7c0318b1d1dca18cc086818301ba3e740f082f302be2c7406d872d039609dc4d7810d05e618cc031825f02422c7431989af04be29cc19d899705e62c64586882d104a0a7c1b18273115a15a42b784e111aa0f7412781db03be2ca41ea845a82bf14242aa851309be13b40a1860f029e1704400873d0e92057c3f686d10dca372469c85e918660d1c7538b25182a132418984510eae3b1c401879882bf2c644be8b1d135e18cc586880f072e0d8c1c289d104c215a42b788d10bd229cc046833b0432070c16f82cf117622c41d983d50a7504860b9855708b5043658e8b1904ee2c3406d872d053e018c179810d163a0bcc13b89af0c662c6409081730dca155c22d412181b62c741b18277161a13040e581ff16360b540ba82ed0e5a20b41f781b4821b144c26f83ef09da170416b814307de130458e89af0c662c64586880f0a7a2bec5a88b05033a11b421f815f116204341ec812107aa2a541e48569078627944f442d79636043416b815e85db14f428b8af306f50a2e21f88b084ef1cb458a829f00c62c6420d40db81b62c720cfcec7130a3b0c3ab8ae4830b367c6d38185063d036e06d828b0306067a06ecaab01b9060e3198b1b157a23fc4ce83370d46060c4aa419f8e5a072c06d828b135e0bcc0f08b190c3a39a43198f6f1ca63aec6a6800b199618446aa892f0fca))))) (q (q (q (ReplayFast.packedGroup 6 0xf543ea88e3056e1d12033c1fd163100ce58e8b0d00421d6c47f809100ce008401984b302da06e426a875b163a23fc61f8b0d14a217cc336846f163205ec0354091963205ec0b78b1f0daa2674166406b89c60212033cb190eb62c545288021163a09cc2b98544806700843ad81fd1631008658e875b11fe2c34048801f00422c6402f803312461c1404d82a109c629dc05e8947187a1e141bc8a57116622d41758b2309a21304021832906560b2c1a18215195a051c5cc88210c9100ce7728b0d1632017c0488b771996184458e8f6f0eb618640228f37162a36743b581e100ce149c05c8e530a62159430e8ea5006629dc00b8aa5033e082c7348d390bfa1f3c3a4875d0616361c4018e5b0c1e132442686351d5e219c5ab840703f2175419c88e70e2611fa019cb1d0eb62c3458c805f00ce02e40218045098200cc58a85c314a21dac04881050042007c00c806b019e22dc45988b514e6228c2c7824302721e9c4108285050e0e343e887d507ae284410a82cb0199033e58e875b11fe2eca066c0e3138101ae3b5880d0da213c43e883d902a1019e58a8b1d0eb6019c00b854480cf011458e875b01222c647348b1514a23aec2e1876b1dca332c3088f6f0c323cdc2b2861d0e92019c69c81611b0e1f3c6c8888b0c6a033445b88a1116a11ec7298a1d1d4a2c94264806a819b1d6c58e88ff1765025e41a80b080d70c4c3ab88371416239c0584067961a00cc0228b1d0eb6137c47f8c3f00be041440686d109ba1f4404b806b00ce0f5c1ea8899139e22dc5398243042a0b8416582bd06da320414281db052502c679b8f4b090a1ca2048cb0d163a1d6c47f809107362c641f4803c81232c3458e875b11fe0114066866d16320244260803d006602c445b84310432108c0678b1d0eb611d417440cf898230fc0b387c30ac102c63ad8b1d11fe2eca048cb0d008a2c743ad8091019a2c6402f82a111fe160407f8c3d07b218ec31c8a7713922afc4a5893516460d5c31484c109c208c40c78141043202c40678b90819b1d6c0488b0d163a2c543b58b1900be02e4021803d019a22dc27882f305f1033658e875b11fe2eca05ccb1515be170c3b588ff1142160407f8c3d05720f644d889b714ee27244a588ad14620fac3548a4b09c21f3433f80b881232c3458e875b11fe30fc04882a1029a154c58c84df054a29644c487dd09c632b40eb4091962a186c6658611019a34e40b087cf0c1e36743ad8045163a23fc61f84851e9607845868f6f1e6e15942608d871b2218d458c8e6912ca00f475d81830186167427d84f909fa2d44048839f1d4a372418e8ee50992101c5ab895b0e6903363ad8b1d11fe30fc5868b1909be03341528a59131205343d284e3079d033658a8045163a20345868b1900be1d6c47f8c3f027a137c75d86d1071a057c66586111ede186430e84c1007a060c0618a7916a23a947348ee505fe1b4452780cd01fe0f644a38143013e052217fce530b3a13f427d84f9073e0bfc19b459d898224f21c6c29f053619ca0a1c4c1161a25ac09082e5028616b41c6457590061cda278c8b51166170c509415182a218e444388ff02a215d431d89c91296165c43f892709e1117658f87790b3905ae26f845c827b137c104876b09fe2c540b78b4d029a154c0b581d7027914163d2850504311c6e20583ef119917ae25885ea8cab3aec32a46b18c2a1c6a23fc8e51e7e1ac442f85cf0bce11fc06946fd83c21bf239bceaf0e6b1a347618a0b0d221cda26ec6d115321cd426e475b81b62c6c58c85308e9b07840bc47378eca239c5fe473582020a7c33944898eae20dc50584888e4b17a47b3872506451bae5ae86ea8e67264c2f347298d762ff2392c5cf0bcd11fe23f871f890a1aea38ecf3f0d6119563468ec3141619543b288e70c2a2d7438dc0d30dd73d9c37546ff9416239c3b28b5d0c2a3d9c19186eb8b9e17b2367cd550f950d2e1a587668d830d2c7ab46bb92ba1d9a358c95d1ead1a467648ede8d1b3b1c3ad46559d8e3b7a328c6ff0e6d18fe37f87348017002c39a46159f361c6a2fdcf9b0e3d17b67cd871c8bd33e7438d45e79f3a1c7207cc3d9053e03e21e4c0c7079116be4ef8b1087f723641fd42578eea095a2cbc815042d163e2838a04869b18c44e1415d82ba0d32211c1690d190f0e1e18b1a87f3108c58942a385460fe206ec77101b9155e54b8b148a9f206c436453791122c4224dc62d124912665878b1689071b3c5884253818e094a032c3ed00c904d655585ae825304a409a42518ad6094223ac6bb162d0a461488b1488b7165c58a44218d822c5a1aac3f306a910360b8863e880f126c58c43f38cee1e521f4cb1f1206189461f8a7903050efe039840c8417307c10585371aa90cde7ce8b150c36367437f87370f9e183c39e8749099225dc1898b250c6a361c6c8432f8dce1a42185c30b1829060e26f8182863b2134185c347045635320b2c58f02c905e60bc8c1e85db29ac36e8a3885930b241ca42e98b8629ca154c4c90eb10a9620383e884d3130453a420b9a72332c0b041bb93fe308a0cfc80d179d052639485fa81732c543b5833680f7136419d869913760f64469830f00f502de4dd80b6808b036c02240b38a9e0a94186409188a20f341cf8dc880f70f640594045963a01ec2d3804501222c6405c863b0c72) (q (ReplayFast.packedGroup 6 0xc2c6a58d39196e08143648416831305b45888189093a2c72187c30b02d2017c18744b98b76206c52786c702b9073e0e784b88777114472d8e71077513661508b0c80fb076c26f8cdd19b627ec08e87a505be01f21ddc9ff02850c3e69c8cb70e020c2c4fd83ba848b2c7445084d8840b34e46658cb71a960c2c1228706822329ec319855c80572c7c5868b1d040608141878b71122e082449c84d307da2284126889513022204304802b0432288c5d088f30222016c3e985f5108912ce25983ed1121136658e8b1f122e22540c743b59b4e04f21d9c9cd0ea90d6e0f08612863f0fd41ab82fd9d5e0eca022c36906ae239c1ac8f4b04ba31340224287963e136433c4225914225a20f2c485050d03de58f822503c9018658882a100c203da0b0cd9f1b4e0d6c2ed818482af19dc6c88da71d761a3437f88371d9e3b4417e896f00060d5c65b81610dfe0ed465340c59b3e32dc69c86771b22369c58a8afd02a6031415681571535051665b86771b22369c1ad831f0e5a1c02002cccb1b3e32dc2e98d87109a2c540028144890312040a444d997e2199a26ac18110850a1e4738359189a0a1a24bcb0d163e18b431888a113020a5c53d84d10556129422c849702f600ac20f8a791406086222fc29700be05a40a684df03ae117c22344d1963e0aac0c744bb8c162f0a122cccb161a2a2412240df996e037a24bcb1f163621dc42b8bf888ff2c7c18e83e4878f268c40d85bb12760f1c155413d996e1d2c20d40df827a037c20d41499d4e396c1fa8e7102921952232ce71028505865928e5b02c1117e061876288bb1b6464e4459963e245c5558665024618243be8781038a14843dc894d1319112e58b8a7b0fe110de434826a82870c4c0a1442b91ca24fc12e41619ce20582211c3d708a10fa658d85dd07d1105e5ab85db0ba10fc61f88b16827b106c31e85db1a7204f220ac7790c56247c29487e1161a027c27f405382d2014a1f8ca0f05361f621f5c58104f60caa1f4c70f0d350f5e65b820b1352305406fccdd19b627ec33480de879f2c5c415864a878f17fc22c4273963a228413943bb8536137c6378504876b20dc149870086db268c450836d06750ece41b8ec311ce0d641cd439f8f520b6a1cdc8e5189a1da42f480d30bce173c2428f6686db18b4506425d8e2609721b4cca30d210d5e75d868c85a7352c2e942bd86b21dfa011cc6f0b39007e00f80230a090a1658a814d052a154c65441ed88d612ec0f6423196320b8418182bc83a3074458c41bb96322c3402f88b111e61b5a0b0c231037503160b08d91196e369c57e880502aa0a12027c0c51635012e025804f01ed031606282d307650d0e4f18b1d055618c45ed4339855e18fa19bc4b1060a0b441b4833080572c34015859e8657141c314406b8d8e01aa091cb1d024a048c318851a864f3d2c79b88e716ba067c4728a6912650c6618c8cb5043108c6376868d0dfe08c424b8836863b2c744858a2b0e7621c41554319961a044c51142fb951231bc17d430b9a962c4469c85d302b50bfe52a832685d7110c225842a85d31874136421f8c0e087a166cb1d11fe26742c28b0d14ee32420adc84d111a056a15bc6330f8909166378244833f3cdc242819e82b732dc42688410e021b340ad85b4854b3d04360429398de1b24374428786961ac2142c5b50e01099e3b4826684e72a3c44a42319d761a3476186910dfd082e390895283fb2c7c48b8aea83f32c7c56a81f883bb1f9446b40a5963207740108b170e0a2c640ee8021162e05a40528b1f03fa102c4eb814d09be118c3d28929161907f60108b1703fa02fc58641fd963a2c640108b1703ba0a5413e8169014a2c7c45784e904ea080c1028151052a05a40a684df03ae245c061890f08ca117c1f882df082d07e6481866683bb029458a8a51014a2c7c0ee8b19163614c458e88a1122e22520eec0a5162a063c58e405383ba0a6c02941e5963e2b540f2860883730dbc5a4419f9e7e3d9c2d585fb0bae17b406941438eb2308c5058142831f2c7c56a817a82871d94757861503f2050a0bdc17b163d060e14d855482f7245c3044151963e245c4eb864682933abc61189fe828f21f458f414381a6239c37541418bda034a068ca4901a104f61aa8afc81c73dbc2e740d99ca60fd42ba40cf85be306205ec36b078e0cca05cced1106d01167a587690bd2011419140319e963aec203883711ce0d647578ec3006102de341898e814b008458687f881230dcc4b8855680f7266c40e8a2080d7293c450841480cf2ab44eb81c5053100c64728c4d090a00c2022c4850e6500f660c8033876a0eec59440318eca1c92010cb0d00421d6c58e803308ba00c41508b1902da07f402f8a65096619b40bd803d161a017c15088ff1332228403d403d860a010c06c8431020a026c05b84e30ca61eb42fb837880632c3458c805f004213640228b1d0eb600cc58a8067096605b42e1845d07ee23fc02182a7060a2fa42b3856d007a29dc61e806b0ed622cc45a8a2f14e6163c658803080d71a1c3c2893710b22cbc18c836d06d6029447181330fed00f658e875b11fe2ecc586804500422c743ad8033162a019c259816d03722c6418284d901b610dc1ce845d07ee0a9c2b6804317d200f42e1876b116622d45178a730b1e090c09c803111ee20840ef87d1071a) (ReplayFast.packedGroup 6 0x1de416a8b1d01b6245c31982f31632210c02f8a8b162a2b5407e89af0e36101452d86e70b3a2604296815f11e508e658d8185162a142458c42338bfe1e5a0fcc81b08fd00f6167803c831b063403241e588061372015cb1900562c4a0c7cb15052e2c44421886f09be017c0a6817d04620e8410a402b963e00ac5868b1d12062c5c3058aad030a0f9c58a818f12f2263439d898114f6327c1a180010c12269c2ac894316d6067c5868b15052e280c04e807f0582086406182df10c60e4c1d28252833f05d41f1418f963e240c1f38aad163a22cc45a8a73193e071424d8377129e199a067c0c3019d061658f8aad0ee207e20a4cb15196e1c8447e84f918de13a2001cd9f162a1ecc27c801d0005051e062863d0279050e2e986051a7212e430641238f02126c4a48b6a81fb26bc268406996222c64421817d052e21bc58e898111620b8450788d3042900ae0158f6f05ca2c5c5868297163e06145898f37163218747348b1b05aa121458e89171dca3a9c6e58f4b196e1c8426085091b0e0abc19c80fd1ca611f43a484c90246367c0a488b7116a22cc600814700d2102c4f1841f193e257c665887511e208e427487b31b2230cc2404069963e2c4c0e284c116320b546008e690c3a1c846c383391ca611f43a484c9055e142479b8485163a245c7728f4b0c12124433d8a7915ea04d44008ccb028604e426082d518021b1c0d689b30f4608644af809b14f6327c5008681029e01a20a1cd39018a19dc72d888b1ce230cc59281428293372c75382e5090a061479b8b1f16262c340158b190a122c6c6c380fd162e05d4260829705aa2c7448b898d1302051c5af805515160c0c53d8caf07c5051e58e8ccb1b960b940c28b0d00563dbc58f8b191d4e121479b8b130a122c6c6c380fd0246367c734861d0e420ce4729847d0e92132415784c1122e3b947a5813f06262c9461987b30bb613e209fcf3706ae282c3b2861501a617b42e78f6716ba239c05c86090816107c4008ebb106d02e64a18ebb0171048e7538b1f1cd22c6430e8cb70e422c6c6c383391ca611f43a484c9055e14242608b131e6e0b542428b1d122e3b947a58ad50ee2063c0a389af0a1e296c20589e113c62a9c5508135131a327c66589b713620cec545875103862a4c4fd84e9111636446198149083613ec3028193035a06746a58bef029a24a207eccb70e420abc7b78b1f163218747348b1d122e3b947a588df024622841228895078e332c4c685a31b3e182469c80c5136e250c5208ac70cee3b4411085b9111606dc3808c330e922d5c10684c91cba1192015c2e516323aec58b8b0d01fa24141f684b1060a0a5c0c28b131e6e18747348b1b05aa12147728ea71b963d2c65b8721083e12cc6c3856b055e0ce40cf856b07da2c7c58c8b1d122e04fc45089a30056125c19d419f9ca63004478847d043208e4400874909921d5c5058765033e0fb42588b1f16320c1458e891715aa1dc40c78147135e296c4f089e3026a17ac64f846d0676070c44b8995034e066c45e82330565067e6cf87b318662c94189883711ce2d740cf88e51d863abc4018afd1b4e364466584e8830b2c4c5868b1f139a2c5c1438b1905ca2c7448b8aab049a156410487810efa29cc4c08291163e273458e89170c1209343c0877d14e626344a18ed11d7626c45638acf1996082411d8f6f161a2c6c1438b190c3a39a41728ee51d4e372c7a58cb70e420ecc17b85a31a7228fc52286770b721d4447e88f907e60ab40c2874905ae132420388030eae0792148cb11108605341d088b105c2060211dcb0d162e2c6c14382d505ca2c4c58f8b19060a12cc2b580fd09a60fb42588297139a2c7448b8aab049a11642ac8209180226fc3ee8c2b0136280c148857b141e08ec17088fa85ef2c7448b898d13622c644c08aab139a156458b829710361a4c52486c705aa119c24687090b46153c0238305096e241419481c3067629ec2258a03094202542d042e5963e2c7448b8ee51d4e2c6c6e58b170e422c546ce8ad5090a0b5458c8e690c3a0a1c79b8b130ee2186c0fe89af048a051c2878a5b0ca2102c4f089e31ca6327c5868ccb08fa0cec3a481c309920b941878ea70c3a367465b8721162a2c7c589861b0ca2394c23e8749099207f4205891716362b543b8850f05aa3d2c213847108e60bdc30684e90f9e28f46198b251ca62c6c58f84c1077604d47b781ad16a90c3e69c84c1084e23d456e86771b0e11bc40087cf147a36441878c3308a22d5c75d880307ea17543ab88371d5e09743898a0b11ce0d2c19342e5963e2c7448b8b15162e2c6c1438b13135e2c6456a877114b626341ec81fd161a102c28782d516220a6c45882e10982014c57988f5141e06ea143cb1f163a245c1438b12805300a417244d589aa2c4227dccb71a7219dc6c38d911626031406f8ad5055a143c011c9fb004513e66cf8cb70e4223f43d9872302f10eee58a8b1b05aa121479b8ea70982107c2138d8708e6364417b851107750a1e58f8ad50ee20a1a0adcb571996056a278c5b10f8d138e58f8b1d121627341f38c2110ee138c5ed44e98e9a082a271c85b193d137618287d6893b130420f447f8e8616dc18d4417962205a40c18a0f11a1079641b81e486b711fc58e41e59d5e301c0f2415d8b76293c0ae430b962235341ad42059996))) (q (q (ReplayFast.packedGroup 6 0x19dc6c8888b036e30cc3a484c90eae282c05888e7106e101c2288afd0aa605342f98355099a0d0203ec721055e078426f888b0c1e05e42a9814d125231bc03e4249963a2c6c0928c6b10e22972122c2451e6e1c845888d4d0dfa1f3c31f8b1b00062c4c015823b163a23fc4d781ed1dca15cc7b786191d762c6430e8e691d4a14243078d871b2218d41a4896509921d5c50580b111ce20dc203831308a22c946e580db1ca5091658d8003162600ac11d8b1d11fe26bc0f68ee50ae63dbc1378e530e422c446a686fd0f9e18fc001861b1636186475d8b190c3a39a47528f4b0a1236743078d87114a1cf46c88d390e9218d46d3830b09922c9465387570626200c17e423b80062c6c5898239962e2c7423a81e2843f15cc1e78b1c83db2ab41a18a1683cb1cec4388a0c83c727e458e41bd843e2c6a093c40109b9049658d8abd12122c9a06acb1701aa203c3b58a1d024a049c19741899b0e34e433b8d9101be2c4a09ec37f03d9044e1358739104203f64ce8b130c16268444d81a503c503de7298c0c81af00ac0c48b0080072c4c01580fd162e2c64089861d1cd21c846c38339055e2c6c30c8dcb1b3e3a947a580030ae63dbc58e8ee5199623fc4ce813d01ee2af413786a301ca394c06b847d02921d2475d8c3309922c943ab8313106e239c1ac839b1d863abc40180c50d8e29240fc817512ea05bc0de40f7805603f458b8b19162a081c2a980f7050a117a07bc02b1e6e04f458d80fd162e2c64089800319963b942b98f6f0c3a39a46c386191b963a943908d4b041607746c888f9186603dc3a4840709921d6450580b111ce3aec41b41bd95fa082c3f4413d963600ac07e8b171632044c0018b1d133a23fc6658ee50ae63dbc2b785690c3a39a43908d8706720abc30586191b96367c58a8ea51e962ab428185190a3a1d8457480e503e2035c0a48c331d760d244b284c90eae06f4137885b1ca62c94189883711ce0d6409e80c502ea200c0b78eaf040a3b0c2ea8248837b2c6458a802b01fa2c5c1038553012a0b0c051413d939a1b1c52488ef14c1028e58a8207052e154c21384bd1856067c2378a0f013a280c500857b0432045c0518c8082272c5414b8b11108621bc0b3817d0109000e58d8ccb163a267447f8ee51b0e186407e8ea50472000c55e826f0d46039406b8ebb1cd22c6430e8dcb0e420ce4729847d0e9213243ab82af029230cc58a8b17052e367c0158175032a05bc0f28d4b04163dbc6c88da7027a044a001c2391636332c58e899d11fe3b947348b190e42361c19c82af0c16186458a802b01fa2c5c1038dcb0aa63a9479b83ef071603940f880d7000630cc75d834912ca13242428d9f162a00ac7a58175037a05bc7b78d4b041612246c883b5080d08e601580fd16322c6c58e88ff133a1d8458a8157962e081c14b87d9032a30ac507840f0e4d051e33585f08247238462d40fd81fa2c62089c803006103f60158b150a122c6c58e863311fe26741bc8697116e2c4c52c84c1101e182c44d84af123622e44d985a10136044c0768017136903de6cf8da7028e2c52015c02b1625009e36e802717ad00ae0158b1f01ee2c6c3058aad0c4a2c74319837712862daa07bc12300562c7c07e80f70ef2203c36e839716322c3458a8b1d0c66160c3af8261028a2e7c413882f122e198406d85a705aa13046158a8b02ae102c4f1849d047212742608b190c66245c16a880f0ef2070c52a833b0c9e29cc2ff83d3155e0c6211cc59d018608641b98ba305be0c0443a82830722103c181825282af2c3458c81750b4e13041308b1f122e0b5436e8b150ef219ec2488ae3121e178457a8a0314c616742e3821906e628c41c082df116e11142794145961a2c5404d8a0100ea0e0a09fc37304d1048e07e802b01962c7207ecb1f005603f445b81231636240c5d94123961a05145888123027e102c24e8b1f13c200ac46e8b0d01fa03dc407852908c2005c12c8053163a245c52b81ba828b2c542848b18827f2c3409f81fd163904fe58a8509163103f658680fd162a142458c40fd9622048c2608b1f01ee00ac407877914a22c3458d82d5163a036c48b80fd116a2c64202871b0dce0ad44c08c0115260e5c1c688f28247169c01540f780562c7c0918b1f047204fc07b8b1c827f127c58e41239636240c1f3862514ce237458e8b1b155a182c481899d16d6048c4a1850081ef1c8401585a701ee361c19c8d390cee1f3c44584c105aa203c58f877904721b740af8ccb161a3d2c48b80cb0c661afc58a8d9f053e05141a48b191cd2259430e81751dca036c7298a8b164a09b40de8f6f02ae102c09f82410bfe126c1f1809f06060914500413f9dca121458f834305563a9c3c98313027d055e01585a71b0e1c8469c86770f9e222c58f82391996032c58a8b0d1b3e0514592861d090a3cdc3bc8f4b07ca3a9c1898156837b0fb426e40f7963a2c34015823901ee2c5414b85a705aa203c58f87790dba057c48b8633056e1b0c41780db0cc22c64126840b13c606f440c823b0816137211dc23b116e29cc2ff849b013e2804122424d805608e436e8b1f0ef219ec55085e11032298c51c83ed09b909162608a8b07a62e8c4fe80c284770b8c51a8a63165506f60de8b1e81ef2c7c40786af0c5e237407b4239961a08e401585a709822c4458f8b0d101e) (ReplayFast.packedGroup 6 0x2dd42b4856f00e601d4729861d1cd232dc3908d390cee1f3c31f8ee5163a3dbc5898f4b162a183c06580df0e7a372c75387491866332c264807d0e4219dc3e7860f1866394c58c8c6f07e61144401831f1d9e0e3c56e407d80fa00746a585d308450066015802500062dd42de801881bf2c7430080b1935e004a03fc55300fe115c04a40ad829a137c0eb4019805600942b9800316ea15a42b7807300ea394c58c861d1cd21c8469c86770f9e3b9458e8f6f16263d2c58a860f019618044d78dcb021230cc3a48b2504da3aec0098ea7003202b400c802b162600940018b750ad215bc0398b150c022c744d780131d4e3aec58c861d1cd21c8469c86770196372c08487490f9e183c619857300ea394c592826d1dca3dbc7a581691a96174c00e845119960f5a056c07d1a96174c00e845119960f5a03ecdcb1ca62c647a5829b09be017c00f8d8710023644228807c803b394c401831f0916200200cc02b162600940018b750ad215bc0398b150c022c744d780131d4e3aec58c861d1cd21c8469c86770196372c08487490f9e183c619857300ea394c592826d001e3b947b78f4b1512006458c836f00aa01046378a891d7618747348b130e4234e433b802b000600945ba85690ade01cc58e8b150196372c08487490f9e183c619857300ea394c592826d135e18045398d9d1dca3dbc7a58b6f02d22d942ad8d4b09c2174c60a84511006220c1ab80ad1d4e0c7c1dc83c103ee14f41f784c100f206cc2088115083a0dd453f401980b602c4020801d003600646e58e5316323d2c26f80571b0e045c6c8845110060c7c09e83c1165102c66a585d3182a1144401831f07720f0426087d303ee187c1ba8b2880272c7453988ff131a21c410b885b00261eaa056cee5196e186441b8ccb11ce08bc1ac8b69073501d658e80ab0c6202c2039cb1912fa2c440298417053605a426f805f070e031c046848307920f741b982cf05be22ec0ed830111620f54190405b84f230da012cb130056000c58b807304562c540128b19163a036c076863306761f040e1805b163a00ac58b8633162601cc1158b1500062c64076833b0386009436e849906c61ddc40785830f82036c2a98a490db602540568075120a129457082190136116c3d7837a815b2c542de800280b716f41c382d50a7a016c26083ff081d01d63c6855b0e561b1202dc4c10f4606b457d402580562c4c039822b162a154c58b86dd101e000c58c8b1d01b603b4319833b0f82160c0e18025163218746e48b13005601cc11587211a7219dc3e788d7186623e44b28e69162a000c58b80db1ca62c941368b1d0c6603b419d899d1d4e1b7423c8827105e203c2c187c105c63b944be8ccb0aa6367c7a580df1a96174c1eb8da702a6200c2de851713d2025475d80ad120a2b8410c809b08b608a41bd807500b603e2056cf6f0ab60c7c53180ac804b12ac29e82d507de16f42608a5915ba086421389e907fe0514654843f07b20dec21a802481bf2c6458a855302ce053426f805f0e5e32b422389050ab5025e5058619012d01ce0398b19163a1a9458a850880e71c845888d4d0dfa1f3c5898b17101e372401580031e9634e411f81e10ba630545bd8c33163239a44b2861d0a12137c02f8ebb162a11443b5820d04da2c7477280db047226bc23a86330c960d8c17988a312020cec14f86e70b8217140e1854110020f6445882e7087e112406f8b111632137c1ee8ea71006394c2cc831f1ede12942b68493091e15f41b082d906d60ca429d803b0dbe01ca06fc4c116a102c658e8a4706d902ae58e89a30ef501f6401831e80532c441ec80290375000e5898003163601f4481816280fb2c6c589860b00fa186475d8b190c3a39a40018ea500563d2c65b872101622c5c6e581271ede2c74772899d11fe332c0558b1b19962c7447f899d1dca00ac58c807d01622c5c0938f6f02ea372c58986191d7639a47528f4b196e1c8426f805f02d20a6c0ca8d870f520abc19c80df016200ac03e8b17053606540b48b1b163a23fc4ce8b1902ea2c4c3058003157a04942c886a3185a044c2c2820f062e0f64207862081bf3cdc242812d010a103c10a860f0c420b841188c3307b205941b9834912ca16144fd84c9086e13a42448281080d02ae5888d4b04161f3c0558b1b163a26bc47f824881573cdc24283ef1b0e364444581b718661d2426484890626101c592828108a2394c64880df059a30ac1db8b53114e18141ec80ab19b627ec63785b501d6091c1b240b181622c720a1cb1b157a1d4a058c00316261dac58c8b1b133a032c3198b1106f2017c179816b0472005c029829b037501f6001802b04762c6c58e88ff162626bc12282491e6e032c6e581ed19963b942b98f6f0c323aec58c861d1cd23a9465b872100fa352c10587cf1b0e364444581b718661d242648757141602c447388370626101c59284511ca6037c52c814280fb00ac001823b16362c7447f8b13135e091412483ef1e6e032c6e581ed0c36182c665899d1dca15cc7b7856f0ad2186475d8b190c3a39a47528cb709be017c0b481e11b0e093469c86c7103601f440d86c7196e1c8419c82af1636182c23e81b71ca605e4453815d0b6901f63a484c90eae282c05888e7106e0c4c03e8c33164a394c2dd86ab01fe05741ec81ce849b1c8415783ef1e6e)) (q (ReplayFast.packedGroup 6 0x2de0158003003214340038b150a322c6428f80951e9612a40188b130ad215bc0398b1d122e05d40b78d4b139a1d5469c8e691ca6361c06f8b250c3a02ec390820b0f9e03643a4826d002601145558a9d159e001445b8297016e22cc3168c9f00b20cf205bc37312be0b543ff408585aa028a03ecb15052e32a40a58a0f061101661be8c66800b394c6c38d9f1dca2c7458c861d1cd23dbc65b85a3131a291451f89b10442250c2dc80270ea2332c0028ebb1da2372c19a88030eae0a3c758888306d21c5447388e50579004e58c861d1cd2006401584a91626000c28f80310ad215bc0398b1d000e05d40b78d4b01761c8410587cf139a1d5472980d90e92146458a8d871a72037c592826d0ba6367c6c88da70a1a025448b8ee51ede3d2c3bc877d0f02372c539801302a6168c4c68ea7150e200c5228a3f04420d5c7578ccb040a0da42ea88e704ba0d6462682671d7632dc388871905262004544828e800f00ac00180190a3a147c0188b1902ea2c4c58e897d0a32140c06e82d509820ffc5078215011a167400388b711423002003c019005612a40188b1d1626000c28e851f0ad215bc4d78b19122e037416a84c10a0614644be83ff141e05d410a808d0b3a016431882ab084e01cc06585a3131a001c5318a4114622b7437183c500b61f4a003c02b0006006428e851f006215a42b78b1d136e26c45898771135e2c6448b80dd05aa1304281851912fa0ffc5078175042a02342ce80590c620aac10e8aa715f604e425e85e10f9a001c40b86bd19020a0c1e283da80b32c740558a8a808b2a7c5638a9c801329bc004403180322c4c018849f163900c658c803116322c4426f802b1626006428f8b17082a203c3bc80030a32147428180d5163a037431989ed13ca0a7c19d82d509820bcc2e081c3077d00c658a8508803b061c588817f01090066001802b00322c4c1f78031041200740228b1506ba2c5c58e86dd06c5011600e80311626000c0158b1908522c5c0658b1c803b011400e8b1310362c44018820900560fbc00182d50a7a0064260842715f60ffc0c981ab033a2c740888bcf04220a6c090805906f602dc4ee404580621c845888d4d0dfa1f3c015801d111e18fc2a183490006006475d83ef079a1d0458c8e6901661874153820d162e3dbc13680db1dca01f2018c0030032007401583ef0a7a2c4c22a82db162a2c7401880cb162e2c6404b4031800600ac00e83ef00320b6c58a853d08aa12d458880311632025a018cb1d00560fbc5898003162e18cc407876b1632137c260864908762d4200ec019000600ac00e8031162a0fbc1ae403180560074001801916323b9458e897d0c3a39a465b872104fe10a40ba81271ede02cc589861b0196372c007883301ae367414d828d053a352c10587cf021228f43a48c331b0e3644228820d05d203ac1c3837b135a1ea439c84b50a9222f40228d39114a06c40d581a31d4e1a3c203843b089e0d5c27b8ccb1652193430283b9021600c2022c0190056000c00e8b19085205d407583870f5225f44d6837b025e02cc58e8b130196003c6e58833196e035c14d820b1b0e3644228861d1cd21c8408487490f9e28f4619820d05d2352c6ce861b024e3dbc77285d3008a12d458e80cb001e13bc0158b8b0c162af41cc89a102721a3c21d8412808b3a9c2038357021600c47578801008a332c17d410b82b622a2075c02b0006006458c801d085214f422a40b3963210a413f8b11016601ca06bc00f0fb101d64be8416804b2694522867c803b0064001802b162e2c4c00e8b1d0c66032c3e08b1507de0b6a00ec00316322c4c00c8ebb004a2c6430e8e691b921c845888d4d0dfa1f3c31f8b1701b6394c23e8749163a18cc77284df101e00ac7a5876b0d4a192c1888901047234e414f8b6f029a3a9c06b81e10ba60b1c30784c91ede305461984510039009658a85088033000c015802500ea2c6400c809681b311f439e8dcb0196235a04bc2d50a7a13041ff817506f5006658c8019012e000c012807500562c4c58e856f0ad22dd42de8b150196003c4be83ef05aa14f426084bd093a0ffc0ba8afb042a064c0d6819d011a016c2ce83731902015408b8078812f000c012802b0ade15a45ba807280fb39a47298b25090a3cdc7a5880301b2220c7538357012d01d6012802b162615cc58e801900fa03e458a829700ea1b1c0018b1912fa29245ba817501d6154c12089190c5a17fc4d682150f52052c46d85c9035617e400783e081d703ac19e83870083292436380eb116a16642ef8003163205d4015833d018e22dc58a807f021605d458a82970d8e000c015897d1492206c089836f00aa01040c88197135a01e45af8253023222dc1418a0d0c622a0a089c0eb116e22d4539833d16be166406383a30362053c3658274821702340e840eb903603ac2ad40f98d8e292440d8601135e042c53980eb941a18c42d886c50e2e0c6a03ec003005600942b7856916ea01ca00cc02b004a15bc2b48b7500062c644be817501d600ac001802516ea2c640ba801906f630ac03e40eb8a7a0b541f784c111ea12f421383ff08da0dec50782150a56023421984390b3a0dcc020805506be0f540fb81b514fd037e39086770f9e222c6c8802b1866372c065816f05a6058203ec025163200ac00180191d7625f41c389ad0ae6) (ReplayFast.packedGroup 6 0x195c53d8c9f1306090c35380c5161a000c56c8ac90a9a280404f809d07be284410a85dd059601640f483a70b521a2450d8c64818b031458b8b0d02ea0a5c483866f0d6a28042ae8169013a06ac13c81af0f5a284406640c59d7603140aa865108fa1d243c48a0b01d6151c6c382af029230cc5928313106e239c07988e51d86302c42a8afd0fd2045c27440eb961a2c5c58a829705ea21ac27582f10b660fe426b40c5838e21e2040cb1b163a000c0a88023161a2c5c0408207162a26bc067800116320c5c0ba408196362c7447f8003004603440a8881b0102221c4d78a73019e276407540818006008c58e80d1163623fc4ce8151162a02044ed89d9193e2c6458d87c91036182c3e3865f0006275c2058535161a2c5c14b86f7018a04642a9838a82332c6c305840b034a130403081590cc2000c4ec8b0d10f60bd42128b9110d616a429c846b0a7e1f6c2a9830d17ee19d2040cb1516362c7401180030d8e29ac51c808081d7000c43f8adf0c161304489869505b211cc0758476819f000c443899d193e13c4509406180c22c6a062c19303561ce2040c99d002a1bec3e3406187520e9c41840598b6e241c0e081468047332c5868b1b01022c6430e8b1d00b23aec06289af025a394c06785471e6e3b947528b1b0c3239a465b87211a7219dc3e7863f1b9611f43a4878914162c7c1f78023055a01846198b25062620dc47380f311ca3b0c605818910a9033e58d8b1d010203144d7812d1ca6186c7348ee511fe186475d80591632046469c860b1d4a372c34d887b03e2259c79b861d196e1c8433b87cf0c7e11f43a487891416332c5868d87111630cc5928313106e239c07988e51d86302c42a8afd06aa27ec63780cf0f6903160408b1b1cd23b9430c8ebb00b23cdc58e8b190c3a34e433b8ccb161a3a946e5872111fa23e461987490f12282c0628081163639a458e86191d7601645868b190c3a332c7528dcb024103160968e53164a0c4c41b88e701e623947618c0b10aa361c062412d91fe000c093c8a110e20faa090cf371dca34e433b872111f21d243c48a0b11fa30cc31680ab1b0e394c06283f510aa0482075c54701d60fbc21e842c82172634646892081bf03cc57e8c0c80b32c7400189c5024a01643008c9f144e037a02ccd871d4a2c6430e8b1d000629ac04086851ca6372c69c86770e4223f46198b1b138a04945868b15024e39a4592831311f2202475d80790c3220dc77288e706b223fc45b8d9f0af22c5c08c81751996182c062885518163b0c472834b010a034c2f380b7054a1c6408580130e221b6413d85d5193e090402c83790c420852093c0030e7626aa090cc0b106e3b0c47388e501e71c7438f808501e6034a08bc3ef004503d679b80f48103020400181511639020658d811916322c6c00189d7162e2c743b78a27022e15bc2b4850d0a0614640404119933a2c72040cb0d162a0a5c58d89030ec2000c30580670002050c0188427013a02040514117962e000c58d8b1d0ede2c54103860b12062ab400a81eb00cd01fe03f80b70281045651c8a35116a141a089c76d1659042e609889281eb1c7438f8085064603ce2f38485016d03ae1f7838a81d33a9c605400380062c32012cab90049038e274827680f73aec03d40df963607240928a5c81b331343b4808501a6179c24280b681af2c440be818281ab1c8437e820a8177166c3088384816f3d9c07140b39cba219a042cf6f0bd101fe7b7861480fb09b4346407b8da61a3203cc4c90d1901861f98b7a80b730545bd4059840a2c42029c0611619011618c8b0c803f0e7c58f401b8036007a020cb73163d00ae3c1858e804f0cdc2c6401d80b62c5a00cc573024d0056319844a8027080c615400d949a01ea002c01504a5000e015800d162a154c0098b1900062c7400c801d058a25f40028027031a0e1c2c34027803200ac0098b1d001a2c6400e849f1625007658a8b1102ce0072009c02b001a2c542a980050032000c58c8b1d00262c4c1f78027058a127c3ce8096804f2c5428440138032003458a8003163200ac0028041052e2c7400983b3058a245c4be817500fe2c4c0138c9116a6112c204845b02e2052c347809b01e603d407487390352069c0cc8373083201e452a8662804f273431983670dba1de4488866106a20114567802680832c6400c800d163a004c24f8b1280272c54284400d80562c640018013163a25f400c8b1301ba14f416a800d006305d426083ff042900360158003000a2c6458e8b1300320374009853d0062032c1c3897d07de00342998211018e023416a827f032a1674213836f00aa10e4423843307aa0d7a018c02b000600140598013963a2c6400c84211622137c58b8787000600ac3198b1301ba203c4d784c10c9227941f78b5113020a2a003c0531621001601580310ade15a40018b1912fa006428f850d0a32140c0038095010a000c01580190a3a143428f8b1912fa00c40ba800700fa001400c802b09522734001851f006215a42b78073163a1d545898aab000e147440d80410d261e0411940059cd22c6430e8019005612a458980030a3e00c42b4856f00e62c74003817502de352c05d872104161f3c4e687551ca603643a48aab162a361c14b89171e9634e406f8b2504da004c0228a9d159e001445980b7129e126c19e805914e5)))) (q (q (q (ReplayFast.packedGroup 6 0x7400d8b1d000600544d7860118d6010200dc04d0035007658e8015135e000c4ec89db193e054458b800d161a2c644e28a730816025c02c833b133a007200dcb1d0006054400682d5161a2c5c2608b19012e006a026c015163a245c50b8003001a0b545358151135e2b7c260813515da04e4239811317c21a52020c9c515be289c4d585a30b2e21fc4f58694804725f4538401b8a7a0fbc576843d0a55005658b800d162a000c58e8151161a006c01182950cda01042b7801500b209fc103807280832c5c64881950192010200dcb1d162a2c3458b8015114201640344015962e008c0018b1d02a22c64586800d002a017c0b485690ade2c54103829509be053414284d7015a006c282892906e60b3c16f81db03be22c42c984f4803f1d944738076802b2c6458b8b1500062c740a8820700460a54006821b0fb2007c58a8003163a0544011866d0982003416a8b17052a081c10d8169009a09fc58c8b0d02ea0654226837b14221e7c2078001002a25c419688b5034e071447483bc803f2c54103829509be154c0a6828512fa0b6c0288409003e026402e803b03b2068441d407d9416239c02b407796ba021405b85e701a5018e58c861d1ca632dc39088fd186639a459288f910120c4c03e8a0b1b3e174c16b885518160da476188e701e6239421582930689008e58e800302a2003458b8b15161a008c01b8b1880b3228400180ab0c5a18c419585070db2168c462859680a71e443c54037840e16f44be8387033d008e58e80231621005658b817509820b5414b827f040e00540ca879f009a0cec207854b0aa222f44a84023962a000c0a88b0d163225ec48b8ad1001a14f426082d5162e09fc535815707de25f40cf88f50ade090405188eb08ba0714539812b13e628ea00ec7910b1628da006cdcb000632dc3908b1b1d4a182c0118b111a9a03543e7863f163a267400e800d1d76186447f80370c5a18c4665850700b2186c3b78887019e29cc1c481251ca63cdc23e80531b3a28f461988090f122c6430e8ee51416042c5488e69136e26c452f8b2507d20c4c10088370b72239c30280e301bd014e0018b1b003a2c7401b862d00b2033c00086310a0e221c5398a7b11fe008c5888b17161a2c6402f810b15220f6427088d30302014a02ccb1d000605440118b11162e2c3414d8b15040e2c6402f84df0aa6053414284d7031e021c0e64037963a2c6c001801d133a13c401b8887135e29cc12d4037963600740118b1516322c445868b1d133a1f1c0238b1706f200dc19d88b71086098c0be88d30c420eba01bc0031636182c0118b11163a2674586815111fe00742788b15163200dc1bc8b17040e1f1c023865f0f920a8c02c8b1b00462c4458e899d161a2c641bc833b116e18840118b1516322c5c58680c709a9016613889d311a6046c08e84c705960ff41818535097e047c4e0403796362ab40f58066803b2c740118b1116362c5c001816900b22c7c01b8b750ade2c64586805f053613040318a7b0c5a18c4088801d0906001c29b84ed0a2606ec58a81df03320f5403b88e305d5018e5888b0d1632017c4ce800306f2018a03fcb1b0c323a9413780f701b101de58d860b157a0494345403780462c4458b8b0d05362c6402f8b1d000600dc4ed8b1b13b2327c47f899d0b0a0f64031c453116100de02c8b1f0046353469c85d301aa1c843e78b1103c2016c31f8dcb18660d2458b8b1d16363a947728b0d0536361c17789730e8201dc58a8d9d0c360c2c5ab80b31632187402f817506263aec30c8079106e239c1ac807f062e0004165803712d6053c040800315be2c6c47f899d0c162af40318591185a22144c5881f102e258c2c289ef0762297c503408181ea23947618c0b182239a203fcea51b96008c6a68d390ba6035439087cf1622078402d8c3300b22c7c58b8169161a361c177897300ee36741858b150c362d5c0598b190c3a0c4c31f83490e822c6c58e8ebb00f2186441b8ee511ce0d6447f8739104239a46088c0b1d86239407a812500c501de0118b0d0a122c62031cb1b133a182c55e859103e230b407e405980462c4458b8b1b163a000c58c8151161a05d402f80030ede2c544858aad13ae0a643be878102162f6c1ec8a7b193e0004127405796ba1aec03f40239636000c53580230d8e2c7402b8887135e29cc34f80ce80af000c58e8b170102008c03580d1162a01640018b1b133a27644ed8c9f09e2141c12081510676287c45b87c7008e182c32f88ff021626c44db83d908162c3414b8b19001a206c3638a6b09821bdc37889b3018a2ad403182470d42015c50a868904961e3c1b887310b7e25144274057961a2c6c30583e90a9a079c2b186b3175e015a031cb1b133a0cec45b87c7008e13044d986f1161a05d440d860b034a197c14b8b7511fe000c1d380610d5a04dc09982d9042a2a2c2df821901362c1c5d789d500c60cfc35a869d0a1601da062cb1b133a000c4ec89db193e1f1c37b84c11036182c0d2865f11fe2c34072887b05ea0ea4545886b048e08642d4853f160e1f6c33a405980062c740a88081144e2c6c0118a6b152222cc03388b70d8e0344297880714722c3458b8b15052e367c58c861d00d6394c7348ee516ea15a42b78f3711fe00344ce8619103618f4665860b1d4a372c65b872102ea1bec37c86f30976) (ReplayFast.packedGroup 6 0x182031cd5f07de2c3405f84c104fa0a5c3828c7307c1018679b8ee51636186475287891416187458e88ff135e01847348f4b080e20dc47380f311ca3b0c6058855024e394a02cc0591619013e0278b1c80b3029402c8b1d00a603e458840599632014c052806300b201a62428b1f0aa63d2c79b8b1b0c3202fc30e8b111d4a372c7728b1d1a96332c382859b0036002c75d8e69021a30cc16e89650f12282c3b2808501a6179c05b8b5d11ce20dc1898b251ca6013e45080ff14fa013a02ccb1b00a6029402c8b1080c7367458d8053014a2c4458c861d0c36372c6a58ccb1cd218442cd801b0212183c3a48c3300b23d2c0308afd1b0e1fa2030cb1b1cd2121479b86191d4a3b9420382a914161d9404280d30bce02dc5ae88e71d7620da02cca6b00b1017601f821880b32c7444389af14e604c458e89af133a327c2f1401f9416007a01fc03f06de0952029cb1f16320062028c40d0266053c0df87470d65013e3638a4f07de1fac51a84e10099002658e8b1500122b543b888a1122e237c13980ab0c8a263432085a3153a26c452085e10f9a20a435b84ad0e1a1c2c313404d937e1f72025c107020a2a4a024c27d017e0a5c04483e101421b8c000862913b60112023cb0d017e15cc2598aa90ddd011658e8c9f015501063df84410c7200f631d82aa8077332c1a340339996166a017c02f1626000c0a88b1c805f2c6400c80068057001c3728a2f102500760768bb280171f94005401b81761f92003c007162500561778972801b20dc1b4861901d1001e0038b1d003a005401580cb162226bc00181510c66130458c803d05aa14f41ff800d0dca1b9c15c8001161a006c02f80ab067615043c883d9005e00ec1bd8215009607ea006c003163a054400e803d0a7a0b5458c8007002a1dac0658b1105e613040158633101e0c445cf8033161a0a7c0ba805f012e02ac19d800d0f220ff41a98a1115ba00bc18b84e107ba0f240cd804e807b001c58e8015003a00ac3198b1b133a0cea019c007163a007400a802b0c66267419d402b81962c444d780030ed60544319880f116e228445a88b313ca2c6450986030056005c14f813909820bcc3cd8033161a017c319880f0c16267448d837911e60be2019cafb1635009655d8636802b2c5400e8f37163a001c31980250dba1b9436886e716de2c446a68d390562078477280ab163200cc75380150ef21fcc6e48b0d19963aec03140158006054458a86dd0dca1b9c5b78033163614f416a8b110cda24543198b0d00be00541838303081e295c52a837b0426093a00ac6dd162218cc37386e5161a017c5b78b15101e1364405803316360b54055800302a219b448a84c100521e4419d88a30bfe17e404f801505aa0f4c3c880530cb20f6430b804713660c52012c01d09822c540018b1d02a2001c319880f12c202ac58c80250ef21dd43bb8a73067626743c88b1b05aa14f41ff802f00760dec2de4025962a009458c8509161900a658d87af06f600a2019c6330156245458884c1101e182c4ce889b06ee096c48d88c307b22c3445b89b31646048c150805f013e202c5d780a6805f0b54260805880532c6c16a80330ffd00960038b1d0006054400e84c1005200944ed812902722bea012c01d1632001c58e8b0d06c6000c0a88029012e14f416a817514d6203c5cf829f02be18cc05584c1004a003425188b714e6013412085ff005e00c41e98053047a0f6402240299632001c58e8b0d101e2e7c001829f02be18cc05584c102a22c6c305899d11fe069419d88b7009a091c09b83ef00c100961a985cb142100760038b1d0006271401280cb135e097c5868b11003629cc00e86e7057224542cb89f314760afc22988cb07b2263200ec007163a00940658b110ed6000c4d7825f14e60bcc586801b02a218cc40782650622057c5cf855b163202d427082bf128200a40f189e9003900965868b15000e009436e8509163100ce1e18372802b017c3198017107209fc08083d900a60052012cb0d162a000c4e28007163a2c6401287750eee29cc09d8508804b2c740018007163205444078b150c660994586836302be2e7c0ba8297004a010458881d300be19b417980b506f600cc45b83030cba103c19d824f09c209044ce83d904ae0072019cb1d000627140038b19101e2e7c0128b0d02a22c54319896106c607fc0208b1105e60fec0ba866d06f6017c14b81d304fe14f416a815f04ca013402480511396095c0a784e1099e13940ea803d08d2076c17c87a5008e00cc1d640498ab60cec270879100920f7202ccb8d0f4501460ba800302a22c44336837b00be0a5c0e9827f0a7a18cc45a8a73122a09042ff85f9142223444ee809f107a2b2c11e854b09ce0f5410c810f0b5d01362608633101e182c4ce889b12360de44d980448083000c4e28007163a203c09d849505da29cc4fa89f10bfe1e5a012c007101e2c740128003138a18cc58d860b133a23fc44d8abd06ee304c34d81e7136e188c2ee403d80da01c4116401d96360b542a08053069a0f0c1b98b8880370a7c14d89ec802b2c541e9833113fa046c048400d867602ac4ce879103dd001e58e8003002a2c340a8800d16322c4402f8b1702ea05a413f829b000610a44be80d700ea120c00384530a2613b41f88a0f06f6023410c844303b6077c2b7803c802b)) (q (ReplayFast.packedGroup 6 0x261c58a8553127226fc14b809d073a2802008c0a905960042013c00d16322c6c4be8573031a0e1c1d5401382ee0c14021827d017e0f2c29882690b2a11040418372801b2c740058917001a2c6c1f3801313c20d0c64f87810b4a19c44a78b86802b2c741a1899d0a29004e6e5800b163a003458d8185014a2c64009861d02a2121448b8aad1d4a3d2c01a8b1102f62b142d18e6912ca00542718b1a802b3cdc00a8e5301fe266446280ae802b352c665859b03ba30cc30c8ee5164a0c4c1548a0b00ae239c05c898c80272c640058b1d001a2c6c0c28b15122e2ab40a88525161a1c1405f8b3500260824428401387da134c58e89bf009a24d41ec87fb1912009a006cb19163a002c0068b1503fa27844f180450a61003658c83cb163a002c48b80a51622010c29888a10e0a00540098dcb014a352c58e800b122e2c6429888a100661f9458880151b0e222c619827d090a187401a82090ee213146cf802d1a722c3466580bf052e0d1c13a81530dc61d0444a8b1d114229b479b81511e96245c772817b10e61cfc5638acf1192292c7348699041a26c411087511d7621342bb800c80272254586829702ea2c744508a6d0982004c16a891702f6124433d85a315ea04d446488c506e604e434c8333129a0c0c207874f108a09041be827b0d02011201bc531005b2c744508917112a24ea00ac00b079609f4021870509820b5458e8151122e0c14269825109660fb40bb81b90ae200540268aab14f22302006c1cb00f6003403e401585aa09a41b98137037e07cc04983251179002e00a8b0d16322c7c01b80a51622002c58e80cb16290096061895880372c3458c81750e0a0a5c05f855307de31f4231804d14b20e741b78055140208c465e4015963a009445b88a116362c6458f801b161a00543828a5906e62c7447f802d001618cc58e402d804626742e6402580162c6c58e88ff176500560058b1b014a2c4401d8b19163a23fc535801b163e2c343828015005a30f401289c7092a26f445b84c308622674305837900b21682012cb1b00162c7447f80a5162200ec0128015098231f458d800b163a23fc00d803b16321c140168c3d161a0a5c00b8b1f0aa6090432d85c3007d009631b8a7310e10056052800b16362c4401d8b1d11fe089c02880a516222c74005803b004a005400d8b0d052e2c6c58c8705002e2c7c2a9820704821ddc32d87bf013e17242f28a010aae088c207804a80a318dc53988708097041c0e8403f881e027c2188a010aae0e72012c63b0c722724012403b80362c7c58688c6805b010c13e80a5162229ac36e8b1d0c7618e43f787f513920fac08a86370c8604ec3538b0b116e1acc09c84310afe07d410c40238086130421882d105fd006e58a80a500162c440658b1c802b20ac3b587b70c7218ec4438636801f2c440b880508017005458a8b1f0036002c0078b0d003f0a5c04480a112fa2c6200dc01b163e005458a800b161a09f410380bf052e022413a801f1631006e029800b014a2c4400a8b15163e14f416a8207008609fc26083ff1632008c58f8b1900362c32011c00f0b7a0fbc57684bd12fa0e1c236840f014202f4144401f938a0f2c4d682c9115500560058015161a2c7c58e8b19014a2c444be8601016205d400f8171135a0dec1d5401f8016008c5868b1f163210a44be8175079602fc021827d07c2007c63e8214804700540298b1d014a03e4588401f811e08d407780e6803701242984015961a00540058b1f163202fc29e82d5079609f402184c107fe025c2ca83ef0756128c207813e802b2c3458e88ff0982010c13e800b163e14f416a83cb017e165400a83cb008609f405f8595098214f457d83ef093a012c496819d007e2c6200acb19012e14c40ba80ff07b20fbc576849d004616742958373005a015421c835e8017014c58f800b002a006c58d8abd162a372c58e80a51a962c445868ccb017e0a5c2cd827d07c223fc3718b190e0a007c58e8b1116322c6c47f8043157a29240cb899d04de1a8c0f281f910f606f445b8702803f34e401d801f05ad006e58d86191d4a372c6658611001602942cd88f91a96006c46b8c330e8200540298e69080e0aa458c861d1dca016c00a8b1b0016029458e805316222c3405f827d163e2c5414b83e10dc623fc55e889313e6262a02dcf4b1d7620dc473835900fd00560058d9f1b9602946a58b1100b634e4476803b0d9e00540a98d870fd100566e5805b1a7223b400580a51a96014c58d803b0d9e23e43f288d718661d0458e88ff0c323cdc58a8ea51dca2c4458c8e690c3a1c1420382a914163aec41b88e701e623947618c0b10aa394c45080ff0e7621c41ec83eb0a463d2c243801480b7014c0528b110d8e2c6c58e88ff00162c5458f8b0d017e0a5c13e804309820f840c8899d0c162c64382806914d601ac62388b7136601641ce805c80b30fbc2af856105b21622005cb1b163a0294588800b0c0202c200fc84110961b8200acee50e92101c03c8837003d002e02c8d390c36372c58f80a51a96332c2cd83471632002c57e801500c636746c387e8802b372c6c380148017016458c8ebb014a352c665801b0b3634e447680531b962c7c588800b00c604243078c330e820182005c05916323aec0528d4b1996166c0058d39068e006c0298dcb1622016c61982dd0e82) (ReplayFast.packedGroup 5 0x2c58e890b187e2ab43bc8773137e1c141b98633161202ac5c4400d81962c52002c4c10002002c58e8009121630fc58680a516222c640068aad002e1de4406800f162a00dc3828773000a26fc3c88373002a013c01688b70bde182c540400580162c740528b11000200244858c3f155a2c6400b80430ef21c143b989bf000a267c49a400586e62c744858c3f0fba086427082d1000a2e2200acb1d12161e441b983e714ce2784620894b00460de452a85a0801f261c2e1803d0d5d00363bc801906b5002658d800116322c741128530800b2c744858779187a1fbc020400180162c740028001116e228445a88b308f6019c58d4001802a31f4006800b000a2c74004890b00722c541038aad04fa02945888a6b13ae0a640078781146226ac3718001018209d414b8b0c802b00340058005163a00244858039162a02945888a6b13ae003c5484009814a2c44005800d000a2c6c58c853100122c6c298800f00922c32004c0470011003e4638b0c800b2c3458c81750016007c1e58b1b017e00340078015116e287c0088987162a00146484015804e00341f78b1900162c7400f83cb1636242c58687fb00622c5400a8986804f003c0058b1d003e1e441e58b1b12162c6c3058c12801f2c3458c817504fa007c1e58b1b167e02fc006800b163a029401388b7116a1304008800f1632009c45b800b001a00445868175003e02fc0028c90801f2c544c38a1d145228941208215014231f414f800e800b0f8c28e80e10009009e005801f07962c6c01380a5162200542d14031817e32442918705006500b61f78553137e0f2c58d890b167e1fec38285230432013401289b2803f00c4261800b163a245c021801f116e22845848328803f2c3458c800d00162c740168031161a02fc58c800d00162c7406e8395162a0b6400f8876805b00b41f780bf040e0a5c648851d0a060b0c050808b013a16744c08102805b2c540168015130d00b658d897d0a7a00b2012c705052e0fbc05f8c99069e02742918025081d00c601d8b1500162c7401a88b5006226bc50e403b801a2c64005803500de2c7445088b7161a02fc0ba8c910a3a140c28c803b014a2c4458680bf001a0a5c13e83e10dc6002c64885190aa62c6401a806f163a228445b803112162ab401389cd003e03742ec8095133a21ec38288cf03a100ee008882307c6022c2ce40358016009c0528b110b46005401840338a061672018cb1d163600c445b88a108f500c6005800d16322c6c4be8b0d004e029458885a3139a14f4016cb1b05aa00c404b83aa804f002c013831d161a2c64006857300160c14008818d00ca062c06080270802))) (q (q (ReplayFast.packedGroup 3 0x1c319880f060a000c4d7831113da1b9c14f8b0d0a82017c1ec81728017000c0a88b1c8013218458b4005963a00140008b1700422c4447f801c800b2c6458d85308003002c00280010012149c58d400980022c640058005014a2c44004842f0a61002658c8005014a2c44535800b13ae2c740098b0c800b00240058b1d00020294588800d000a261c2e1800f13c61f9c5398ada800b00040048b1d001a002c48583d1000a30fc58c8b0d02ea2ab400b8779162a0a5c3b98705137e0054103801b09b6132c5c1802500220f8c04e83a30af6280421a823710ca03c4431400d80022c740528b11001a000458c80430012) (ReplayFast.packedGroup 2 0x23fc1538b11005e0072001c633000e002c0068573000603b419d899d00121ddc3ba890d096e0c143c884a7043e2c545ca82d50a7a23d435c8028801b000c319880f005e001c57f80cb162a1f0407d40038016001c006857300062c54588800702da210c586400d800e2c440058305096e0aea001cb1108ea)) (q (ReplayFast.packedGroup 1 0x2c4a000c0010005001600280039632000c0178b1680072c74004800316362674319800b000e15cc19d802b118622d437a400980062c6c003800b07ee) (ReplayFast.packedGroup 0 0x18b1700022c4a001c0db000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000800008040000000000060000000000000a0044020000010200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000800008040000000000060000000000000a0044020000010200000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800008040000000000060000000000000a0044020000010200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 52, 77, 86, 90, 101, 103, 157, 158, 206, 215, 235, 250] 0x4000800008040000000000060000000000000a0044020000010200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)

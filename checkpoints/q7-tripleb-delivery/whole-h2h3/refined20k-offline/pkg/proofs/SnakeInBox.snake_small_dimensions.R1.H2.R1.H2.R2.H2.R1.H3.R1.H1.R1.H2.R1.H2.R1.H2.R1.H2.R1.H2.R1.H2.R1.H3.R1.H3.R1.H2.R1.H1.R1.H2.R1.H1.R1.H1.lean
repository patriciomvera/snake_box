import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a232463889)) (.fork (leaf 0xfa1b43284d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844e899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ba36c4d85b)) (.fork (leaf 0x15e27c4888f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x5b036)) (.fork (leaf 0x16a2cc52895) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1b635c698c3)) (.fork (leaf 0xfe1dc33837) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1622bc4782f) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1d239c718a7)) (.fork (leaf 0x1b22844c889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1fa2f45d89d) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1a23344684d)) (.fork (leaf 0x1e61dc39853) (leaf 0xce595242))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x114a27)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x116a2b)) (.fork (leaf 0x1aa2744a893) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x7e0dc17827)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3646b897)) (.fork (leaf 0x19224444809) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x2023e4748b9)) (.fork (leaf 0x1822c456831) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4d897) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1d239c728e3)) (.fork (leaf 0x2023045e8a1) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 94 [93, 78, 126] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,⟨(up h 96 [94, 80, 128] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d636c6588b)) (.fork (leaf 0x1de1bc3384f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a224446889) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x18620c21803)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3646a855)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12781e))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1822c4578ad) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x13583a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2ec5b8af) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf21d439865) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f63cc69873)) (.fork (leaf 0x1d22e454889) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d639c718a3)) (.fork (leaf 0x16e27c4b893) (leaf 0x1328b4))) (.fork (.fork (leaf 0xda19431845) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19a2b44688b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1762dc598a3) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0xb6565234)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 95 [93, 91, 87] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 1 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d236464889)) (.fork (leaf 0xe21bc2782f) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x16629451883) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x11318f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2d452895) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1ba35469895)) (.fork (leaf 0xfe1ec3986b) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1de39c718c7)) (.fork (leaf 0x1762744d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1fa2f45689d) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182301601c02003405004) (leaf 0x1da3344684d)) (.fork (leaf 0x1e61cc29833) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1622a453889) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x105e04262))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1f22e45a839) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19623c45883) (leaf 0xeadce252))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x1f63cc758bb)) (.fork (leaf 0x16e2d459893) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xb255d2b8)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 94 [86, 78, 126] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 22, 70] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 0 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1da3346584d)) (.fork (leaf 0x1e61ec3a873) (leaf 0xca58d240))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1de3ac7386f)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625449883) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xde13c1780f)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x14622c41803) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1822c457831) (leaf 0x147e88288)))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ba2744681d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1fe2fc5789f) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1ea1d432855) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ca38c52865)) (.fork (leaf 0x13225c4a889) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xf61cc35863)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f23646a8c9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x85)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1c22844f899) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xba56d236)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 95 [87, 79, 127] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 2 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b232462889)) (.fork (leaf 0xfa1b42682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227448821) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b632c4d85b)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x6a054)) (.fork (leaf 0x17a2e45a895) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021e434859) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x15e29c4782f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x13e2744d88b) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1be35c4f897)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19a3144684d)) (.fork (leaf 0x1e61ec39833) (leaf 0x122894))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1aa2744c895) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xe619431823) (leaf 0xda1ac1682b)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x11e23445883) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14be9051e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1d239c54869)) (.fork (leaf 0x17e2844f897) (leaf 0x13783e))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x1f63cc758e3)) (leaf 0x3045f0bc1702c050040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1a23346588d)) (.fork (leaf 0x10a16f) (leaf 0xc8589310))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ba3546685d)) (.fork (leaf 0x340580a012223846010) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0x19222424809)) (.fork (leaf 0x16e2cc4b837) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ba35462855)) (.fork (leaf 0x2022043c841) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1822c4578a9) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x17626c4581b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1fe2fc5d8af) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234466851)) (.fork (leaf 0xea1cc32855) (leaf 0x124898))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1e634c59873)) (.fork (leaf 0x1da2b44682d) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1ae27c4b817) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x20238440861)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1f23646b899)) (.fork (leaf 0x19a2b44e88d) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e62dc59893) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1822844f89d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xb8569236)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 95 [93, 87, 127] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 2 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d636c668cb)) (.fork (leaf 0xde1ac2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1da3ac5686d)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16224447889) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ea35469855)) (.fork (leaf 0x1f61ec3985b) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1762744d81b) (leaf 0x11161b268))) (.fork (.fork (leaf 0xee1a433847) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1161bd) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x123896))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1722a452889) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1ae2644b893) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xea1942a845)) (.fork (leaf 0x17e2ec5989b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x15a2444688b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f63bc768eb)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xb4561234)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(bitC h 29 1 4 (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 1 2 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1da374688cd)) (.fork (leaf 0xf61dc39863) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1b235c698c7)) (.fork (leaf 0x18628c41803) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1111f7)) (.fork (leaf 0x1822c4568a9) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1d239c728a9)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x1ba36c6a8d3)) (.fork (leaf 0x2023045f8b9) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ae35469853)) (.fork (leaf 0xfe1dc39837) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17e2c4578a7) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da39462865)) (.fork (leaf 0x1422644a889) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x2023fc4087f)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be3746d8cb)) (.fork (leaf 0x11518d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x4f01e)) (.fork (leaf 0x1722d4598a5) (leaf 0x155ea4290)))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14227c48821) (leaf 0x125643274))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xbd5732e4)) (leaf 0x1ce35c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,⟨(up h 96 [95, 92, 128] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 47 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 3 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d232463889)) (.fork (leaf 0xda1942682d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844e891) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1b634c6585b)) (.fork (leaf 0x15e27c4780f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x6604c)) (.fork (leaf 0x1ea2d459895) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1b635c69893)) (.fork (leaf 0x106a0b) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x1ba3544e895)) (.fork (leaf 0x1822f45a89d) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1da3346288d)) (.fork (leaf 0x1e61ec39863) (leaf 0xcf597242))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x2023c4778ed)) (.fork (leaf 0x16e2bc53827) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x2023846e8a1)) (.fork (leaf 0x16a25449815) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee19c1b827)) (.fork (leaf 0x1822e45a899) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee35c69897)) (.fork (leaf 0x19226444809) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x1622b448831) (leaf 0x14b68f28a)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23a473869)) (.fork (leaf 0x1be2844f89b) (leaf 0x11862926c))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1de3ac738e3)) (leaf 0x2023045c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 94 [96, 90, 78] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 44 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 79 [80, 77, 111] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x10d1cb)) (.fork (leaf 0x1de1bc2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1131ed)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a228448889) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1322240c809)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235462895)) (.fork (leaf 0x1021fc3785f) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1e22c4578ad) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1ce31c53867)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233464851)) (.fork (leaf 0xfa1d439865) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1e638c698b3)) (.fork (leaf 0x1da2c45682d) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xea1cc2a853)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19a2744888d) (leaf 0x12b826))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1da3ac6586b)) (.fork (leaf 0x14227c4e899) (leaf 0x139842))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11b806)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(bitC h 36 1 0 (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1b6334658c3)) (.fork (leaf 0xde1ac3382f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16629c51883) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x12223c46889) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x640a813024043084)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea354698c5)) (.fork (leaf 0xfe1ec3585b) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ee39c71867)) (.fork (leaf 0x1b62744d88b) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x17a2d4568a5)) (.fork (leaf 0x10e1bd) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f63d479873)) (.fork (leaf 0x1d22a453889) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d6394718c3)) (.fork (leaf 0x10e195) (leaf 0x106605262))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x20230440841)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a824))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1762d4598a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x10213d) (leaf 0x1d239464869)) (.fork (leaf 0x17e27c4b88f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0xb355f2bc)) (leaf 0x1a632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(bitC h 29 1 0 (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 0 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(prev h 0 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61d439853) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a626c49883) (leaf 0x130830))) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13a2540e815)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x14624c41803) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1622bc48831) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x115623444))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1f63ac6d8cb)) (.fork (leaf 0x1141bf) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf21dc39837) (leaf 0x12581a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239462865)) (.fork (leaf 0x1722644b889) (leaf 0x133836))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x2023e440879)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1f23646a899)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x87)) (.fork (leaf 0x1141b3) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f63ac6586b)) (.fork (leaf 0x1822844f891) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xbc5712e0)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,⟨(bitC h 30 1 3 (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(forced h 2 1 (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 3 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b234464889)) (.fork (leaf 0xe21bc3384f) (leaf 0x11e88c))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844e821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23746d8d5)) (.fork (leaf 0x11018f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x79072)) (.fork (leaf 0x1722d452895) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e635c69853)) (.fork (leaf 0xfa1ec3985b) (leaf 0x12689c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1de2fc5788f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1348b8))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x14227c4e89b)) (.fork (leaf 0x1fa2f45a89d) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1da3746684d)) (.fork (leaf 0x1e61cc31853) (leaf 0xd159b244))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1111a7) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1e639c728e3)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)) (.fork (leaf 0x1f22e45a899) (leaf 0x1686c9590))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19623445883) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x1e23a472869)) (.fork (leaf 0x1be2844f88f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xb155b2b4)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 94 [90, 78, 126] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 0 3 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021c434831) (leaf 0x120890))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ba3544e85d)) (.fork (leaf 0x13625449883) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba1340e80d)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x20220430841) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1622bc54831) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ba2744d88d) (leaf 0x114621440))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1ba354668c5)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e234466851)) (.fork (leaf 0xf21d432855) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1e63ac71863)) (.fork (leaf 0x10d197) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xda1a432845) (leaf 0xea1cc32863)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1b235c4c859)) (.fork (leaf 0x19a2744680d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x2023f460881)) (.fork (leaf 0x1e62ec59893) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14227c4e821) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xb956b236)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 2 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1d63346588b)) (.fork (leaf 0xfe1bc3384f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ba36c6685d)) (.fork (leaf 0x14224446889) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12620c09803)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1021f43a83d) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822fc5d8af) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1722c454889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac738e3)) (.fork (leaf 0x1ae27c4c897) (leaf 0x10760740c))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xa213c2684b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1b235c6a899)) (.fork (leaf 0x15a2744688b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xba16c2581b) (leaf 0x110a1f)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1de3b47586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xb5563234)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 95 [96, 93, 87] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 13] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 1 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1e61ec3b873) (leaf 0xcd593242))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1101ef)) (.fork (leaf 0x16e2bc538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1aa2644a893) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xce19431843) (leaf 0xda19416825)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x13224444809) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622b454831) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11762726c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1be36c6b8d3)) (.fork (leaf 0x2023045f8a1) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1b635469893)) (.fork (leaf 0x1ee1dc39867) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x17e2c45788f) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1b22644a889) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1ba3344e88d)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x13e2444788b) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x5702e)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1c22844f821) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x11d80a)) (leaf 0x1101c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,⟨(up h 96 [95, 80, 128] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 4 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1b232463889)) (.fork (leaf 0xfa1b43282d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1422744c821) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1be36c4d85b)) (.fork (leaf 0x15e27c4788b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x5d03a)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ee1dc33837) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1de2c45782f) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x10de14266))) (.fork (.fork (leaf 0xea19422825) (leaf 0x17a2d44e895)) (.fork (leaf 0x1822f45a8ad) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ba3346284d)) (.fork (leaf 0x1e61dc39833) (leaf 0xced96242))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1161ef)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x2023846f8a1)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd619431843) (leaf 0xde19c17827)) (.fork (leaf 0x1722dc5a839) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ae34c63897)) (.fork (leaf 0x15226444809) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1e22c456891) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23a4738a9)) (.fork (leaf 0x14227c4d88f) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1da3ac728e3)) (.fork (leaf 0x2023045c8b1) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,⟨(up h 96 [92, 88, 128] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1c23746689d)) (.fork (leaf 0x16228448889) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x12222408809)) (.fork (leaf 0x1722dc53897) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12789e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1622bc56891) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1ee39c53867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1e2344668c9)) (.fork (leaf 0xf21d439855) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f63cc59873)) (.fork (leaf 0x1622b44682d) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1d639c71863)) (.fork (leaf 0x1ae27c4b893) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xba16c2a853)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1c23646b859)) (.fork (leaf 0x15a2744888d) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762dc59893) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x1f63b47586b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xb6d66234)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 1 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xde1ac3384f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c629451883) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11518f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x2402803004003004)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ba35469855)) (.fork (leaf 0xfe1ec3985b) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1762744d88b) (leaf 0x110619430))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1f636c5d89b)) (.fork (leaf 0x3783f0600bd1682b04e03c) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xd259d338))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ee3d479873)) (.fork (leaf 0x1722a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e63ac728e3)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1722dc1c837)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x19626c45883) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f23a472869)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xb2d5e2ba)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 94 [96, 90, 86, 78, 126, 30] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 0 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea1cc29833) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x16e2a4538a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x16625c49883) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xba1540e815)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x18622c41803) (leaf 0x128820))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1e22c457891) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x11562326a))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1da3ac668cb)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x18ff1862e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422644b889) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x2023c440871)) (.fork (leaf 0x1822f45d89d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1b235464859)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12c828))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x7)) (.fork (leaf 0x10f1b3) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x1d638c6586b)) (.fork (leaf 0x14227c4c821) (leaf 0x13a844))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xbbd702de)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 94 [93, 96, 78] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 24 1 1 (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 3 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d232462889)) (.fork (leaf 0xe21bc3584f) (leaf 0x11e80c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844e821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x10d18f) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x73066)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x159eac556))))) (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005409004) (leaf 0x1e635c69893)) (.fork (leaf 0x1021e42c839) (leaf 0x12681c))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ee3a473867)) (.fork (leaf 0x17627c4e89b) (leaf 0x134838))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2d45683d) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da3746688d)) (.fork (leaf 0xe618c29833) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x2023c4748b1)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1d639c728e3)) (.fork (leaf 0x1aa2d44c895) (leaf 0x131832))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xde1ac1782b)) (.fork (leaf 0x1722d454839) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x13623445883) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x10e1b1) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1e23a4728a9)) (.fork (leaf 0x17e2844f88f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0xb0d5a2b2)) (leaf 0x18e31461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 2, 26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 0 2 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1ba334658c5)) (.fork (leaf 0x1021c437851) (leaf 0x120810))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1fa3746a89d)) (.fork (leaf 0x12e25449883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x10915f) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c4b837) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x20220438841) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1e22c4578a9) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1422744d895) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x1fe2fc5d89f) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234466891)) (.fork (leaf 0x1ea1d439865) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e63ac718a3)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xd219c32863)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23646b859)) (.fork (leaf 0x15a2744680d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e62ec598a3) (leaf 0x15269d28e)))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1c22844f89d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xb8d6a236)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 95 [93, 79, 127] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 46 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 2 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b63346588b)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2a4528a3) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1a224447889) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x11620c05803)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1aa34c4a855)) (.fork (leaf 0x102a03) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1f23dc798d7)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x17627c4d893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1d22a452889) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x16e27c4c897) (leaf 0x107607262))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xde19c27847)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19a2444688b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x10ea1b)) (.fork (leaf 0x1762d459833) (leaf 0x14ee9628c)))) (.fork (.fork (.fork (leaf 0x17e0fc1b82f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0xb4d62234)) (leaf 0x19a324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 45 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 95] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 1 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ba3446688d)) (.fork (leaf 0xf61dc39833) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10d1ef)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x13a2644a893) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1422741081d)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1646c1298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1b235c69897)) (.fork (leaf 0x112a23) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x112a23)) (.fork (leaf 0x1e22c4568a9) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c72869)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x1ea3cc6a8d3)) (.fork (leaf 0x2023045f8b1) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xee1cc33837) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1de2c4578a7) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1722644a889) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2ec5a83d) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be3746d85b)) (.fork (leaf 0x11718d) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x5602c)) (.fork (leaf 0x1722d459895) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1822844f821) (leaf 0x125643484))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xbdd742e6)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(conC h 8 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,⟨(up h 96 [95, 88, 128] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 94 [93, 90, 30] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 3 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1a232462889)) (.fork (leaf 0x1da1b43284d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844e891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1f636c6585b)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x6704e)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1596ab292))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b635c69853)) (.fork (leaf 0x1021e43a859) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x17e2bc5382f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13e2744d893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ea3545a895)) (.fork (leaf 0x17a2d45689d) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da3346284d)) (.fork (leaf 0x1e61ec39853) (leaf 0x122814))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ce2bc53827) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x202384688a1)) (.fork (leaf 0x16a2744c895) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe619431843) (leaf 0x620bc1682b)) (.fork (leaf 0x1822e45a839) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ee37c6b8c7)) (.fork (leaf 0x1922a444809) (leaf 0x129822))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1e22c456831) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1d239c64869)) (.fork (leaf 0x14227c4b88f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1ee3cc738e3)) (leaf 0x202304588a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 48 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 107 [111, 99, 123] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1181cb)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1e23bc758e7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1ba3546689d)) (.fork (leaf 0x1a22c448889) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x15222414809)) (.fork (leaf 0x1ee2e45b837) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622bc56831) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2ec5789f) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1c234466891)) (.fork (leaf 0xfa1d439855) (leaf 0x124818))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1e638c59873)) (.fork (leaf 0x1da2f4568a5) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca18c22825) (leaf 0xf61cc2d853)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1b235c64859)) (.fork (leaf 0x19a2b44888d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1e62dc598a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14227c4e891) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0xb7d68236)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 95 [93, 87, 79] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 2 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc4581300))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c62cc51883) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x14224447889) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x15d6b3564))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61cc3585b) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ea3545a875)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1da394568a5)) (.fork (leaf 0x10f1bd) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x123816))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1622a452889) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1d6394718a3)) (.fork (leaf 0x13e2644b893) (leaf 0x106e06262))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xda19426845)) (.fork (leaf 0x1f62f45d89b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13a2444688b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1762d459893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1d239454869)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x138840))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11a804)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(prev h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(bitC h 29 1 1 (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1a23346288d)) (.fork (leaf 0x1e61d439833) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de39c5786f)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1308b0))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xba16c0e81b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x18624c41803) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x3ec3f87c0f71e43985b076)) (.fork (leaf 0x1e22c457831) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239c728c9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13683c))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1b235c6a8d3)) (.fork (leaf 0x118a2f) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ae35469893)) (.fork (leaf 0xfe1dc39867) (leaf 0x12589a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3b472865)) (.fork (leaf 0x1b22644b889) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd219422825) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b23544c859)) (.fork (leaf 0x10f18d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x4e01c)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1c22844f891) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xbcd722e2)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(low h 123 [124, 121, 127, 115, 91, 59] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,⟨(conC h 11 (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d234464889)) (.fork (leaf 0xe21bc3382f) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14e29451883) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1c23746d8cd)) (.fork (leaf 0x11218f) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba354698c5)) (.fork (leaf 0xfa1ec3585b) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e2bc4782f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1d239c53867)) (.fork (leaf 0x13e2744d81b) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2d44e83d) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba3344684d)) (.fork (leaf 0x1e61cc31833) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15229c52889) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ce394718c3)) (.fork (leaf 0x16a2744a815) (leaf 0x105603262))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)) (.fork (leaf 0x1722d44c839) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x13623c45883) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x105159) (leaf 0x1f63cc758db)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1be2fc5089f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xb1d5c2b6)) (leaf 0x1a631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 2 (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 0 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1ba3346584d)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de3ac738af)) (.fork (leaf 0x16a2b452825) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746689d)) (.fork (leaf 0x16625449883) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x10c15f) (leaf 0xda1341680d)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x12622c41803) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1822c457891) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744681d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2dc5789f) (leaf 0x18bf102ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233448851)) (.fork (leaf 0xfa1d432855) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1da39471865)) (.fork (leaf 0x110197) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xee1cc33863)) (.fork (leaf 0x1822f45d8b5) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1c23646a899)) (.fork (leaf 0x19a2b44680d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x5)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1822844f899) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xb9d6c236)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 95 [91, 87, 79] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d636c658c3)) (.fork (leaf 0xde19c2782f) (leaf 0xc658523e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x16224446889) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14620c11803)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a895)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1622bc568a9) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1de39c638a7)) (.fork (leaf 0x17627c4d88b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1822fc5d89f) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xd55a3246))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1f63cc71873)) (.fork (leaf 0x1d22c454889) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x1d639c718c3)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x132834))) (.fork (.fork (leaf 0xd219431845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1f62ec5989b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1b235c6a859)) (.fork (leaf 0x19a2744688b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x1e62d459893) (leaf 0x14f69752c)))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x1da3ac7186b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xb5d64234)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 1 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da3446688d)) (.fork (leaf 0xee1cc29833) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1121ef)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1be35c4f85f)) (.fork (leaf 0x16a2744a893) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xce19431823) (leaf 0x15a29416825)) (.fork (leaf 0x1722dc5a899) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x15224444809) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1822c456891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1e23a473869)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1ee3cc6b8d3)) (.fork (leaf 0x2023045e8b1) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x17e2c45782f) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c718c7)) (.fork (leaf 0x1722844c889) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1da3345688d)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f63746d85b)) (.fork (leaf 0x15e2444788b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x5a034)) (.fork (leaf 0x17a2d459895) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844e899) (leaf 0x125e44486))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x11d88a)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 57 [59, 41, 25] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,⟨(up h 96 [94, 88, 128] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 90 [89, 94, 74] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c22185c9b513662c62183c46908b90c0e2ef8b810bc10bce39e873685db2bec33780bd0cd90bae583841904f10b6636a861885772ac416c42b985722d6415d42e98d421a9458c42e79e6e0edc79c42e39f0211c47c142df9f22061c7c942d98c861cb216ac88b05a90b5e3b28bab0ed50b3e1678af685ab22240a4417582ea2bf2168c0a5018a0532167c5b5171a16ca166c66d15f50b261c88b5907250b0e08d814c8387362c0e18d8c84ff09fc584427b84f62c1a160c45716190ace3ef885485632bec2748a150cd90226044855116110abe57d84e70d4619d2156cafd0c7e1a4a155c15f0c421862154c8d11762233a153c19f16010a9646d8a9d11950a760b78afc85370a6414a88c9154a2c3214bc5b915ed0a1e1a5828588f6114a141c47f156a2c0213ec8d904f90a0614f82a1028d09fe08a88b104fb23740a642718b7a2bda134cafd0d362e7434a4267952e2a1422d425990e621dc0a44115961222b408a88b084af0a5c149814684ab0a7414d814684a73ecc7e141fb83f637c2128c1fb1bdd093e0fd8dec849b07ec6f5424b83f637a20d3c1a719fd09260d38cfc8487069c67d423b834e33e211bc1a719ed06b60d68cf0846b06b46774233835a33b2118c1ad19d508be0d68ce8836f06dc669422d836e3342115c1b7199d08a60db8ccc844f06dc66542258016330a111c1dd18e108860ee8c6e843f0774636421d83ba31aa10dc1b9189d07460e88c3e8433074461e41d383a630c20f0c1d3185d06d661081e1036a304a10bc1e1181d085657a850884272bc427942118c721a62104c69f0c4e19ca101c5f50bee2c62100c7e7136e204a0fece050ff2381a0fdcde50002379a0fbccd50c5e335a0fac73b0e7a1cfc3a0814d03df219c4358b1883d723fc18c82fc83d305ac57e41e7810a01fa0efc96912d605220eacafb0ce506f66238c490377153c57f41b7998e057c66441ad99ca339c088c64715fa044458086488357335459f8cd6834f33cc0b38cf4831f1664581406b996a32cc6458b3b1919002e0058ca11961002e0f3806b03ba31cc0ed8c6503aa31540e88c450356069c0d681b70376063c0058fc11f7e2f52005c00b17c5063e0c78bf0837706ec5fd41b7836e30220d6c1ad1831069e0d38c28835706f461b406b83ba076c0dc81d103a6321c6448c7718e231846318c5918a230fc61881df036a06ac6088c13181a30040358bfe83bf30840ef8c1c83cf07740ed81b9193a327c6458c8d03c6320c6388c63189e311c59a8c4883c732346458c75167231da0f0c1e117fa053c5ff41e1835630020efc5d115f10776633816118d1076e0dc81d518a506e60ed81dd037206d40d58c23184a30746088c13181a30040348bfe83bb074c61941db83a231020eac1d503a606f461a41d583a2310a0e9cc2b000630b20e8cc3902ba30ea0dec1a70372309a0d3c1ad034e305a0d6c1b7035a301a0dbc1bb036e2fe20ddc1bb037a3efc7de8bd2837b002c5f041bb831e2fba0dcc1a7036a30520d3c1ad034e30120d6c1b7035a2fda0dbc1b703723ef47dd8bd08373002c5ef41b7831e2fb20dac1a70356300a0d3c1ad034e2fd20d6c1ad036a3eec7dc8bce836b002c5ee41ad831e2faa0d5c1a717e606ac0d68fb71f6a2f2a0d6c00b17b106ae0c78be6834f069c0d58fb91f6e2f320d5c00b17b5069e5f4818f95e62f92005caef17ad00260048b790015062e0048b770015061e0048b75001505de0048b73001505a60048b690015001e0048b55001500160028b29000d059e0028b27000d05860028b25000d000e0028b23000d00060008b210005057e0008b1f000505760008b1d0005053e0008b1b0005053657a8af11629052e5798aef162505265788af51621051e5778af3161d0506574800a82772b9c00541379582002a090ca4d0015047e525800a823b251c005411b9022001a08cc80f000d045e4068006822b20240034113900e001a086c805000d0406401800681f3200400340f58ffe001a079c7d3000503c63e8800281df1f1c00540ed8f8a002a075c7c3001503a6330800681cf197c00340d58cba001a064c65b000d031632c8006817b195c00340bb8caa001a05bc653000d02c63288006815f193c00340a58afe001a051c57d000d02862bd8006813f15e4003409d8aee001a04dc575000d02662b98006812f15c400340958a4e001a049c525000d02462918006811b1484003408b8a3e001a03ec51d000d01ee28d800680f3146400340778a2e001a03ac515000d01ce268800280df133c001406d899a000a035c4cb000501a6264800280cf001c263800480cb001c262800480c7001c261800480c3001c260800480bf001c25f800480af001c25e800480ab000c25c800080a7000c25b800080a3000c25a8000809f000c2598000809b000c25880008093000c2578000808f12240044045890e0022020c225000900fe10f8004807707a4000403983ce000201bc11b000900d608b8004806303ac000402f814a0012016c0a3000900ae04f800480530264002402780da0012012c0650009008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x57c19f80fb01ed0fc657d86a307f50ed614f83f087030ed41c0437d95ee16441be44f19412289c4fe420984122bea100c00504010a1e1438b0c89df1ab40c88cb5196617cc2f6843301b62bda275caf70b6e2e14138412395fe1c7c5c3871c820b059c1da810502f203f4091445b8a9605843a688f50b09115e586845b16ce115a198c33115f10b5e16b8b0289bb1a5457e44d788b62c32229c4531619117622e8b0c89ab1cd458044d38e622c02268c71b15fd133e38f8afe899b1ccc58044cb8e5e2c02264c69915f9131e33a8afa856b0ad458444c580021f620c3c1871585127e00288128317062c24f40cf819e2bda261c5b515ed13062d98af6897f16dc57b44bd8ece2c0a25dc763160512e60b08584896f22cc58444b5915e2c220f6c00103d912ce4588b08896305a44a444af90ba2c12256c85b160912ae0af80f6856f0adc58442bd857a2c2203fc15d00fd034e0698af68197032c57b40cd819a2bda068c0d115ed00ce0a78032885f059c091417782ee10ba0b6c16d15f9056e0ad8afa82ab055457d4071800601c20a8c15115f5055e0ab8afa82b3056457d44a982be18620f2c00703c909d613a8b06894f19cc57d44a590a62c12251c66d15f5128642a8b04893b062c572449b90b22c12139c273160d123e5398b0c80130024575448b94d62c32244c7691605121e38b8afe890b29b4586445588aa2c32241c5df15f112060ae853888ff178c57c447d8bb22be223bc5e115f111b62ed8af888d71dac58144678bba2be2115c7651605087e3b08b028097012c58284ef15f5074e115821f197a32fc0358467043e32f40358cb3196a32fc2f68ca3194e32440e98c75031e31da233caf71942329c64881d318ea02ac63b421f9942087a231cead06c63aba22cc7631605054e0a98afa87872c3455386e50785114657b854d052d113e18c891105f5113669a86a71a6d084657e869f0421112e57e826907961a8c0a64449945e111e4ff8bb313ed106e20d8c1e843f087c65542e385c63e1a222c2e31f0906f60de8c4a82df05bc62d443f95fe152c21f444393ee27ec1aa883f09a9110642b8b04887f2bfc39f871a887b3d845188f628877362c3a18d8c88733ab446f8eae886f095c21ac30f05fd10ce35a8199029a10c6002814a885b372c1108dc8885736646cd8d8b1b1a35fc5a98d7688531cb4580442785ee2cdc18044218f4e1d820b9c17315f9107653f8a7b16310c9e46d88d716310c1643a8879050b0a1458642c5860a0c8c1804279883204a41f44225903a138442a422196061eb457c421b864e2be40f1c5670bb1077657e864306fd076e57e8a2f055906e6582807d0126214a0dbc2c511be2c220d6c279160d06ae0a784d4834f189438b40ad9cb60a4472e400b835610740d381ad03a2338c0db82210436002c0dc81db03ba330c66281e3044a31dc63a8cb51966311c62480ad0b562bda112cc4f18c6089463b8cb518b2170457c422598e2317c6378c8519323284656421b843631fc112806b19290886112806b04423264657800b198910766808d0a8357347c68e841d1a1a06ac687441d83a2337c11a8249045b340468441d1845a107410f8caf03a2088464d441d9982087c6508caa843f074464b8c9503c6074e0da8c7a83a306d410d8c80836b087c20e842103a2074c20d81b4884306f4626441d82de317220dcb0708362be460e85051835106e57e8c1d00ba306a20bcdd7000e376220ace13000a3852207cb071c420904711440d95f23b9c49f8ee888133d5c1c58f5885c70b8c7c1846b1f010b8e1718b0c880f3e8c0c58fa484473eac0048fac8443086c642822302de076c630421b8442101c0de821a880f05bc62f41bd988e2bfc62481bd01122bda202caff15061006316871682df315c18f8c5882d732cc65a86090c06053201acafd02d600d40b743ff82c2052a1fdc4e30ce90fe631c869681eb2c1442b885d09ce03d40a643f7924a247c58c43f588d6294c22e43f18a7e150c2a28af7161211a418781f905690fb608c814c87cf1c7457f43c79e6e0f1c79c43e5941a27f21f0c2ad02910f564558b0887a71c5457f419b83362c5a1e5cafd06fe02c434a43c59b1636343a88afe87872c345358bbb14e50f0622c8b0c877f1e9c2ec43bb961a2a944ae8a6a876f25544ab8148876719bc57d43ab95f2177404c83a98bce05321acc3b3076a052a1abc35906ae051a1d3c86510de05321d2cb0911622ebc459409995f2177404c85d8874722b4584409d91a6027446443a18c022c621cccf3713763ce21cbc8f311ee05321c5ca1716090e0607e82c886ff1a4c57e41cb9b16072c6c6437d8a8216d21bcc6c30d7e2c621bbc6c10d8e2c621bac81502910b8e7c08f8305c62a1c584436f8d322e0434b436391da239c0a64171968205c21adc9bd13822c621aac96112be052213bc277160d0d3e69d8d50869b2a94444834b8fea0d164698b8911990d0e3b58b02867322d4584430786760c1a19bc8d31716234219ac3cb162d0cce31f89a6865b21841964331812e027c2ef42c39ed605dc7b6409d813a0b0a197cf371e72271c4e4814c865b17ac4a4432b829a1f9445a432992760aa218fc56915f10c7673f8e9486373bd40b48ef686233e3418843158e6e2c02189c34108a90b7e16f8f9686230b7c7ca42b98572) (ReplayFast.packedGroup 6 0x2bf40ee86430c8d197e69a86b51a6d19766b08d68872f3ab41cb8eae8cb7133405b84288cb328544fc40a38672028c1d14657847e08e40a346559d0a3a32329cd350d5a34da328cdf3040a37d2327ced706423b62309cdf30a4637d21d8c3b10c2519363f5897a8c97362c3a58d8c8c93190c51781dd0c8f01e426446338e7618ca0adcb7f09590386580873d02b5036e65a8cb301b603840a546458952052231bc0c907cd18ce3a08b188c633a9475d4081810201fa311cebb1d9d187e02d8580841f083c0f6461b861e0be2045c4a30116129a30cca2f03b9185e7978f40836f06dc0a546158a36103416f851d045a0c441244613875e2c5a03dc07b012611b2308c73f0299183e17e8b5f05f118266b48d7e8bfb2c142738a15093711045d6849a8bf7152c45b40af815e048a2fbc4e1029117d627384410bc702541d945e189b606aa2efc0e9017613522eec47f1712119a2edcb05141a1fac046c4a1011a12ba195cb0904fe09f42a5832a8bb309f40a687e5096d170e57c85e50aba120a2dec3f304f116ee58487eb152a0e8a2dccb0509d2287c25045b78ac61202205c40b07d116d657b892709d22bdc2a684c28b6711d458b45b19602190c2b38ab1085111c654b84711611028624380a107cd161e2c38b008b5f029c05481468b5b0da41c2845c8b5706ac0a4415b8c7613520aaca071401039657d8155167a056a071c0e501c62c5a2d4c4df0355168609581468b3b13840d5459981360294241459595ee15242f2829685e72c0431d82f28b1f253c4a881488b0f156c39f8585862a2e7c2664583936e26e40a645578aae0fea14ec1bb15ed05c657e8171053907660eb81d9162d160601e80a9024e00ca183c307161915fe229857d833e06740a3457b83f207b22bcc79f0979042608484aa86a70d4c1a8814682a705445a381528aef05e40be814a8aeb11a422f45738b361202190c32112522c22291c7ed1609034e4328b04819b2bdc0698b330199146678a8f2c8a2f3c5479442439e123b7412145159d663b1a289ce891d4514467448e9c8a1f398473b450d9c6a392a20bce351ca1103e20b840e8a1736446d345099b2236b2283c32d1af513ee6b28d7a885b35946c04237846e3542113c2271a5910566898d2c8497089c69342299a26349a10bc2170a323b2210bc2170a2e3ad210bc2170a2a3a7a10bc2170a263a2a10bc1fd0a2239e20fec1fd085a398a0fec1fd082a39320fec1fd042e08a41258dfa83fb07f471b421789f2085c2878dbe89f313d42858da889eb10cc2848d9288670cb42838d7c865b0cb427d8d66865b08dc27c8d52846f08bc27a8d3c845f089c11b8d2883cf0574009825503cd089e11782271a2905a649181690659102635681910865101e58187a70b3e1d8216cc95102be18fc31282d885c72b7428641b5836a148a0dec1b5194e06f42048cba845f06d4117840719510b0e16182e28a3f0b0c28f451b8a36147a2b8cf351e8d15be7998f468adb3cd47a2456b9e663d122b4cf111e4515567888f208aa73b4c12745519d563b022a7cea91d8115167558ebe8a7b3aa475f453b9cfe3a5a29cce571cd914de72c8e6c8a6b39647374533847639020fdcdb303f514c66da81fa8a5f36246ce452d9b0e3672295cd891b3d14a66ad8d708a4f35746b9400b80163522292c00b1a8d148e653822e836b148c0da8c7c8a4731e464942239f36088a124cf99044508d67cd8f9e845b3e647cf41d183a234c20f0c1d11a5d002e0e8800b1a65074e0f08d1683a3148c1168249046a074c0e88ce08a47078468d452183c23462111cf9d04450b7e7c782de85c73dfc171451f9efa0b8a222cf7b088914767bc844485873d54161451b9ea60b0a20dcf51083510367a7841a84a33d2c128424f9dca093a126cee304990c6e770831b081a3bba18dc31b1df9146675885179d36145674385139cea144672f842d9c9210560fe8e328477380c11d42339c0208ca118cdfd0461103e6fc822883fb092c20784151bee07f47044415882a385a207c40f1c4907ee6e381fa843b371410e42199b82086220bcdbd042d092e287824b082e36ec2168dcc882f105c6ed450f9b4a142e6c785099af2141e6b184fb9a9e13e669c84f59a4a08de1138d10845f32e40de4227881213d411b822f19b232dc11344f59a02340a204cca5080f31e4647416f981a05ba129cc0b02dd088e1298223080e3ea2111c2231f61094e1298409080e3e9a204c2231f5d0b0e1618f6908123d7a161c2c31ee5106e20d8f6708123d7220dc2c31ee109461288f6508123d6a128c2c31edd093e127840d1de5093e18d8f00849b09342068ef0849b0c6c77f424384861034776424386363bea11dc23b048607f47084243882a387a11dc40f1c5908ce119823b03fa383a11dc4151c3908ce2078e2a846308c411981fd1c1908ce20a8e1a8463103c7144229845208c40fe8e0a8463105470c4229881e389a0fdc1fb045210b46ea4229882e378a10ec251043a10b46e9421d882e378210cc24f043210b46e84219882e377a10bc24d042e10b46e74217882e37720f0c1e10486074c66e823283c3340468341bd837a08ec118822919b506f66808d0482df08740b781bd0432078410b841a89e724fc57c40f782be04bc08480f687f7057429e853887f32bf434f83f8867f))) (q (ReplayFast.packedGroup 6 0x15e62bc8b028f6f1b5c2a18572844b089458241e7801a079a2c4c81d0b11063e02a818e8e970f3c3a5471b8e362c2238bc71715f906d60da8b008937126c58247b58daa188425446c18d8234da20ac5210829132e2658b008f67208440f81488f631fac50684a08f5b1b64242479d961a0d5c22a47978a9a1e5a3ccc35703d91e5e3f58a95116d1e5631084868f273b3c126435386a61a5a3c8c6250951162628185888f1f013c43987f50eed1276549849c8f1b1fcc324814c8eaf115403f86e48da72a1436987568f17063c0a446e5868e0d240a3418f80a2013436786e4815702ac0c78af68b731fac2dc425384a615523c4c28d0ef22c5a282c22f046e0d3c3378d2085970b2c21c8b0880bb01742828afc8f0f3adc3c2c7291d960c6a3c1cd3506ee34da33ec6a30cf91e0637186e102911dfe073814c85973ab41658eae8efb008400f80db15ee1c4c57c477b8f462be2311c62304991de672d87751cb91dde1db87e309890a3672e8e5b051a2c1a147c28d051e2c5a3bac28f160d145628a82428ee739744148b0486eb206c1ba47718b4e16941aa476f92c227da238c47115fd033e0678af68483090458340d98762036406f83588ed72c046ba843b0ed335fc6ca462f95f613a425141cb9e8210320e1c1cb03862c5a15dc2bb160110ae440888502910f1e6cd842b1aea35fa181c30315f10cd679b8f39078e0cd20cbcd8b01a236320c9c193032e2c5a07fc0ff0c5e2bea3a5c3cd0296271c3a547679d763d047678f2f049a1d963938f1c8ec7286c24e4761961207fc3aa4757955229da3aacb09057a2ccc15b44298f4610a23a9c9b1173a26aa14ec54d09850226044829c8ea31b645428a768e97000c0a647498fea1312202c40515fd1cde3f988cc8e6b25345528a768e67253439944058db21012399caa505aa29da205c30f0532183a08bc4af011a045a1f5cb050fd6283425785db022f045c0a6419987d6102a0c8cd351a6e06440cc814a875317941d4473195f618b450784a286272c34234831280bb0174583472f994201aa12bc2570c351ade24c84888cf7248c4978b188c9f2c2435b84b4887b10f433d46158b1611aa0e9c1f71a462bf457d8d0f0cde074c6958d3e8aa710f430a42538c9e154a121c2530c9e090a128c43d04a10c6e327831a8a4307dc290440f8c26103a118c613046113d60fb816f09ea36b2119c613046514ce309853283c307dc0f0472d83ee074a113c16f03ee089a0e8c1f703a1141e0fb816f0a0d10ce0fb816f086507f60b781f70c2607f473b424b82de07dc12544f983ee05bc27c472b82de07dc27a8da6846f07dc0b78236845f07dc0b7822e80d707dc0b7806a865b07dc0b7832d1b0114a600585288a4f002c293451b887a146a161c43d0585147e21e851e883710f420d440d887a10322b4c2530ad115561298554849b193c126424f8c9e3b54127472984a63c32393c2531e1d148e2c8859302910816291820516111c7e2c8859303bd10862108b028b1316242d4471d8856357c6b4471995f2018428083aa87e32bec1f884e30d461c62068c74f0e960532067c0d11656033a38dc4b5175a12ca38ccb9707651c5e0b68b4b02e902260448afe8e2b2c2418782b88e2732d42f68cb28e2305bc0fb822f069e08dc2268d2289b313f426c81aa8e17393c384ce2f1c711b0669a866f0d822bea383c2530c9e3c4c7238e3b1c9e39ac73e8e911d4a3aec767824d1e1e3c7437b8f191e1a0c6c7658eb71d423a3473d87059cce38bc28646f7887a3cc404f85710a3e103433ac2df0a3a0c4437b44cb89962e8421441b58f461b8c0da46518602183c11c85ae8bb312645868ad1160514965068a00801707dc29286511a4213b42ec800a8ca3078400544ed8cde3432129cf0312c63c120fbccd519ae094c0fb8afe84a703fc57d416f960a05bc33a8af709da094a309c6130ca22c22327ced91dae1bfc3278b048dff1a5457b46f79f42088a2ecc1d303a111062ec8b0882272c1427082250226110237ac41307d11bce281859c8de3113468746ef81f2045c46846e99c8e393a346c68d135d1b9e08b80f91195186630c8afc8dcb05241aa864105551b7e567895314ed1b7657d81490c42022a01ec03d006511b603c809108d91b4631084a28d97120c03b847c8d9317a42f58b188d8f2c144318a07095d1af658485230a9a0e8a35bcb85067106ee0dd854d05710b3e57b84e9059d1a9e50a8a02859b2bec50f862d05991a7e57b85e904e11a6e0fc86968d33110408984a0818b121c06284d08d2f08340f6469592622c12349c69315f91a3608689a688bf118422f468b8be217bc58c415b82b612ba342c5670e711a0e144814a8cff2bec34f862704122dfc26340a5811e020204dc09b014a11b233ec69f029919ee79885710c2a027e7a08f4305ce3c947954097813e025c236418d9a6a063469b4679889a348c114456195fe1cfc2a584d088df11bc0c541bd9d423ada0dac561085101ae0da806b037919d6129804b02dd19ce71c8e4e8ce334d435e8d36804b033c01280ca8cdf34d40c08d368cdb2bec0a5857700860392334c27d068a0aa43f986688cd709f41a246698aba05322fecafd0c7226bc07384c88bc7139c2f185fc8ccf23742ae88ce8ccb3c6479546638fe60532324c64915f9198611682488c8f) (q (ReplayFast.packedGroup 6 0x10865818ad108411f6e43a87da8e0b0d3c37885048d6b391c71d8e4f0e09002649e80088d5b1ab435a814c8e330ea438c8501119b2e2423f47b38f66231e49d890a9183362c6ca44dd80ee024426e48bf82c2053245ec27d116d117e23a845e917726fc4e28b1884f309e45814473961a1184239845c8cc30d6c24f451d8836147c28e82df0622198245ac56715621f1a3f3cf251e561f9a43dc51d062121761ad83a889af2c34230847509ad21062308465162d1fb62388a9507191d5e3fa87568e5f2104397443d90f610f214cc87b05321fb2282c85d108214120b7c299108221740b741fb853221ec0fd46f790f61bda383c87b05321c1a388c85d10821c422a9c87b0aa5143e14c850e89eb210442e84f48a770a6429d431d85320c72113c841044d141e420885d0a0d10ce420885d0865092e420824a89f3210442e84f88e57210442e872a846f210442e8236845f2104117406b908201aa1a7c85d069d0cb642e8841065914a642e8528801721740058d5b1ae50b7e43d82de862321ec18848b3853239ea458c85d1aad22ae42e8d54913b0a6473e45bb924e16ea13ccb0711620f741ec83d107b609e457e889d15fe21cc4558b0491630f741ec83d107b609e457e8af90c292276583889d160a0f741ec83d107b609e457e8aff1156185457c48af961a11745a88454915b162c1d485be9157209c2c48af89153031413f48a795fa1e9c452c50306fd228e31c80e91041228631c89b91041227644e895f0e921f7c58246118e7a184244fc0fb095522760298055105e2c1244dcad70b2e1db20fec85d0532210472381fc8ceb21ec28f86749133209c1a14889800e2c5a443ca0f13f1221642e884104960d3c2768236910313f42f045098a1208621e1c95d078521fe506895313f121f63d186cd0ed921ee7c48ab31f150a6673882991ce221e4739429996120a64739452790ba355c293486f9b0a0f1a168c54705a221aa436cb0d15a22574247486b852e2df413846378b162be2256c0e90c6d06e63a181c91601024e58281b901262ecc2564865893212ea168c48705a21342084c0fb0211217e58487e5106521766a586db1a991c765808d771b061c7242dcb0d08d20a5422a4313961a125c14a831281a7396c0698e5c90572c34415845290b31d947974857942a27f242acad70891168609685a090a7142c20740f981f204643a948519b16071c6c6484f8392357c6c68d690ed10406080811b0ea521363f9875302360d12424c8cd177a232a423c84115f23284389822e90871cbc420cc75015631da41ecd6b1afe1fea36dc6db160520de3948e5290672c24493854d07a920c6234834106262d4422e482f902e20740a4482b96da0f02413c6d50dae0522412ca2f129627f2411c82b105a130a410c9ad176226ba40dcaf915fa14040ed82690292158c2364815825e04c4140481386460c2417d4811825a04ac14045b196021ebc2d8480f804e033222ccb030db21162406c2191b2a36aa405c54b0299087607d838c80570ad401582bc843336e410c416f9b7205ba0fdcdb90a5636140fd8d990a6636bc29c821d063a1ca429e8e5304a639a42b58e7d0f86154a207cdb9081d20266dc821c8a6336e429848079b7207ea0fecdb903f910f679282171e5e10f42b88f190aa63c4c1cc8f40900b2c0c3648ac70455033657b804301990eb608783ac89172c3456a88830915200e2c5876c9003255c3c8465d9b320f1c21d865c8fff0e2c4b78963071903460688afe8d8b34d43628d368ffb192c57f47fb9b2e357c27d477f81161dfc25347f7934e2f044d447ed9b723c942168d951b56086471c8e4f1cca39ec7468ea11d6e1e1410b8f2f0ae213ec285840f0a1a143c28885151e363cac3f647f18f5e190c39c47ed9e86103416182df0cc20c4422282510fcf3cf479f83991e26145a3a5cf371e7227243a547dd9cb6397405686828fb72a0439a47d9898e1f5e5bf84a681ff03fc57f47d588260eb23e9c27d0e4e157c1544037806e0e52368c5030da115662c187f313610fee2ac83fa8bff396c1d38e5c848717fc302832e83a3090c0e887d11a5507460e88d428fa334d469b8d23169e34823e7c14f06a91d2e79b874b1e7110962128b068b53164c2d447cd892e186e14a861a8bf317cc2fc814c8f9720644a58a2f141a280a36dc6db15fd1f262cd859f029105fe0bf817b162d12062a084808f8f23245db88ca8f8b241c12082f88f873a443e0cf411d4a3cbc75d87930ec91efe687841515f634fc6a0866f0f7b348411447bb88723ada349cafd145e1a4a02ec05d15f11d5e3218a2f134d1c9e13e814d0fe6234a368cafd0f5e0772309c7a3043d14be54581868a5714bc2958d8b1b1a360c6bb8b531ae915a641089f885af0b5c11584991619155605584ba8637396c72e886d160900ce01e8afb029e00cc0a4804b0da1093e3ab8b0c8477093c11d4231849e155210cc219046107860f08d42848707446a2423b8e4e15a210bc7271e3d07de18d8eb31d9905be121861302de07dc10b42338466184c11d8e428f7308cc71f4729846638f218dc31b0e510936768824c884b28bc2128afc8eef1b6c25d4353802a0d4a353c0530eed1a6e517895d0d4d0a4e11c82930d351e5e49387968f1f014c3c746d390ea1b4a30acb030f4e185238cc05f0e31) (ReplayFast.packedGroup 6 0x24762c587a3125d213e4ac8d9489df2bf4691866f03f911161a78005109e0642201c34f09de34da1caccb51966247406d43118586094416f8445046a0c44111438f872a2cf41c741cf8f3e11aa0c5c40308ca0c5c0e7818a92eb0d2437286570b0125ce366861292df148c43246138f92184a4b6c355088d1d5e5868ad10ead25a62c380e10299259e50687eb0c4a25ea4b2c1670fb9256e364886a92b310ec6bb44ef9a1e13bc57d43ff9e6e3ce419783cf079a0ffa412ca0d1049253600285f891a71d1425c41c79b1636340e388d28def322c57b8d0f15f62be465087130a09042609281088cbf35dc6ca87fb0cbe065a0e4cd8b1b1a065c0e481c7086117f679786f70ae23c6478983990bf925263c987650ded251e10b8f2e928b1b9442d49438d5a10ca1eec6cf07b9197e32f834e91df23bc26149419a1e2bec57e8d230cde245a49fc77b127302ac10f493381ba0362277c34f0a0a13bc69a49319b5e2022497c6cd097924b669f88aa9257102469b49219cca22ca48ec1670bf1080e101858292273654489491784520d3a489ce4f1b56086471c490d941a252c4fe490789563ce240dc7931d6e206a482c55112073aec480c25311ff1e4c2b0478f9cd214f444e82531d2215ac752878e909b0d3c6b5481b8f0a10f2405c34f09f51fb672d8e5d063621a458c43c387862c323e7c44506211f3671d8e4e8f6f3a843d4ce6511663a3235ace5b05123972311c6b511650a6631182988d5b34d469b819102c21ab23c7c7670aa5185e3b28f770c2d1d4675087868de736ac10c461d869e35ac6bf46179e5e17f67a085b1881a19d2292c94b0a4909ee3fc827a89f313e420745618ad61d94259c6170aa512ae1e683cf02950f7e58086db0ac102f605e8419160d0f76320879087b71fac50688fe87b3187431a84a88213067408443d38c4e0bb425384e101aa209c091434d8aba0aa217bcf37079e3ce20eac4710fda115407d8280817b02f45818ad715f2168c49d8b05036b244440c890a817b1ea40da80bd15fe06740cf86db16062bf40ea8af707b20f741ed842515f21e9c17b83d907ba0f6c05485af050207b4213826d160d0bde5828b07069a2bec20982f707ba0f7c212814f007a1f3c02e85b107c10bde1408147074a0bda1e8ca93151a2c621d2c26d03d90d3657e87a7042212241a189f10b360d320dacafd16062c043d08619036a2be213ccf2f0ae20f4a0edc7c9084102f65818afd084a2be458287a704f2166c2cf835515fe16c43e488270c7e076c25484c9017a082213cc27915fa2c0c57c87a7084a0f6c1ee83d103aa2bdc2558b050f521f341ec83df15fe1bb421089f513e223ec1d284b30502053c01e805d055a158a259c8fb15f22bf425982f68b63205c47d45638292104e2b187b684f31ea457e842503aa2bdc5828af916061e9c57d821104f2053c2098afd0f4e10942cd87cf0699104e57f8421113227d44f888fa869b082415685b0841314042e885d3041109e657d8afd15f21e9c1ec83dd07b6109413c859b0b3e0d541a684130502057c2d8c7c9105e23ea255cb0315fa1ea40ea8af707b20f441ee83df07b6109405580a915f21e9c582827915fe1bb421089f513e223ec25584270967114c27982830cce21342fe814d0a02178440d44ab852a0e9414044218f4e08aa1d2cafd0966057c2808503084203ec3f684ab072204441d2882104fa271c405871a89670dfc08880fb095510864508a9504fa1c6c2a1882f0f1e052213ccafd15f21e9c1ec83dd07b6109457d827908260a040af8aff06861b5c115882f13e223ec379882688270844213845309e60a0c334866700c2104a13ccad1096610820dacb011562190c2d881b50a061b8413c46ed92ba2b44552875089671bb437584b291ff18ac4bd48fd8a1a143a47dc7df0e9123e627084a2914702640a6483191ba1c6a3d6c7e912f51ea65868b0312ba2b4457f8757961a2a143d6469b961a0a54418440195fe2a5420041b99b1606e46c642ab8c7e0aaa0eac1d51606162c57c434d95fa21d4552884d0826199c46e85d3069a0ab40a441d583aa2bfc28ecb0315a21b6425d43d39e4a3c6c3f38f2b07a5138e27185e709d512ce417869a889713cc49d84268827084457e814d0a02112a1e9cf430a3907561e98afd03aa1b6c30a8af887a71064583427982920d543ab41d583aa249c582420984fa0aa20eac27911f6104c57f854d161a0f641e8842503aa106458341d587a60a8c14a81d5041212cc3f680ff05622c121e9c27911f6104c57f854d07b20f6c212845508e2216c1e988a28c0b1fcc1a244b395f612cc13f88d711b6138c47c85bf1412284c30284dd16321ea4581420995fe0f641e8842504120f4c4ef8471074a0e52451cafb114623e450a8b0491472bec2a6827f11460ac458248a38c42096457c858916090f4e57d8aff0412189c4ef88a307a523ee57e8419160d1d1e3a38b188827104c58346298fd60f52240c6e309010fc654e8b18874b18e44e4882083ab2bec50783f112960e9413e8afb137218a441080b103a923e657d86a309c60eca47ac9c7093d23ce29e82528e0b34843828afc91df01f414b41a78a9a2a540d348e78c7a2002240c56509011c16125870491bf162c57c45bb8a9a16ea2b9c9270fd612822a0c5410ac615ca469c1b90295)))) (q (q (ReplayFast.packedGroup 6 0x275412a8da113c6067c57c88af0186183c7418e9908a6135c44084711cb624a418481d91abe0cac71781c302fe2c5c6b68063039a01fc19780e503f605944be8d68822b2be458086cd156222042b387a308520bcc26689691302265c13e87e5093e218c4308632804b2bfc57c802509a606ac4ae896315f6252c5868b03160a07540648b0711760d540a789d5115e11c408482551d06062c687872d03a222c44b08d5f1ada20bc6d0841108463ddc7898e471e4a10e42938f49036a10844408ec30186278c0e98e5b0c1e3a644558929061235a41958e2f0386018c19781fa804b2be414c8d77035625745868b03160a2d9c0ea8afb0192134c6d08d0f0e5a074429388b112c6252c2128961160e2cc445d82bb1abe35b42958807140e28441aa814f105e04247bb8e4708723d240da842111023b0c0e988ab0e3a36bc404823309761b6c16b87ab0f3e0c9c2218e990e5e250441e84fb1b5608643dc8e530a6a045401284f305c209b415481ed063e079c0a3402592c62c34084814f04420c3c23484370ffe0e3c22b865701fa079c042831f011e06c415f82a90082175c2bb814b0b5205d409a8024822b3c4c741831d0a7a094c383840f0a1636341e281970df61bf408a44438f560c9c17785af041e0d142e78a9d07ee2c6449b88d10962175422144d395fe0a6458042bb905e27ea08ac3f702290a6658181ab12be25844b98af883ab075457f425b96021b8c2b287a1057507565818afd03562c1421281d513de096c581841315f1096e1aa81a915f20d5457e88a71326265c31c866a83ab2c0c0d58afd12c2257c0ed8af883572bfc57c8d0f0e5a074429388b1084a2c0c58288b70e5e1efc4558d6f0a5626f412d8da1100e1b3438e8daf101208cc36d8ad10bb227745808e990daa20bc4fe890d1e2626440a78d770eb62bec064818b15ae3b0c7238b0708723d240ea877b1d0606ac2118411074a2754307882b01860c2423a8e5b1c5e07640bf81c3162e14e439481cd063a394c03f853d1cd20394129889d02ca3a444a08d5f1d4a35ac14c42658c8210a20d5c88115fa27944538503170e18e40d5827d1096211425b425b95f2343c39681d10a4e22c42128b03160a22dc39787bf115635bc2958d5f1ad221bc29884d315f626f42ec80c913ba062c56b8ec315a2391c58384391e9207543bd8e8304b6108c2088da11b5e202411983a50542183c1848e2f03861ca47298535063a030c0cf882b1cb611d47348e9903b22c5c0bf889d0a7a0734748807f13860394746816511662504732842d1225096e5818afd0f4e11aa0d4c4ff0bc1030e12d8265084d01fe06180bf00fe06a40f243a5966225d408486570b0227540a383a5084d279657e8503110206ac1e5884b065507562128b03160a22dc0648afb0152029c37289e302be0674084882f1322251457e89fd0a0622043d3838b03560f2c13e81d51096211419c49e3814e02a459b85af0cae0a040f6826d0ca1235648682d9105d134e4ee8b03137a2c145668ac7084a2be45808ab10ace1e8c21484d3099a1904417899113fa2204503896904fa18cc3f988d493bb2bfc581841315f1253665a8cb3129a036a4dec425088e2c1245dc41315f122de5868ad1088d1dee14a830f0c1d15063bd846a81932c0c0648af70b162be205bc42500ba2cc41f040af816e02ba064cb03160a03244af85410d922bfa2a0c0c912be25845818b0515ee249c57f829d09be05242a08af8904722ec79c40c996062c1441188fb01922bfc364caf7124e0a7426f882681932c142128b03104627f450389dd159a2b1c45b80c90d922bfa45bcb051606208c47d8aff15ee249c14e84df0292150457c46c995ee249c2a6829d08a21394422827d116e2a343648af888532c042b3842890cf219c258482396062c1440b881d1046209c57f482396062c144ee89e310462bfa31ac50d0a1e3a3a064c6351042032425448bd956219043424823903a205c0a48acd158e2bdc493854d053a11441ec882309ca20a413e88bd151a2be436483a90fe626f424f49e395ee150457c48bd95ee249c261882309ca22f24efce8d138527765828b03084a277c4ee8afe93bf2bfc57b8927053a137c4ef835508262be24efc76f1322104c57c49dd903a205c41384ba840f081c0f649c39eee270a4edc127024a051a395c72b081d235649b88d4920f241c79b49d9937e3ce22e7c5cf0f56172419382a88b633d047bb85b093af368437949d585420a04372810893a71e84366821e939b365428443a19e6e3ce44e28f39065e090c4df83a0909f213c41e49c39d4e3aec3c9823b087a1e1475b89c19d323a82265c27d0b06132c0a647c38ad639a42a9889d0f851c6657c80610e3113d627a8218853b0a7457b49bb8d9a11aa481cea5120509562348255115d134e5808ab10c76208407484d291ff19044c848cd9d7623fa0dac93b03690eae57c83a9119a0eaa3a3cd8b1b1a0f143a347379562184413e8736896715ac2594991905e23ec0a4498b924e284424e49158dca22ba3cbc27d0f2d0d3e1a7842c90373a8475d881a8fd3357c39547b38a060dfa3d7c9150b1a1eca188c40d0621132e3f987e9093d06f65808ab10ace1ebc32184ca82b33a340de824c82af0564595815692fb074c45549798f7e22aa4bbc6b717222192497ce671165) (q (ReplayFast.packedGroup 6 0x3d407f8621011a0a8c209891d16021fbc4f8887d0b3e0862046caff01ea18843138205084e13cc0798aff0c42189c07f8b05040a200408b88010c42189c582820508322b444fa88af0d360dec1f4812f0119045e24486db0db21b5c18980f7105e0232079cb0112561b3447f89f313e2155443980f30c1e0cdc18c88dd022d24ae5828b0111fe21cc40b88fa8f2b1b543ca44b7865609f425b491d854608640a78281033a03da3f7cb0505462c0436687a30fde167c23547ef88262642046c5af0c1e0c64112808d04b20caa07acb050b7a2bfc25184e101ea0a8c40a8913102e23ec4af40f5960a2bfc2de84a309c203d44f884890dae0d5207acb0515fe16f425184e1094e022c07a87ef0daa1b5c4138259105e23ea3f7caff1002109c27981230142121c07580d5029a1fbc05585af0a3a1aa40ce88e68fdf2bfc4008b05040a10643bd860f06320cac43a88af06f60fa409884890d4e235207acb0515fe16f425184e10116081458086cd0d9e048c3f7806500ce2c042b3842709e6057c25485af0e4a183c37387c7063203d44fa84888fdf23fc12c88170fdd244e15184130ac6057c14085af0067016c01947ef8fde13122b1c2590ac5240e3cf8b05044a13842ce849b076601742e585d502420bac1fb845b074d23fe3e486cd0a81239e1028453050619a4448848911ab27ac4fa8ac7159a23463f98b0502b61b1c08c886107e226c2467c03b084e13cc57c8aff08e22a14400845d16020a0c367856711961fca455c6cd0f4611aa098c1311155056e0ad8b049193044434381e88fa719e42b2c4ed12590de61bc83b280f7159c55888c90f46196c132807b0fa503c612f8e5b0ac901ee58284e700f61b2c24d80f10f91230606f8070840726cc4da82029177017423e41ad8ff206b245bc47b075922ce41384ba8ed335a43b486f28cf3105449686790749078e3d181e29163276479b48ab825e051a453cb0509d2285441784a08d871b0c1bc8091012a12c619384b0913b1b6424446ab9abe35a43558afe90d712645688b0c891312ec5c8848890cf165c25d484b9b2a0f12422c81d12d909965808ab104c920f627987c68b272bdc27285e7097d0a7657b8593053920ce2c582988b0b16145804831976e20ca409ce69084102f6429843b15fd001e05e80068a0f2bfc283843b10a51b463688afc90131f740b085fe8ed735a43b543e5905e0f9227fc27d0d660c9a201c23909fd08d657c8ca10805088e11a8222836b2b5c2d181b4900f35fc4968d68900b14f448148038db61b6422946e98dd22bfa400c471150a22ba3ffca950fd11fee284895909e91fa62a588308147028c08b83388e33017c38c47bf9d6e09323d9cafd0f4e1eca3b8c7b91ca51cbe75c824c8b9f1ca42e78ea48dfb25942ff46e98a9a03122fdc8dd0bf5077657e87a10a06077218acb8b06291b7e2c1858f135d1b3e366861102451aae216884e8d53067414346a7833e0a1a335c7e30e91092636686110e4108b611682488cbf2c0c36687a108d5111622288c08c831dac37945f9996a17e465946198d521aac58c429d95ee249c26f829c8c272dbc22a41a795fe1b540d345e180d608a22e7ce530b8339a41ee45bb9d3214422d9c2810509038e65a80e31965169e36688028b4b093411d45819c5e14ea258c3f7096115963748920832b34d40ca8d368a77105c4978e470a1914ce0f685ae896f2e1c25b4531839a0ec2222cd771602197c22287fa890316442404527925634d2285caa90dbd13fe14f869689c7053413e84b887b3258436a83d8846714c411944d3900e08ca221c5310a650b7e4038532846b0b7c11a422d85be08b2210c89d0a75103e44e8e9287bb227474841e183c222c20e8c1d111610f166d88808874b35044554353971a201219ec94516190bce3098b0285c325cc58141db83b62c0a15dc6db09750a664dd8b028527138c57b425588422c0a10ac04f0d4d0826008835283ab24745814109869204220c5c48d0315074e4a883dc83571b3c47341658b762c22049c86b15ed01f603e809281930cf414940b780ba0852012c051009a0d52003c0251606001c2cf8af880ff1fa4207400795fe2c0c01282551b421d743af8b050bb22b345638ad11c8e2c1c0ea8007160600942cd8af8800f0d5410c8055016e2be4064842516062c140d5802503a63a6457d818b07b202ac3bd8e831eee3b0c79284391a1e1cb40e888b10a4e3d2439787bf115635bc03f8afb084a2c0c582802503a606ac064818b0156243454a880111aa259c120898915fa26cc4c6858110260d142088423074a2754193819f1056001c2d9407f9e2608242088423074a0a840cf80c30c1e20ac72d892906120a0c23a8e2f03862c5c0bf81d9000e073403f80e502ca25046b581fb1e6e3ce44df89c5064e2c6449b88cf0cd21704433420995fa08241564255884a2c1412a8b03004a166c57c41d583aa2bfa12ac355088d07565808b03160a009436681d515f108661aa899083ab2c04558859b08520d5447f41d395ae20643b885a70b4a1dbc4c841b18f4218620d5cb0d12ba22da08ac6e504a9009657f8afb16062c140d5895d161a252c06480250bb2062c56b8ec313de2b345638b0703aa10442118f771e26258c7238f250872343c39681d11162149c7a488bb06aa053c08a8109074a) (ReplayFast.packedGroup 6 0xc6618c86fe83231b3410f418d9a6a34dc0c88afb089a2bf40c683788227044c0a64327961a2b3c44183ba85232c34552848a843305f402c8170842b13cc2e14209905e08540a44033847a00ca094c63310c607d201dc47b058100ce01d8b0d15fe00cc44e8af880772be401d8af70b162bfc2da8b04807700ec57c40f385221a0a01dc12900760e9c36d83410832125c150829f0b7a0fa41c58b0515fe1b3436a86d7160204bc0a784e1028e03cc2514129864e0e9c57f86cd16020d0409486d70daa00ec36d8419092e16f40cc83e9084e117c1c583ef06462c5c582882f025e167c270859d07660174281818902e104be12c8218807700ec58241298d9a2c042488479100500ee01d8033074e2be448885a315fe1b5436b837510e2231a01dcb05092e205421384f315f204bc1d38341006600ec57f8803050604a405585af0456000410788270f8e175440e859c82530e9c57f8129092e20541a08af90066200c14186d70daa285421384f30c1e0c644178209076a1b5c36a882f04120964439859f09c208942ce811301de08ac25188970baa172c37c84e2876b199c10c807b009e03ba01bc03707190e9e57c8033091109ce3fc827286ef0884464432790e206d458242eb8e8a2c62152c5a310f90a4e18e853c81d303a418a85de851316bc17c42798a861002137c62d094d08262fa8b0482b71e6c1934131929e19aa019c03315a22c3208eca85065500ce56b803281eb236c17540ef87a62bfa062cb05124e16e4582403395f22b441a0803280f709f4302814c806b2c043c08428806708f44358b05142a16f408e8aff047a21ac2de8b05142a00cc4fa89f100f600d414f881501de244c0a784e10502128c0ce80f2806b21ac01989f5158e27c4566807b15fe104c11e85bd160a285421384f3006a1b54401875f0506264427084d905da19a201ac69b160a2bfc40087e9047a109c27984130b7a285401d80af018a104c055859f0c1e0c6401a40c588d608843d381311252247c17c80c5160a13842ce84d90936175407a40c591f62644062815f04de14ca098cb05006a1364195411d95ee162c49384e905261654176814d13ea1a62079c0ff01ed03be3ef8748818b104c4c886dd0f6a18843348111094e2a741bb8716815f2bfc31384a701aa048a03dcaff047a2c1450a807b102a0a7c58086cd0f4602bc489859f08d501ee57f8b010d9a08f45828a15084e13cc03d40af960a1f7c26287f4806b2c14051832b0fbe1b72019caff041227c443582a3108614840e8823d0b7a343433c8d6f1abe35a46c283c7001614ac7178443160a285443b887315fe3ddc01d80f31e2600cc435823d0b7a21cc1518b05142a2bfc1d3856715fe1b344358b05047a109c27980ab0f92183c3da86210632048c04586cf0e4a1f9437389f502b500ce5808d77115e1a6c4008d7f08ca11847418033006a21ac4398aff01561d7c3e4860f0f6a188418c80af094e048c04580a1090e03ac0a6889711a900d64fa89eb006a2314461855d134e26c405d80c5104e138426c83ed093503165828aff1d8604c444884870c4211ac12c85d50b3900d65668ac713ea21ac57f82a31002106411e8873084e13cc5828a1501e63c4c1918bb700760314401875b104e0a0c24186cb08fa22ec27087c70a06126c17683b309461fcc0d68121023a03bc07f86f9029a0a241488775163205840a581d9030e271401a83d70721031643588431a1a19e46af8d691afe14840e88d6f1b0a0f1c005852b1c5e110c582823d084e13cc57f8ec313ea27ac5668131111e224424380c50c4211ac12c879f09c2240c24d83b30ff2048415283f684132bdc2c585b5160904c65668ac71e4a38bc5828ca108723a6457f8d5f10d604c443b887315fe013431083d90dba129c09180a1090e03ac0a6889711a104c612c84e1022608942ce84d91c8e0bb40cb85f9029a225c2818d9509a222b469183c50e9a1d1464688850e521fb427d85371ca636844298509063a39a471d853b0a1a14f41ee8e8d0a1e094c7528ea10a223aec75b85150f261e143b28278806708f410486a90d4e16bc0a3813100650e9e36687a308d503ce57f87eb01e62a5431686d5014225ec045858286f7119c04c820286f306140a542eb91ae09f4273837883071e143db8eb6822f16bc17f40f58dde053201dcaf900762c3407a86d915fd03d6244803b15a22c32079c62d11f2158a01dc23d007502561738f3c80770d0401d408d8db21f6a01dc49700762c1443881b515f100ee2de8aff040a2c1450a803b0c5e249c27486270c420ecc2528095160a249c27484a1044a229c4fa825906fa1b5c2aa877b096d00ee57b808d000200e401d8af9160a16f457f820513e627c4079859f09c20bb411587ab120503ce4f88827091100ee57b803b084e0c941918af903e600e40008b0515fe03cc31386210f9223fc5808563103a13842ce850309360174175877505220e9c28e8161115e052c23284611082040c0c181d90e2d03ce01d842709e62be401c8001160a16f457f84190116128c25384e1104e048c07580d504fa233c0508487029a0ed407980f50fe62c141028b5109122b444f589f5158e2b3422e8371116e234448f883b0cc103d607a8285060a1bb207ac8e710ea1bb2079c00102922bfc4138af904c9023657c8b0515fe))) (q (q (ReplayFast.packedGroup 6 0x1ac4bc8afb0f7a2c1c12285bc91c334841148235191a2be436d861491ab357c20048d1890204ba3b5c59b06a9068e0d1876a919f210c11448c9891a124c58b4017801e005c45d4245848a091c45d48c795ae1aa245fc295060d1ef63de897d07de2504650806a8f1f1ca429c8e53063a1e3a3dec7bd07de25e4650806a8f7b2be445f8d0f15f61b6c42186f70c2a323458384890f7923165588738918735dc6af8da10ed1111622286f2917f0d1c45f47bd8f7a08d245fc8bb108625e245dc9d70afa1daa459cd2b1259229e64686ee9143368449843ef8d563684379435f86be3cda0f5c86b03d5032e584833907de032a2fac0210046007423485f4913b2b444ae8448912326ac5e289a8911f2c0c3d1846a910b360c6cc448780922bfc413853f0c56121a171c23d05c521fe417887e8ce31b14338487d89d209c2438c54d0b7d164e1d488028a4b19ec2c9437b903214921a6ca0f13fd08061bd8af882f3040c0bc8172820309f41a6814c81f31fcc08080f90401001e10280068e730534308855f0e71196e58087a30ace196a342c9b9129626aa2d9cafd0c721eca2b9c7a30d09081e2d98b0c83e307c410344df89be15ca3ffc6910d1220822b9c57316090b8e12087fe816f0b8c05b448395f217ac49b848290cf18b433b4865903228340fa48579abe0ed2427ca8b163117762ee8af880132ab43d58a2d001112162428b0c90831284757483b945e22822f3c5e710671394138482390a22532218c8510862065a40aca2f13ed0ace49382b29007151c0494175942a05d216ac83b1072128a0efc96b03be0b542db467583e6081a284c06500c2019c558807a85571b544b082aa89eb1bbc6af84fb108619d43558aff0a1213d40dc8197000a06323cac79515fd1ffe4868b048aff2acc552857f1619102669b8d351b1636340dc874f08111fee31684a28fdf000c42947e99abe10b43f3c8431281000e0dc80028fb7227458143ed9e5e15b41f647d79d1a1bf449047d39606209c43247cf95662a944154575852a15d2001c43b032e2c04001885102951a8e57e85010d4609a23dbc87508162c223d7c54b097113564af84d482eb20643cc417395fa05cc59881748d6f2c0c3d186b68f332b5c0fa46b78d9a1ada3cbc6db080519c633888bf03191dae57f8d5f0ed51e0636d86d9050912164a984848eeb2a543a088f1139e061a3afc463000606da3a4c2590f2d121654184848e4b0e0405c464f8f6a188439281228aa72c34234833b0075032e25a864f0112032a262ce8d1d4e1544129856b098a154a38bc9211d1a131a309c7850b7716ec75c43c1961a184c1e045f5867602e60a583590be902ce05980b905691c4612183788e0b00cc57d46ff8a7e024a0abcafb01fa05e40ab44a590861292377c7110a0a2bea361c06500c617e457c45498b16152449385e50b5713a42df42138292140c2d541e183c234d40e8872d1a1e34345a68d3680972bdc025821281eb03d457d46bf8d7e1b0a0c8c7a303210ed61da8afe88bb013422e40ef81de2bea25bc4b7161113d611b84f4865b21c43d74237846e0cb2128c23704a10f1e02f83c6815f02bc57d46cf8d9e2bfa285c8830a151506055854087b72a541ed4297852e2bda376c34112c628bc42b421984322bf2074c0bb01d11b2e44e8b0283c7078c57c46a990ce2c0a353c6a716191a663548b0c8d071fa458446798ffe2c222d3c7a30b4d187e4e98b0289ab21cc47d448f90ea1bb2242cb0d091e2efc242431596020c5426a427389e609ca244c23f0c3d100e2448b0286a30d44201448190ee1202209c877082506de0db8eac8ceb19e44bc466b803a00640c644d18046007c0c6409b96061b6424440998132026c3af84d0852f17a414b4155944e0552330c57702ad054e0a98afa87eb1b6c2388a5908a90a0e14183f48c8b1b6c1418a5d08a518ce4598b02894b1c14252416991c224dc0b4462f868216f2302cafb142a13a4176459d829220bc3e4859c8bbf2bec50a85de8beb07fc1c741b79d5e0b2c0db4495892a0c94180455980ca0184517855888ef2be41d4814d0aba11da1dfcaf90a06167c1df40d981b224cc06b83588bbf188431745b996120c3c04282b48b2b20742d445578a8e12e20dac871036915564198b028a6f2c0c413848883eb07d44fd437786ee14ce5a3816c883310644bc450f8f32051a202c089080913ae4358b0289c72c0431986cd0b09131e753855104a615ac28d822310f61034262cf411e5e1d943c984ad93823af213cc27915fd09c62758271097e022418c82b4894b348457e8afb1a1a113448b433392c228bc19944a191c623ac58c431185062aa42294251865a1bca04ac7cf0622146404a825089233ae43c2448b828e0e360fc838c843b0fcc10e447d810a033a233ca8311061cd222fc1cd03c9117631f864486233c9478d8f2b0fce3d0c1884429814212b40a6403b80762c320facbc513f104a6094886103e910662908afd1a4634ac3e944019ad21c746c2865c85fb13cc49d82fc87df24a4582432d90861484695892d1ad60cb44278afe87db3d041bac40d06e90f5e2748a1f0ced028e494830f01450f4e2ab814c878f018427288ac876b10cc3fd43a79aee1caa1bcc8231e6d055e0ab8afa86eb147c33a887b10d608b2174cafb05d21f5c57d82e9098d) (ReplayFast.packedGroup 6 0x1c2c1ee4611830e2c6223fcea50ece0dd21f6cd7f0de5093628987bb1d7a093411883ec857b3c4c3dd85130f0a3af478c89488523258c148425b9606168c12a42379b422bf457d866f12fa21343f486f2823b0af43aa82b715ee022434a84c2823738bc20b853b07ba1312023c11d161101160228047071d01c60be805900e103b671c8856812328bc3218ab1123a24a40488237123a03b4048886b15a224a457c835504b6258c558864308fe2c343f9889102360d1430883330f6118461518137161111fe3088afe846f1a343088afe826f11a44574091959a24740768929158e190c51787a115f2159c28082370d3a24dc07580910d6611fc58c859b026e0d5441049298fe22be2076cb05103a247455886430f422b1c5668af90ace1fc42cf88810a060efc2ee8aff126e03b430887f306b6224248ec6cd15fd0d0e055834285f70c6417d40f7801e15f407b45938b262bda48bce3b082d1eee3dd85ba9227125c144490b91fa23b437e44fb89f6202c3be85268bff17fc58247dd8fba2c1a481c8f90841073e2c581ce84af029c12b48ff874a0c5468748c79a42231a47dc3dd11f3391c72747d1939a19ca378c84d0de21b8220ac3a51ad10f0e56883c2874b105449683a50fa2233a460c5771182052a478c1d903d307a457e46f39abe2bfc40686f3087635dc405434d90d6125c1a644b59372160c13e854b096923ae05780a10f5b05342c187ac91d33a942a88253095a3a8426387931e6e3ce42fe89c90f0a1d7c75b48e795f23284389824a91cb24b4276806a8bfb085c2fe42cf861e0b3a471c95b15ed0b3e18c82ce91b724d4487890a8c9b202c27684fa8c33287c32644b596122a5425a44ff91b6186427f443395f6287c219426f84de2bea470c7fb0e39061e0c388e911ca0532464c8cf101510ce270843280d701ac49683a50fa21782463c88d1a560e9418a8d0f0bc122ee0b28b088def1b844268d0f089a1bdc68641658fd62a544188164848b14a412248a78dde1fec295871d114d089e446822687bb39ac1ee440f9cd6103a210ce6b08411ee6734840e817f1ee405f48998f723952394c729017d215e3948e54878b365c1e246f39b2e1bca0f0c1e11ad9210e0f08d6e8017078400541d183a235b23fdc1d11add1bbe0e8800a885b1bbc21644fb8dde13ea370c6ef1ad5105642184148a43210c290406b80d610521f0cafd009a01540288a2f07c1193e370864e88db287c3fd423788da2be204cc23710ad025e04b80988e6f1cf439b447d802a11f203ec07d15ed08a61148b0c9007226458142138f92084a1dac2370769117602a845c8c5318a4584448780a6121a3dec8c716050ace1598b048f6f200c57b476395221d8a092c8830f6d042e092810a87f721dc1fd455f8f7a2c0a260c55f09810026566800889ab205c26a40e981d22c02098c8730261034602f80d0915b2c344ea82288d7f1afc33b442b927610ac48548418dae1b5441747fb8c5a160c3f58a9512f517164938afb0c0a13a42e2465d942a07d2269c267065510ce57d87fa8833368469181e1160235d4219884309a6106432e482392fa348c0f08841108625023f3cd2303c225f44118da109a624c43f38840848b14ac12248a79262134a122c24509a5197632e8930911b01ac29048419ade35ac437466b960235d421d8884886306e433586c508611fc62b38ab10fe10a9656b82a49047002c6b7852a8cbb35bc6c1865c8fb32c0c2aac7a30aa910ce6ba8b01001614b4295843b1ac235b219fc0c90b5d042e085833e817b10cc05e47cb8fb22bea382c7cb15ee162c57c437795fa0884088837687270fcc2d083e8807f00fc1c945bd8b7a1c121d3c82f0cb102f605e83a68fb71f6c57e47cb8f962c242478afe8fb728bc15647cb8f9602ac57c85a30ef62c1a094ca2d02511f2e4358aff0fb62be2245c98712f5055e57d846902ae049c372848a812b3c4c78c809f081a0b0c04a82228f77144c3dd47bd95a21b2a355cd2303c2002c4be8d6f0a56210c4a08d6b10de24c41198539084239a472987b90d561bca314ca950c511ec612c8344869721cc1a5472b90a61cac3fe88228b773a1428985ba88fb2bdc2d7847c8983152c39f88dd097101f658284e500fa13022c3cb010d9a1e8c2c346f78cde2bf231ec88d161917162a688ac8a6b255457f83b7104e09e2286c92f1c8e1432299cb030c6e12ea282cb0315a22be457f86ca88db11b4280869c894b2bec50f84e10945034603380d088ab0a8c43a845483d314cc0f4442f817e38bc39443ed8eca0fb21f7c41111910db63d88b04862b2bf4690844d116509162008930846b0c6430742298afa0a120adcb01062a1e940ad41f3894a13ea0bcc17915f9068e56b87ca82c7210475640c1861e0a2205fc5351c8e394a00bcaff194201ac4bc83ef0dee250457c8d0f0db6005c58088c30ffa214430a894d114d005e650806b12f20fbc4a0865f160e32840358d0f12f20fbc4a08afb0f7a2c0c00b86f7048a18f46468235045234842828cb3196a2be405585a30b36167c2e2848911760a0411c8b0503460c3c05f80c11612058c10788b48347183c24c83550891058e3be8afb03e6036c2bb80fd01ca054c0b1836d1b4210bc0d186f28c7b2be43d38554806b18f401a4245994201ac4bc83ef1282343c47084971942)) (q (ReplayFast.packedGroup 6 0xb2642683c483771b5444d40ad806e2c1c0dd803315f602b436c8b0d049b08f424b862e837702b43668b09006e1b645868607160104ee09d83f0828335fc2184037815a1b34580803700ba088434786d70eb62c1458388fb12a900de05687590dae1b545828037025e01a440d85cb15f100de0568da1194222343478d231a56239436688e11262391c582875b0daa1b5c41781f5142a343c2f08b01074e19bc11b87710db22c3450681091e2628441c588a7085e3d247bb87590db62c24742829508d20c741ee8037015a3684650888d0d1e348c69588e50d9a23844988e47160a1d6c36a86d7105e07d450a8d0f0bc22c046bb83a70cde08dc3b88e8507ba229c217831d0db22c345848295141a04247898a11140e3c947a48f770eb2088402e8425028207a40818af90f3e172c0b185451c5e38e47278379049a209c37f81bb000216bc74c84348377223469588e50d9a23844988e470ee23a141ee88a7085e0c7436c8b0d16120a5458081090cde3c947a48f771aee1b54413895b0dfe000418782890b5e0b4a01bc44712c60d5422b80691c5e3a645598e391d4a393c2a88af90f561e7c2e585d70baa13f41bc824d097e16fc0b380fd006e0c3c2a381bb029a0d8c16482050fe61b9c47a424d829e01a427e824c86f33c9448d892310723b0c1bc8e5d0e2d093636c8b0d161211a414a8e851c8e3c947bb86cd1aee2c0436d84bf0b7e0c3c04485470df60ad41978d5f1b1a07e440581470b5e214c05286231d321f747468ea504990e9e056875b0dae2bec1d38355178a01cc4fd8a1516090e9e57d80ad0eb61b5c36a83a716091ba625a897a808301041c741a7834e1ba43a446bd9612249c10288310d791ede74285c08ebb09643ef84b68cf7248420742f7898e0bdc4744047961221d4023439d847a16f2056c9511b422b5c761875d158e2b3443589491eee2c347238b07160a3a64650868f1a46223469588e50442017457c879f0b961e8c5808d7711c2229c498842f0cf619bc47d80ad0d1e2be43d18b01160e3a645828e47129225444358ad7159a2b1c3ae879f0b963684650888d1a4634ac47288e11262229c217867b161a0a541ce84890ef6029c48a439d80ba08843478af90f462c045838e99160a391c4a4895110d62b5c5668ac70eba1e7c2e58da1194222346918d2b11ca238449888a7085e19ec47d866f1aee1c4c7618c8b0f6e024c125854d109a3a146bf831d0de61dc41ee8ea5073a1eec34d8f488f77322c12586f31c8e024c2a68e8512621dc41ee842f063a3a942a887b71d0a322c58682951eee391c5838469115e0da443e8d0f00fe38bc71d8623082e3a342568ea10f2608ec21e87851d6e25943dd439d8aa21c4c6918c8b049619bc4468d2b11ca21346bf86f31d0a2c3414a8b071c8e3c4c303852504a63d241ce8793095a393c71c8e2e815b2c24741854d124e10e43d88165063a16ac29e8f131a1e094c2f0884d1afe1bcc3b883dd1d4a3aec3c98765015a3d2411e862e815b2c240b284391e4a12cc1ff80ad079a38ba4b2c2cb0dfa23f233dcec31eee2c3457d8605116213a450a8f1310360ecc4978b091d0a1aec33d82950c0e11a418e8f49115e14f419d83470692094c79284b30eca1e4c75d8ea512ce13a440d8e850f6e17fc4b249678b5e1dea4b2c5c11c5e20da1cecf771e261d942598f25083e0c1c1ce81e8886b391c5838e2f1c72393c11f82390afa256c761888d1a562394421866f0bc2213443789310ee2247474283dd1e261bfc08488e90cae3a3405287dd12410b4e4ad888d1a562394421866f0bc2213443789311c8e1dc448e8e8507ba2c243898b67086a042458484691e26223469588e5108619bc2f0884d10de24c47238771160e3a141ee8b671d320b941698ec311d23a34311807f12ca322a21ac4350dfd256e48d89588dff3c4c48e8e850e26322c37f87b700fe20bc29286231d1a256c263496589122594015808703f20ae42be81470052079a4b2ce470fba24847278e391c5d256e761891b0855256640c842a922b2c34234891492ab2bec2ef8a15105e07d24a8c40315f1253e05584ba92932b4431b84ba928b00b415c4941829e158c57c43c59aee35fc42b83c48d771aec231450b9506142a49ac77107b910c640684310de524ce71c8870879b3c947418f131d3220dc2e08ea51d761a343c989210eca393c2598e391e6e3ce440683cd138e000a497c07900ea0eca1f6c84d07d924ae426834e8d771aec0b1492995061cca48ec413025d13161ec814c823738bc7238b071abe3a1440583c5085e20dc18e86f31c720f74727811b098a214c49086b5000523ee087841f03d122c657d862d05612246563898a87870f0c5864871913223ea40dc92710e1149679b8f3911620cbc4e285248cf73cdc79c88b11036271433d47d190161f42425cd771afe2c0442583c50862215e6af880a898b3a14262481b86f20cbc2a386010b551ec603b807510e111fe2b585c108fd13de31683d6816f02dc27b439f92a21e421cdc39b073e07a23b3cf770e0a3dd237cc6e510011176310845c8de3348457e88c704961bc2359caf719161c4c11346959b1a1be457f45a59d3210e47508ebb1d6e1692346cb091d0610e4746881a849b23f41264607892e1a6a256cebb095a0b2c3eb424384860cbc303837887bb) (ReplayFast.packedGroup 6 0xedc2a181e511b2092205dc33b01d2056c42d8a950d9a2834188828502ce06040b3833b01d2056c14283c1070a216c08580bb160d060657d862d0c3209e449783e7085204640868b0701472bdc36685410fd628340c0860f046a028c257879104821c8c14dc83d084d02ee57b8351091216bc0a3815d0302183c11a81d301471fac54a8a0d105e0db40348259014602ec1ed4181836a2be20b3c0e915ee2c1c0ad897103020f041c2816706a2255c08584890b5e051c11a815d076e20bc034836c83032bec252853482b72b444a986d281d30cec3668af716120a5442d830f15a2142c49f860f160d02ee05d89d113961cf43f58a950d9a03a43cd87a507ee0ce40c0815a84ff0fdc1b641e58a8621dc38d4167836a2be20b2c1650b162be20b2c1650106123c0b386db0d9a1b5436b8b01160a249c09787b1029e249c23d854d0676216c41589d5060a099c302827e82cf02b4235416582ca162c57c416582ca02b458086cd08d505965848295010611ec0b286d9060d059614a808308f60594382830682cb02b4235412992663a9475d87930bfa1d943c28f2f1d6e15c475083751d1a3d04490828d0669020e041858b15f1031e4fe8129095d020e04180ad16021b342354083815a0b5c58380c7010600cc57d848f049a2c32063c083160a22447a48b07124e1ec479280ad00ba3a6426a848f161a3ddc1d3829b0cde0ac4244846b05321b5436b8827105e01a4115837910362b3457c83a1042617342f685e50b8e348c650888d021212fc0c58d2b0f9e20ac49687c708ea11e43f9814d02ce031c05385af12ea195c19e86f90d7a083a063cec31b4210e47238b070ef6183c7418165018e0c247898e2f02fe0f143bc87dd0f1207640e0c1c103c90ac60568083160a1354364846a853702b404183a7160a249c3d8854d15f6181415885ab04fa11ac3818af90b8a17342e3885f0fe60a6c3e788ca85bb0c74479824e859f0d3c37942b9923608d2127cf250bfe1d2c3e14181958e1d8a048c0910891020e041858b15f1020e056808310d608aa0b8c50d1d19047669588e48107020c2c886d7015a11aa070cb011562038208dc69105b20f92041c0830302020c08d836506d2391c58386811d863a647428b09160a02b414a8341068e0d247a489671162322c33785210dde093c36686d90daa20bc57c890d0e26162c5178ca11a461acc125892d088e210c38e852b046610bc18e8da105720d046d08e85121a28bc6918b09068e2c1c1a489670d6624b442186cd0e3a322c29086ef0a5608cc217831d144e002438986d91eee35dc14a86db0f9e3d241b2836912c6391c7618063137238bc167858b110e13a427b887d158e047435c80d502e20d4a167cd0f013238e44998e4f1d4a12b42a88793047610f43c2807f0a1a3a344e189650b750ae61f685930ee20f742ff8e2f1d4a38e42a88e4f12423a344e186fb08c5093e05686e683032c3436c8a83154a21b20b8c4a10a5d0516568887e82372c24047868e81272b44242408f8db61b6442d40838106162c57c40838d1e1b54582882f1e261a04049866f0db62c2436c8b0d052a216c1a4834706263d242348f770d9a35dc7618e991d0a2c147928b071c8e2be4389800912ce322c2908ca10dde1acc49687fb11c214ac1678b090db61b64586885b068e0d245838af912ce322c38983131d863a645828f2500be018c325846700be018c197864b02ce019c36d8b090db20c4c586829510b60d243668b01068e2be400487131c8e19bc415847508f2258c7a484691eee35dc7618e991d0a2c147928a1509d2196431386ed13fa2b1c6d086771a4610940c086b90d76002c0b8852d13b60514093813f1c5e0b7c08d8ca1111a34ac49683c5051a1de43ee808f0106093c16e846f0572076458b802d0ce1046e6bb8ec3161203046458ca10a42089c12588e50a8e23846bf811a88cf0cbc6878e2f0d9a35dc39686ef0a5a0e9447084431e921b647bb8e851942119c370842f1afe0c7435a8da110190b3e71784430b2617fc1678c8b0a421bbc3fd852b11c2110c4b18f49161211a414a8e850cb21bb45638da11a4624c4125842f07da0c7435a835f048621f2167c5391a1e0c7442384670dc220dc6bf85c11d4a154412986e900c201dc272827106be368408d40938d1e1b5458286db16121b64189882f161a0a5442d8349068e258c7a48f770d9a35dc78986811d863a647428f2515f634341588605142a1964376872d0e021a544978acd158e368469186ef1abe2c1c72384631a5614b40f08885126208cc217831d0a7a094c37f84e90e2e2d7c57c82cf0ca2024c34f85eb10b91c5e060809315f217ac2f4885c8dff3ce425987650f263aec75280d3106e38ba2c9c0650b251ad67238b071d0a38e44998e4f1d4a12b42a889008ce300bc0f240d38b820f7406986b5101a19c440346fb80ee20ca374cf2508c60cbc46646e78c6e11aa347c0ad11be11aa340c0ad0b2e2b5c115462f95ae21922eacd2b125a0f122e5cda1078905c602e8681030205c22dfc6d916190fb66bb83ec8a8f1b84276884c897f12244ea4467994201ac57c8713108e111e44688e1059219bc57d8d0d0dc2212a21ac7e30dd10fc66d083c591c2229c498878e874f1b6c23543798b2e2b5c11543638db22b5423342d38d02129a04ecaad0139))))) (q (q (q (ReplayFast.packedGroup 6 0x2bec50780930c5a022c051848f152a09bc26a84a50fd611b430c882711ba152c08f89b50e4203ac1fb85fb0c52102c05dc0a9040d02de0578afb141e024c05b849915f20c4458240b781262c2414a830f160e183c05380a90156056c28e8915160102be0578497012502be0578341012502be05780bb160d02be57d80af00662c1a057c09316122bec05b8137080a0d8c187829508d20ad40fc838901ee259c58340a181160284057814c816f02dc24b8092816f02dc583803301762bea14cc8dd0a9619e43148879046902de5808b09160e2be43d180b70b460a6205bc093061e1e8c11e82950c360c040558555016e086a024c16500910d761ae83b901b50c861908e38874f2be42d181e28177093404940378b2a00dc05d43a19a4613bc03f8d8b1b1a034447e874f0bfd0dee02c88fb044208aa196c41303ca0cb21bcc58b06ce256a1bbcb0d019215f42a942438e221804121436d9cba1dcc41f89fc826f2c3414a813686cf2b5c2cb8595006e08aa1b2c08b11d50d8626d821286bb036c1de80e286a7002c2958d5f03c10ce604185a8866f249424e43219abe1da2138c6cd0f4612f20a0caf71e6e090c1ae827080d3148469580690496151c0a04113960a285426c81128623100c42081f484b72b5c12d430795ae219216bcaf70b16018c2c942d39a46343c467823685630a2c460429b86ce0d84330427f845e1932085c94b0236042c2ff424991f2103a104c04d009e0b82101c44904aa101c3b540e581ca01fa0f2c6d50f7906be3e4888e82a3257c0ed4145839a054203bcd7f0dc201dc42640e58232048c1ca409981ca0262068cd8d01a2362a091c02300421f7208dc05700be17fa08cc06500ce17fa00cc01900361f72072c6c509e902d605a80e4821b2c2413e81e4816f0124049cb0d0db2024a051cafb0c5a2a5404586db11d501a62b283a4809738bc2c08417081d012658380b70e6201a402486db15ee2be4025819f0f2e157c56b80a315f6283c316808b152a14d447540a396121dec14a80a91229012e57c8b0715ee02dc57d873100d2283c31684a70116012436d8b01054a056c3bd8b09152a012c20983b70c32039c13e8b09152a18b420983b70c322c0409186cf021a046408d887904b2193c051411b876e0824327834480972bec507862d0116012a05bcb07049a012408d819d033e2c1c57b8489050202dc58489150a0902de57b8b070092046c0cf819d035e195c2448281084e13cc2be80011d32328457c8ec31c8e3d242908d5f03a236845a8866f00ba123c21c81451eee348c695892d08020914498842f122a25d42d68e8306a207b41078e2f063a22d441b853d016e0f7471c80f19d4a03c40d9ce8d0b4a1a320d7cb0515ae21920a2c2d90a06158a08dc11b16022c1c57b814516121dec0ad414596022be43d18587160a074c02486db001209e42098ab10ace247407084cb105e25a43ba858500d2218c39d827e82372c1c1268b0515ae046c57c8b010b46252c40c87a3141a074c1bd856902aa28b42b3842b121e138a08dc9190ec5042e2c183da81d31fec46a88a0816f368464685211a5624b457b88c307da023642887fd129a092a03cc7931eee1582025cafb0c5a283c169804b0e6101de268894c80eb32344678af710161caa025c069016e012a024c049160901ce56a86ca809306bc7618145011a03a47238b07141a3d246468af70872123c024805f00ae01dc03c80750bfe32d469b886715f6343c24483a515f232842808279045e348c0e982071aee111c7418e991b420264355807f0ee214f431183dd13bd012657c8af7011a03a458381af028a123c0d9814f040e252c506807313f22b1c026804907ca289c5168425086619bc08d8d231e92017414d810913aa1f3c4158da1021632847418c8d0a4234ac49688a711c224c4217831d1aee28b421c8ec3152a391c583894b15ee3a6429e8249129632d436185cd0b8e080c3e383db0cc5092612583ed0ee20f744e18e8d0c4601fc687862d08da18642a588dd0aba261431488cb0642092214dcb010b0e1b3455887a30ace196c4b484e310c2132a13cc4fd123909262798650840f0cf4053877a83672be426a88270fd62a544a58a0d123a189425483d912f6261c4c4898d04fa1eb41a282e30aba21e414d41af81d22b5c4324145961203a45838af7035e2bdc0d98b0901d22c1c3bd80a7061e0a54244894b00ba051419e81090dca1b645418ad10cae051c32884490e6a15ec445887f04da18942548377127106be57d81750ef60a5405580a90a3a06ba0adc6cd0a81051658081d3067a0514024815a836703a431741af9612216c234833d06d216e20c0c7450f5d03a60748b070066093457d41679b4224c20adc6cd15a2074c494410b835e06cc0f440e996122be42af8312817701bc3b6408d95ee283405d8b0108f603a454a87eb12960cec182857502162c040468b0682172bec3168619125e12d2046c10b067612241038ad1011903a605d8b0108f62c2419d85748177283457b86cd067603a454a87eb02b6216c05d82a1054619e40c0833b01d2056c42d8a95141a25c40b380bb15ee042c1408489160d059e497816683030604085828109122c1a0c0cafb0c5a18644978541094e12943bf80e711b2043425b81e5066e0824279815f089e195c5834167894a) (q (ReplayFast.packedGroup 6 0x2be4247810b160e107c23d833b050a22bc3078235033a067c1848657084e0c940508489037e22b2050c33b0f022004247813703662c1c019841f142a104c26a800901de03d4050833b091e22bc23284730f022c1c20f8413021e0ebc1d8837103b20d44114814f00b60d5448e862108ba1f2c0c4816c814322dc3fc820d0452053c1aa891d0dba18843da879506560284251898f1342225c24f882913f907164d189a5068906fe106869706e20eb20d9ca15158e0cda0d7c6cd031e06ba0bfc17f03b2117a0d2cd0f0749054639681d10dde10ec6d0841503f5042e58086cd15f2028c2a08b010d9a0994085849904122474582410b96022c1c36685670f46161455882650012104c58284d5123a20bc3e4888112d21cdc3f987e510f222d411a89370d8e138c063cac7015f284424e40a3960a069436a86d7105e1b647bb86db018e028c57c8009160e2c24057810b15f6093468783111422281c0d98d2302a220520d9ce85009212247178b091b421cb437782950212328403587fb0a560b7c38e89310e520c746bb80b91e4a3a641268f490cde3b0c2f083ed126638e40ad8e8d0b0204c42c583390a6e08ac000879f1c8e051c2d78e4f014a02140f389210e2a0c7c3f686fd09421d342f28556834b02bc57c840282b73c4c17b41319abe01d2063c0af15f2031a082c155083903860ff829a818f1b3420140b9809204241268489031611a414a830f0676107c0648377067e15f44b381470db21c1424980a503ce080c1bd80b906b21c9408281c5037e22dc1fe81a5162e0e6c191826b05fd028e0248b07161202bc57c810b15f638bc1268f491a1e1cb43378da11d0a3b0c7898b011aea06f40638e8516122c1c6d08049015e2be40858d0f0e5a2c0404587fb0cd624c40de841915f619bc69188cf109a190405f831d0d9a1e8c2b385850e86075464680e1087635d41268f491d863c4c2fa81050146036c3af88711c5e328428385450b02094c7468ea71abe13bc15e8767111d031e0638b010d9a1d9c44740c78876022c69184191e4a1fec467866b109a24c43208729126638e418e80c71d1a160457d866f10a6357c40540c7898e3cdc79c83cf018d042e50a810b16021b2c303831082171b3449f86b70ef501060208760818f3a6447440b58aaa2c042c580eb057600ea057c5d916120a54036877b160d01b656885d9014e02a40ad89151601012602480b500da2b5c1968af880db01b458240938f4e0eaa036c0af012601b406380b5091e012450688bb160e0a542448af9062217643bd80a71229031e05a80491602074c2408b05141a20bc26f88d0816b2c1405780b515f2283418840b580da2c1c244809316120a5418785d915a22b5c30780a702b624545804049815e02d40638049160a2a544a58a0d09aa1fac40e882702620144312839f09162112024c0af018e01b45838489016a024c6d08c8d0cde17645638acd15ae2784024810b160904ee113892c82170904049848f1eee2a544a58f4909aa1fac40e8e47104e04c40af82d90c4a0f640e9839f0502348c4bd8989131a109c4db89b3136a263c27987c7021602ac57c82010aba1e7c2e487ad061607bc258410b8a4234ac49687fb0e3a24c41a98e991d8610e43bd8e830532042c7178af919420b7c2fc853904960c741f6853d1c7224cc7278ea5124206ca098c56315f1031e0638a0d1609031e58280af018e2be418840f1945e27fa063c09316120a54187806d160e122405a80c70bb22b443e280a7122902d605780b515ae03c458240b5815e252c05a89f9141a2c12078c94b141a27e205acb0504de3a0c05780930bb20124761806d160e122405a848f1eee10e40638da1191a14843378f49104a348c695892d0ff604c40538b3701562be465084bf02121b942d786510cae3a646af88af09e609142008d69070a078c498835103da35dc2178d7f063a023429e8e2f1c7224cc0784131815e2b3456385d9040e024c036829915f204c425f823482631fac5068131152a252c2ed84af0b060f6c4bd814d07d6189443083d50f921c04386846b0f3e04ec308426f812617640368b07091202d424780c7052a1dec0538914816b02bc05a83071609047e6878d5f00e902d608f8b048167029c2448b09052a0c3c08484690dca16bc32b81f103f202cc01582b50aee02d208fc0af1296047c50689f8823f047c0538b0700da024c0638b0909120a542ec8ad11229047e58280af01262c24583877b1296126450689f8818f2c040e9811f15f2104c063882f1609031e58086cd0ace1e8c2c280af0012081c4a58b05141a1fac4fc8ac7160a1d0439d83f7018d047e57c811f160a2c040e986cd102e06ba08fcb0515f202bc0498b09023e12644a58a0d13f1047e08f809300922c045838295061e1dec17e83a6840f252c5028a2713f9047e580815a81ef2b5c19640eb95a2026a046c80d011a1bca05bc31d0a89028e3378e3b10ae214a045cd0f074901b60578afb141e252c0368ad70f3215a4484881f0c6501b6057894b15f61cc4507826f0c5a022c04980b7152a028c24c834d03ea01b457c8977104e1f8c4bd80e7130609f41a540a3816e02bc5838afb0e62283c0518acd01d62c12051c1f500da252c57d8a0f012618b404580a3091e2a5405d83650daa209c12c8434817702ec3bd40eb9296) (ReplayFast.packedGroup 6 0x3ce41b685ca814320043ca40999a1a2c1c012842719421b0c0518af90a9232342ae88dd02c20c942798a1509aa00cc7a48e990076123c0858413009224742ce882f029e13841df805d1c8e0ecc6918e2f093602644b18349068e27f42be8289084a20ac3e7831708ea232c05a81ac81331cb4377806b0ff614ac370886f088608bc0b08f251eee10e47618f13026e200474180a11aee212c04c8729126a38e418e85451d4a393c129868d120a054c49040b9817201340af86d512c20f640c7845d0dba17fc4708d23065e178471784431c8e14e405d834712ce3a0c6d083c4817717fc7bb8ec31e2604dc741831d1abe14f46b482531096173c37440b99a1a109c650806b09e61cb450a84d51d32104c48e859d105e138413c82ed029a1fcc45a80b906920d1c144831901e902e626a84130b3a09e4197848f026e3a0c09040258146135458380331e923a6401d848f1eee042c57c84391d860124789824104722d7c11f865d1c5e15f405d8e83004a258c1a486ed0dca16bc14086511a46391c05281eb062e0c2405c866f1b4206bc1a982df01de38bc691835305be35dc024848f105611d43378a15006609044fe84251d063d2474c8f251eee10e478985211a5624b4421871d02ce1ca441b831d01a61ed408889871e720f1472d877904ba23c2069cd230a4234ac3e780a51c5e285448e822500ae01940cb88dd1d0600cc7a48e991e4a123c7bb843900923c4c6af816d01a622547528345120a261479c40ef8e961bf429c8185063a0f6429e8253049e20dc4988d5f03c210044968d2b1942223205ccb0716be08fc024802506920a0405180330482197411c85af03d6042c2be86e5014a391c3768d23091e02ec7418e2f1e923a6401d8f7715f210e47618f131a1a03cc0898af9014623740858b07047208fc2be802506920a043e7855d142a00cc120896313fa02e43da899f119624dc31086d50a96123c415847516be194418b84f10012043c07784ce822703d41ec818f029a0d4c00283a5119e0634421871d0592110c394883705b903d650a84d5123a1f2427082ed022503be3a283d081732be405188dd02162c1c11c823f0afa123c0128349050220ac23c847516be194418b87cf0066090432e85af03d628544b189fd084a1b9405286ed09aa104c48e859d09c2089402e83b3093602e43fc8345112a043a012cb070092028c247810b047208fc2be80bb1d0638bc01984d51e923a6401d8f251eee2be420984391d863c4c077866f021227546d081af0b5e195c4008d77014a05b43a586fd030a1b54012845d1a46391c6508521023a0f12077cb070092028c247810b047208fc2be80bb1d0638bc12081b3142a13540198f491d3200ec7928f7715f2002420984391d863c4c686872d01e603bc43c828102be24742ce87c909c2391c25182ed01ea0e946d081af0312157434182a90e06175c23541898bfe0cbc1e240ef8146090458380f31a1a1cb4377848f0092042c11c823f0afa135c05d8e831c5e00cc50a84d51e923a6401d8f7708723b0c7898801115e11946af80ef03a214ac08785ff074a10042218e470a720c7429e82530dd23a942e088371b4224c20c2c4d51e4a123c7bb8413087224742ce85031c8e348c29085d482db357c294866f1d0613540198f491d323c942478f77082610e40248f1300ae01942a581970f2a391c296891d0b3a148416f850303a2348c4428d2b02ce24b439488371ad20c740698d7f0a7a3a941298905079a054e00c8906824317fc717848f1eee10e47618e4707e1043e05181b315f2002450a84d501de03d412084130a9615740878795126e24742ce84e10b9a0ecc24d845b09720484175410f9a1a1cb43778d5f03a214ac0858049160e08e411f857d0146123c41584790f9e02ec7418e2f16be090450a84d500663d2474c803b1e4a3ddc57c841308723b0c78981610a9615743ca87c71c8e24742ce87f9074a138402e8503080235a41d9849b1a46110c46780a110961ca441b831d0172109406189fd1cb625fc06c40f3942a178a06cc5c11e72201205cc275016b03cc1478103030a075c0b640a18d9a10fa038ca15062100ee5828e990216028457d810901b2126424b8b67092601c457d8af90216028c58380b91d06107c6d0848f0092357c687872d03a206942008931048a3d240c5866f08f60cec7bb84391d863c4c11c820d0d2e19d471783ad0e520dc41ae831d007602d429e86db002e323412982031c72348c44c8ca1017a1c1a038c5af09322bec57c810b0146125c58380b90912107c247804909262d9c084818b08f60cec761857d028e115c0528e2f00e222dc26a8b0704163c4c21c8e831abe343c39681d11b420694122840112621ca418e853d04a63d2457d866f091e3ddc20186d50d9a076c3e48d771a460dec65085e105a6071c4058e3910a6226438340d98216028457d847b0676028c2478b07083e12fc24488af045208e40df407195f60dac1b9835901b2010c0388153051614c2050c0a315f2285458380330142126418840a181462be4247810b160e107c23d833b01420cec247813703662c1c0198a1509aa11ec0048879053e12fc07780f5038a043c0a7859f103a22042be82670d0601ec4ca899d13f9043e20983550f6a2472050c285115e02840ce819f0cae06fc2d740a18146))) (q (q (ReplayFast.packedGroup 6 0x20dc453842f102600cc40e85368067368424b849900e2343c39681a511c224c441b8d7715f619bc7a48f251d8600cc646822f1abe0fb44058e3910a6160447e804b1d1e056a03dc0251b422be424b849900e2343c39681a50146135404c88e112621bbc3fd852b02162c1c57d8489009204243378f4916ce00ec792848f1eee002421c8ec31e26090411c82db05de195c0fa8e2f0afa02945088a0705be391c01980a11b421cb437787fb0a560b7c21c8ec300923c4c02b806511ba152c2ae819700f61b3404682f280f735dc47089310e5220dc0368e83063a14f4129807b1cb639744348839106a0f54546809281431d2c37e8539106e204c29e82530ad60dd47a08f2f0eca1e4c75d8ea50f7224847278ca11c720fb42f08d23145e1dbc0ed40998d9a25da049c3d10d16060203dc5c11d4a3aec3c985fd0f0a3adc7508e8d12420c84727406d8e5a238449888370dde1fec29582df0e5235dc02b8065032e157446e86c3191a04243378ec308fa32842f9822f08b61ebc1f687451c721fb472789031abe248413f87b910a618d40ad40338b160ce43e94025960a0124085802515f62c1c687803b0146123c049806d0092042c051848f004a2bec0848b07091212fc04980a11d0600cc717824d1e92343c01d8f251eee10e47618f130132029c0cf80a50e961bf403d40998092009457d810b160e12fc21384f315f2028c45a87f30ff215546468e47087636847178d0f0e5a1bbc650806b0ff614ac16f848f021212240508e83049a3d2474c803b1e4a3ddc21c8ec31e261b940a38d5f115e19d40f684011ad20e541b88931085a3cdc394880d02a20c7408d809880db3c4c7618e990872042424484bf01423a0c6d08e2f0e5a1bbc2138ca100d61fec29582df11c224c4394831d0a7a094c6bb8323064a09347a4818b1eee357c6b48d7f1c8e0f343bc811b038601b2049c0330092042c0128afb160e38bc1268f49097e12246d08d0f0e5a042474c803b1e4a028c2478f7708723b0c78982390cae259c2d7857d014a3a0c3a586fd00f6391c1d283c480f73a647238d5f02a100ce024810b004a2bec5838e2f049a3d2425f84891a1e1cb43778da1021219bc01d80a3091e3ddc57c84391d86018c02b8065032e00cc57c80a30216009457d8b071c5e09347a48da10212343c01d848f1eee10e4761823912ce391c049808d074a1cb4377806500ae065c6bb852d05be3a0c024807a8127391c741806500ae065c26a872d0dde36842478f77087201243e483a50ff614ac16f80930d9a223a049cd7700f500ce21384f3194200cc03587fb0a5621bc16f89310e5202d4032805700c6104c26a80090d9a1e8c55884c10e7e1ce404688b50bde17c441782e1133e26344cb8ac713fa281c049868a816b35dc6bf880d1c72226448180a11c8e0262050c2571229024e1e88186811b1b543d1873f117901ee47089310e520c7403d8d5f1ad101ee6bf806d901a0262012c025160900ce2fc8ca100d6213437085e1191a348c2c58165012500960518b0700663d2474c803b1e4a123c7bb8af90012042c20984391d86012478984d5142a06cc012807b0cde12244ea8da100e206bc21384f3194222340368e83011a0124583810b00f612244ea8af9014600cc038806d1d06328444684d5035e35dc6d0866f1e9200ec2478f77082610e476180570d8615246468227125a23844538931016a042c03d8da1160e0094244804913aa109c650888d15f2028c26a81af0cde1b0c2a48c8d044e24b44708931114e015c2ae803300e201b474184f31aee3d2401d848f1eee10e476183bf014102d61aa891d104e1174050408d811a1b54310896107b211742ff8d231c8e34ac4968e2f078a3cdc79c832f138a139c35f408d8092042c24489d515f2028c019807100da3a0c44684d5035e35dc6d0866f1e9200ec792848f1eee104c21c8ec31e2624742ce882f067209e42818e47191a0cbc6918d2b125a23844538931085e0c7429e825309661d943c98ebb1d4a24d40468d7f1abe35a2050ce47085e348c18e824b00d221347178d7f013101b6036877a81333c4c74c853d04a63c9474183cd126a006475283ff120901ee0128a150146135458380331e923a6401d8f25091e3ddc0858af9082610e476180491e2634343968099052a21e414f8e8300f606cc50a800900c6015c46e854b0aba1a0c1548a8d09e624dc050815f0c4225842d784a3089e12dc41684f10d16234c58c40a18aba152c46e8a1509aa104c48e859d09c21734251870f097101ee03d804d07b2063c36e85ff065e391c1d28e2f0b9501ee7418d0d0e5a06cc50a84d500663d2474c8f25091e3ddc004841308723c4c48e859d09c209e42818e4705da0534197807b1a4617fc1d287e50a122a7442188cf096e238448f8d5f1b421e0c6b4834f048a24c42188539126a0c7440240999a1a1cb437780250146285426a8b0700663d2474c803b1e4a123c7bb8af90216104c21c8ec300923c4c650806b0ff614ac05c8d0d0e5a1bbc5838025084e328403587fb0a5613cc50a80a300663d2474c803b1e4a123c7bb810b15f210e476180491e261b0c2a5855d0a923234370822f10de02640af862112c2063c3da84a3109608cc717872901420d1c4b38e471d0620dc18e80b51e92267c4c6836d01b102d63e389891336) (ReplayFast.packedGroup 6 0x4f40388afb1c5e343c3968ca100d61fec075801f1b420b7c3378af90066348c2f0884d10de24c4394831d16123a6418784690b462b5c5828819052a01040048f491e26064411581f51aee0fb43cf838b1422281c71c893302c603cc318823100361f740a58059008a029c042819f0e2a079c2508403063e1b6436a808f08ae0de417882e5156600ec424802704f50116024801500e22bec5848b07160a206456b81f50716357c57c813d003e00cc2d180a11e4a0164234829500823d2400484891a1e348c2f081911aee08ac3cf8a11140e38bc035866f1b420fb471c81631d323a1439687fb109a21bc49889330c623c4c07582df0e520c7407982310036036c0848657028e04d40fc8755008a025436a808f06f20bd417280cd101e037406f83ef04ed02567898e2f0e5a01ac3fd80eb05be19bc69185e1109a21bc4988729063a2b5c2d1819107da24cc079881903ea2844503800904561e7c0b18631046238e46bb8f490d52323403a85811c8e3a341d08ea10a221efc08b88591e3215bc04f8095081a05bc16187470446236c44180b8820b041457c8015003e01c457d8033160e168c56b8179044208aa082c0db0cda052c5958271039a028410c8d5f046e35dc79284250846104471c89330ede03cc1bc8c8d023e16047468ea101ea08c40a08335038615ac0fe85110e5e21647a0840d0586088c05c88830db22a944ae8a7711b615e4082414182960164158401b82c63a6457d8da1021219bc7428b0901fa21440ab80a7010a067c38a8d5f03ce1284405831f0652214c441858102b2006a09ecb0d0db20c9a00fcb0115f2005456b813c80373c4c00d801f0702241c0a04041961207fc02040cf819e2c2209ec0150b460642067c087128a033a09ac9db027a04d41c64071802a05440388af882cf13b445941039e263a8407a87930206216478c856f0f0e034c757822d11da02e43a581ca82cb02e41114161817208b20adcea102361ea209dc06b09da04ea0a9c9331c7203cc72782530ad6034c11680b9081a3d0442c87930c6203bc7578ea111da1f5a0a8cb09002a2be40a8802f054a2c020a8c01502ea2c1203cc53d0c62094c03c41419e4a042c30b41039e26040c04f840d017208b416181298ade042c1738f2482433c6408141179d6e07da089c5171e7d043e10b856c82171d942b641038eca3cc207acea71d7903ce752854e81df3a9475e40eb8dde14aa005c00b0a5503667ba851e81af3dd443d40d39eee146a05dcf770a3d02e67bb887a816b0d7c0a040af8a4a2bda051c299161102861bd8afc813316344ad409391ae13fa009c01304ad01ee0758b0280e722fc586407180e62c0a036c3410521012e47d8afc8077004c23e403384b62c0a017c607161900b60e78b02804b10b41d286e0802b005458686d915a22be42014015960a3a6400a8af9004a125c24c80711a1e1cb40d28da10146026445388e1126210bc7238d771d323d2401d8f25091e3ddc21c8ec300923c4c02b8065032e38bc41b802d1d32012c71780a715f2157405188dd004a126424b810b160e01c457d84891c8e01ec04c8049021206946878da11e9200ec792848f1eee0024187843709e60aa4449808d015e01b2016ce83063a14f4129802d00320ffc2b583751e823cbc3b287931d763a941ee880d1afe357c6b4402d9eee17047528ebb0f2617f43c28eb71d423a344908e4f1c7220346bf8d5f1ad100560248f131d86028c21c8af9004a125c24c80711a1e1cb40d28da10132229c470893102162c1c57d842f002a3a0c18e853d04a6391c6bb8f490926123401d8f25091e3ddc7178837005a06e46af8d691afe203471c8e4f025205ec0e681d701ae0702016cf130e961bf423f401595f2009424b849900e2343c39681a51b42028c2098099114e2384498810b160e2bec2178e4700f60124084866f1e922d9c01d8f25091e3ddc21c8ec31e260c3c650802d002a029c0cf80a503ce045c37e831f1c5e13cc41b88130a7a094c0498e4f1c720fb42f08d23145e0efc4b6402d8092042c57c8025092e12640388afb02122d9c0518b07194211a41878d0f0e5a06946d084d50132229c4708931091210bc723807b0cde3d24249848d00763c942478f7708723b0c78986e5028e15ec0fc87f91c5e20dc0168d0f1b42005c1f682c10bc22acc691833303b500b671c8e4f120614f412980930efa06e40438033057e396c72e828d0ef20b1c016802f02fe0a3a049cf130e961bf42b5892106ea1ee43e0408d80ca015c031858b010611da025c05700ca065c57c8025092e12640388d0f0e5a06946d080a30132229c4708931085e391c74c8d7700923d2401d8f25091e3ddc21c8ec31e26012c0518af90216009424c8497160e01c457d8489009204240a386e500ae01940cb86c302c201ec26a8b670076123c7bb84690af607e4650838f011a2be4085802509322c1c2448109091a396c14687790fba097c130826302060f2421b81d9015609540f4408d9c5e00ca025ce83063a14f41298e2f106e012c00c83ff0ad60dd47a08f2f0eca1e4c75d8ea507ba20346bf8d5f1ad1012e02b8065032e01c40d28e991b423d242478f77087217047528ebb0f2617f43c28eb71d423a344908e4f1c7220346bf8d5f1ad100ce24c84971c8e36840388d0f0e5a069404c88e11262)) (q (ReplayFast.packedGroup 6 0x2bdc57f88b10cde0b5c2ff8e991c5e148401b87fb01d60b7c47080810a7224c41f688371c72204c727853d124209245818049003e2b440ab82950aa62c147238aff05ae17fc57b8713093220ac559885b12c62b5c7618f491c5e322c231814d0b06270c3f98e8d1d1e26c474288fd13d2031404c41538bce2bda04ccd0f00fd01c6581863715ed0126581801f15ee2bfc24c8b0516121534493829d09aa209c024896106aa258c29183fb11de04d2024c1591606007c74c8aff00922bdc581858b15f101265838b05158e2b340b08ca30a422c242da8d0f074a1fec0758af7124e11441218f25013e3a0c56b8ec315a23d2424c8e2f01322c145638acd02c2328c6458521161216d468783a50ff603ac57b892708a2090c14e84d5104e3c9404f8e8315ae3b0c5688f49093238bc337804915ee2c2404f866f1916148458285b51a1e0e943fd80eb159a2b1c493845104863c9445d8f1308720a747418ad71d862b447a484991c5e02446918e47119e2134437844302a61e8c6d08ca312621ca441b831d005201e412880710b81054e5848b0509aa209c235404991c2110c6d0846b12621ca418e815307da233c1178d2302d601243438a2f0fe626b204ccafd1a42024446780411aee02642218d7f1b4224c42228729063a054a0b0cb0915ee153449388ef04fa11441d48169052e217c3f987e506b60f44431849e82b3055c581801f15a212645828b09023e2bfa0abcb0315fe2c04366815716062bdc2c58af882af11ac3d18af8813f2c1457b8afb09d2249c14e837d013d04d6584827d124e1534220814d026a11520aac40910a5054e7178b0516123a0c45d843912663c4c03c415190a6102403f414b96120cec23d830509a500ee167844d0812343c01d411b8236118a023cb09124e011a00fc01f160d051e55886430f421ce20a0cb0904fa249c2a68441029a0a8c400885e827b2c2436a875d104d04d6238885e82632bdc2c588e2803f2c1457f8b03003e0a7426a882708062be204fcb0515f613a42ef8a15013e052208fc47b067601cc133829d15ee249c2a6830507461f7c41388a9078e2be208bc4d5053a2bdc493854d078e0b5c26285628213048c35640999916011457b86f1109a32d4659877d0c06149a04ac9b907b5007e581801f16122bdc57f863708b20c4a00fcb0315fe007c57c807a803f2bdc582809516122bdc582829515fe026400f8af881332bec2ef84e9142a02642d38af881332c042a9808303ea165440b882f104e25bc291853f129e042204acafd089225844af852304aa2be200fcaff16120a5408b8af70b4e002458282d70b162c242a980830b2a3c9433785211abe02547428e2f1b420954201853704560b7c69186d5102e257c3cf80370082026432c80af1ad224c47618e471a1e1fa439488cf0de60c7449981031942007a08bcaf915fe2c040ea8af6803f38bc6458d2315ee1c4c1da8e391e923a146d087d9017a35dc2c083a11d1a041400f41098572130a00fc0f5003d0416289861281eb270407a41039d3203ca078caf90012162c4a58a0d034628bc41d855901e21e9c1718ac707561c6408182c50ffe053420882150aba0c04241830d11120c2a081caf90b16252c517883b0ab21e9c1d5871900ba1a240a687f704e6170a070c83700521ca403640299c5e2c14499802900f1037e11e86f481bb322c65080810c99033e56886eb0975033624b8341115d02ce3be802481430d54048409f960a205c159409583a203aa024ccb5196605ac3058048811f0d54224408d8aba0c0a042cf251e260924079807904a60212043c589025d02167928ead059610e432a81028103322c4738af680e332d4659877d0c061bf2036c9030e11016656883ba809318341ad40458a4223fa020c8430e3900ee012880c806f059c1d2402b9e921032014cead0596054a013c0bb02c1007e3c98947047615bc2d8401b9c5e2c142c08e8d1d4203d43c9823b0ad6034c11680b9081a3d044a3878709223abc165890b0a21005600d801515f206d4582401b802a006c00f806d068216fa00fcb09002a2be409e807115f62c1c5828295003e021c00d8349068e0c3c2d784890e2a033c37280291236020415387a30d9a162c56b81bb006e256200fc015161204f400d807115f62c1c14a801f15f2005456b807115f6168c115879f0036258c5848049160e2c1440c8155001207d450881631d0a21543f3813d12760a541a389db1c5e208c6d089310e520c744be866f0322348c6878027194217841f689330a8a391c71c8e4f010a049c2be8d7706763c941a484691e923c4c2d785b90e2a079c74c835f09420c7c31883290462220c2b580d3044602e42068f4110b21efc7508e8d0c462484098808d0df9007e00f8b0908d212242dc86e4804f005457c85a315ae0644580401f81c22bea00dc07115f60054583801b049a04f200dc02700362c2400a8af90b4601c457d8b07160a04f414a801f061e02cc067836715ae07944ad402780e2007c00a813d15f6006c5848295024e04245848469061e00ac0fc857d0b5e02944ed401b80e2343c3968ca100d61fec075804915f62c2400a813d08d22be42d18ad7160e2c1440c8295008200247a4801f0cde3a14789818b1c5e36840198e9905be348c2f0884d10de24c4394831d020a3a140248b07002a) (ReplayFast.packedGroup 6 0x2e2006c00d002501f6463888d023901ee7a180d880f33d0c05d402b9e8600aa039cf43083501c67a080ba80db3d0401540699e363caa033cf190a3101867a480d280bf204c079405b902614f202cc4210a79015e426886e80971434207403b92423a3a00dc01b09dd00a6014803a80931b340a3400789f6001a022cab100d100de0668b0c805300a437b402d9a6a34dc0ca819a8037006c0fe402982760112001c003160d009e02c8b0c800f2bf469180488007000c57f8007013e2c0a003c007004e00a424c86db08062be2014caf7000e1b6c014861515f100a657c8af7160a2c0c0138afd049a3d242908d23006e19bc0018aff0096123c00380291b4210e436d871301ee0b5c2c587d9005a00240578ec31d3201e2025c00715ee1b6c025861515f1012e013833b000e015c57b8b0516062bfc001854d124e1b6c57c82d70b160f1c235822100960504033811680af2bdc57f8b010fb22be2014cb0515fe0a7457b854d124e001c36d87eb00fa2a540d3402780062c3443a8aff160a2c0c14e8af70a9a001c36d87570e3e077c57c4003800e1b6c581800310d6100c57c401f960a0282001c00315ee001c36d861515f1000e581801f16122bfc00386db160a2bdc57e8d2300e23b0c0418295000622c4302802716a2368431b85330a3a2b1c566813700e62be43ec8e990051009e5808af915fe1f6457b40039916148457e8d23006e1fec0758e2f1b420b7c3378af7160a2c0c00f8aff1612020c14a80711d863d2474280070db62be465080810e261f6416b858b005a111c1f68b011aee11ac3948e391266067c0ce82210f560c740818d5f00be012c7928003160a001c57f8b09003e2bdc5818afd01062be43ec8b010db6162c235822100963c946bb8d5f00be02b42ca8e851916148469180370ff603ac7178da105be32843898081088e1ca418e866f07da24cc08187ab033a067c5a88e39005a0a540388ec31e92391c02d8469022a16b4093815302f201b442985811d1a03d43c9823b00ae041427788fd1a1e396c72e831b101218b43bb83d710d203541f38ac7109d000e7898469015e094c2b5807b022a009c0938f4110b21e4c07a8e8d0a76214c036806102a607fc001407b95fe01ea02dcad11506033c399404b95fa012c02d80c90af9020e57f8b0d00f62be2038caf7000e1b6c3de406d95fa362c0e481a102fa05ca00fc01f092e2c2457b8b030c6e2bfc28e869b16021f6457c401f9606007c57f4057928e15bc02b802781a61034013886b02c9017e6918afd15ee2be438980dc80af0e647a040498cde2322003caff15f2001c5868b0315a21b64201401f961a2b4404d8af88037042447e4007803e2c0c56b8b0516062bfc00f801b000e012200dc00700362c0c57f8963067628bc31c882101ce015c5178af701061a743d38af880af13243d38af88037001c57f8b03003e2c1400d804980ce1264568885b00ae2c2200dcb07003e1264581834115a22bfc003833b1d32021457f8b05003e1264581800712c60d0419d8ac7159a2bdc57e80830b2a22ec14a87cf160e01c40488a8b15a23a644dc83db1d0a391c1b486050cde0f647928f4916da322c2908d23006e1fec0758ec300be018c19780d11c5e2be465080810e26213443784430fb235dc16480490e5220dc71c83dd00da393c081801b1d862bdc29f81310636289c49089b11d1a270c75786d7117216da00dc149105e1fd4103868511c602c404484f7056e357c68784f9003502464dc8a0d0c560f6457b897b0fc2121c0a440859e262bdc58286051e4a3d24761805f00c60cbc033805716123a1414a87cf1c8e2bf433785211a4600dc3fd80eb01a238bc57c8081109a21bc22180691aee0b2402480e080d31b3439e863b0ae5015e08b8af880932bf464585211a4600dc0408af715f21c4c65086f71afe368440640079606007c5688b0700d22c145818aff00920c4c584829d15ee249c2a6801f0682126411e811f000e2c0c46f8af6800f16d44778afb027a04d402b82a305420a7c25b80070725015e400805680d301a4581804906262c2400f834109322bf41ce8b0680d32c0458187a115fe1b342358b0311be2bda02bcaf700ae01941684049960e2be40ab804900e22c0c00f8ad1052a154c24c882b1566216c4b18e9908d22b5c7618acd158e3d2457b8aff160a1c4c16b808502ae01240388b03003e2b4414a8553093220ac559885b12c63a6456b8ec3159a2b1c57f8b0515ee020c04c8da10fb200a469187a7075617743f981690bd201a2042cafd1a42011404887a70b1202144b183690ab2054c0a640859b42185438c8085104e053469a8d370fea05a4358806986b61d4a014cc8b0a422bdc3898ca10276229c71788e112621ca46bb8f13160a0b5c7928f49005219bc3608afb013e02bc0348e85018900a60408521114e38bc47089310e523c4c58282d715ee1c4c7928f4907da38e444c8903010a01842728117016a3a147238028818b391c18e8028810b118c19780799c5e322c29087fb01d6328404086f710de110c16487291aee3c4c7928b0507da38e444c8903010a01e429d893300fe3a142da8d0e8133055c0248071052a2c0c00f8ad1093220ac23a84791566216c2a9846915ee2bfc58283691b421f640a9809901e2348a04ccca11606118c6bb8b051c8e)))) (q (q (ReplayFast.packedGroup 6 0x364fe883f1cba016c72382530ce619ec04187930056030401d88fd1abe001a004caff1606013457c8413160a135421c8e9900a2348400b8ca1118e01046d08931111a229c00f80331d8628bc00180090ac6021c417814f191a24340358f13017e391c3b8805900da094c741800d0096046a036caff16062c14517804d15f2104c004882f121a3c4c00f80331d863284446801700a2231c6d088a71a4201044988087191a01ac05f84391d320a4c1298d0f15f624d43188793005603040368d5f000d01be57f8b03009a2be42098b05145e211402f401385560152004caf915fe2c0c02684391d32014469080171942231c0208da112622234453801f00663b0c16c86d51e261854723842f191a01ac3b8805904a6012c57f8b0305b23c4c00f80331d863a6457c80511c8e32844468017118e36844538d21008224c421786d50c2a32340358771009a10e402c825307b22c1403c8009145e18fc04c80850f4e0ab4280815f15f62c1c6bb8b01000601bc792808b1d06020400986310d861e4c01580b5011d012e6878afb009a10e474c80331d8636845838b010006067c6af8007009618c43c9802b018201b4741829500ee1dea047c06d0181022e08a834712cd01be19d8305012211aa02fcb05009a135457c8a2f0ede076a028c01515fd007e58181291609005e026801707862c0a00bcaff160e00cc001806f09d6007c581865f01561dec741808f018e3c4c7618da11c5e02b416f87a1002a192458280511c8e013474c84d5025e1e2c1ec8d0f002e022c024872d0ce603a408c842f106e02ec02f87a90f2608c4060802a811f005404f8af880df2c0c00a8073160a0144037401f960a014457f8015160601cc03784eb15fe2c0c00a87a10c92013400f833b15f206f40228305019901be047806f0c3d031e5828051145e252c063401f95fe00545818051003e027c57c40c783560f92029c4f31169014657c80c7009a21dc029805116061b8c2cd850901a9031e00a8afe815b0054690835280f72c240a6827d0fca032a012cca1002a348468788cf1b422bf4035843b0049017e02d805f08721eda03bc0a9024d013e404875f030501365818aff002a2bf403b84eb160a013457c82550b36023a026caff002a01dc2758afd009a013c0ed8af880ef2bfc583807716120a54001830f002a00cc57e860f014e02a40938af9037901de57f8b03160a005457e812880e706c457e406980d2032403b80ad022601ca023cb050282011a003c003002a001a03cc925018d01de03b807900f5055648882fa81c3038457e40a381462c120a9c46d160905461958b04806b013401a409381262bf2023cb05008e2c32086c10d160903c612380f081a7034c582406b80d6000a04ac0951609051e35e8b04827b1a0c582413b8cf22c1209bc67f160904d62198b048263062c00140d58f462bf43f88643145e07742648649029203541e940f581ea01c205ccb03115501de05c807681e70a8c31e40d79abe2bfc00a8d2103c102e606b80f3017101c6079807081b3036458640c981e60322030c0f300c1004e079801280f303cc03c402b81e600aa094c89d161900de0798036824f03cc48a402f81e600ba092c0f30451048e0928b0c823f03cc353411d81e61a6208dc0f30679045e0798312822b03cc42d410981e622ba082c0f30f39040e079845281ef03cc14340f58f520302072c55d01c9030674c84390ea1004657c8b010ab61664266400f801e004412380c081e703cc00a8afe81e72be4581870515fa2b4412a40338066000a078c12d015200f2077c33107a9015641780ee806b2c0402a803481df17dc10940e591ae24dc15440e1945e0f2a06ec9110469005600a800281b32c0c568821e804b343c0128afa802b0054581407190b201c2057ca2f015d034e57d84e70599006e47e8119003500ce581801515fa00cc57c404b8f9a012a040ce471269012e717804a80b31c2c02c407180e2199404040cf95f22bf428084dd0bb903363d386cd0c86142446240b59a1e2c0c00a8da10169032603880818102032205acd5f0169032605c8077845a13ac111406b960600546908d0f194217844638afb15fa368403540298bc200a433987a900ee048c08c894280d735dc03540c5914a2bf2036c06d1c5d018678980bf05260182059cb090a9623741ea40838c62046c04140b199422be46bb87a901ca05c2012c80d0166009440640079aee001c5808d2115fa05543954025814202c4012406184a63c4c49a806081773a0c49986731d062c2431880ef02b60e5a05acd2115fa001c0a8406b80d61112058c6c30a4d001e69085e103e61b0c003406b80d6194c30e409592960252044c6a30299004e78985ff065e004a03bc7a9011201b2035cca100d601dc57c40af8f661b7a056c3991e25002e421800a80fb01f442140a192561bca04fcafd145e1b42041c63101ea10e4041409b8c6203bc7568eaf05963a8447b85270fa21ea204cc36f15f9023657c85e5011901b648b817080c319cc3188793005621643c381291d4201843d4822d003202e41ff806c80573c4c090812900c208b405c806d00560b9c79286648123174c048409387f22e0410840918ba20aa2044c12302321fba042c27d0d5e024a041ce850f51020679e8072802717042b5863100c21e4c116885900da) (q (ReplayFast.packedGroup 6 0x2be411e800f161210e47418e990016125c6d08b03000616f40cc8afd1a4228bc00e8aff160a00cc209801109aa3b0c24a801319420424400842705f22bec68788c700fa118423283231abe02a405383f3005a1784122840101c6037c1f480a112623c9413680bf1c8e0a4c49a86310f2608ec00f815f033a227c088803e803f143c1b88385028e38bc79b8f13191a15ac03880290181007657f800f16122c1426a823d1606125c2de8afd15f2104c65080110026003c58484391d063a646d080031c5e02b416f8d5f01ae08f458184970b7a231c20089310e520a4c0058309062e066458281b5084e0c940e1810908c2038c7618d2115f6343c1f9802d0bc2037c1f480a11e4a030c4998e5b1c8e18c433987930f5208ec06089470ade01a428a851111fa214c05e880b191a1f646bb401195fa2c0c008815f055600f457d40119606104c26a8afd0f4e002c2b180550a062bec57e8341145e00bc584881116061f6c1bf811100222504140400f805e002e0058afd002a2bfa005caf915fe06f2002cb07003e2bf40028b03001611c42348aff001e2bec09b8af90f4e022400bcb0315fe2c2411e8497000615742a5813d0f2a03cc12c844b077d003e005846916122bfc5828341003e2bf45818af90f4e104c51781bd001e057c0958011025e0444062400f803e2c0c005846916122c1402584970006002c234801f047a0d045828aff15f200f433a8b0315fa28bc0de8b0908261e9c00780e10c7216cc02e84c901e2039c09283551041003e0078f13002e3b0c24b80031d32007401181b7001611a474180d71abe368400f8ca1118e09142008931047a0d045828aff15f200f433a8e2f0e520a4c1298021120e2c0c0028afd145e00d46bb8609032e203449986310f26042c1448319089606f458484130f4e11c40a8814d10e615741df8e47029219cc3ed804f00ba01c407881251e4900fe57e87a7018a158a01acafd0f4e011432380488017003c5828341003e2bf40058aff006a2be401e8037037900f657e8b030f4e0d0424b823d00060a54150829f10220a0458483930b5e053c01e8413084a0174156812e806b0fcc10e80fb007d00460ce889e80172bec01a8011003e3484686872d062a002c3fd8afd089a005c24b80031d32003c1a08b03160a007401089071e263b0c01181b7000a368457c8ca10f4e178402b8931046601347418051021203cc07082690d46253433e827d0a92391c2178c8d0526094412989350c621e4c085805915fa2c0c3d386a3000a012457f40599aee01fc3e6804f00e21a4c0e28f2480a300d4008801f16062c04039404d847a125c00182950c3600bc21380ab04362c0201ac497047a005c0018b090c3600bc57f8af9015602e458040118022007c57e8af90a02013401a8117005e0f7a01ac01f15f62bf457c8501009a018c0088497068200d42798afd16061e9c002803b00a203cc0844035802e125c001823d084e03cc09e8afe802308f41a0801f15fa005c24b8b0300062be43d38501009a004400f8afd15f214040268afb0a062c0c3d38b05000a00d42e984d510062bfa008cb09052a186c017828307ea112c0558010806b018c57e8b030f4e00d4079803a806b0d0424b8b03006e0a0c01a82590ccd013600f8afd000a053409b8afe801f003c57f404b95f22bf428087a7145e13541f087c9019d003e581800f052a2c2457c841301e604ec582801f15fa001416c809509aa04bc41783610299010626a804a801f007c57e8b0300062c1c00b823d092e109c2798b05000a0144020811f023a003c57f8b0909aa012e57e82d915f21e9c02687c90a06012c07088a280a32be40de8afe809b0b642b14041803e000c5838017047a125c21384f3160a2bf4020819f033a003c5848b0315fe2be420982d9000a0162020c003008202a4028804d08e200da020c05b092e000c05580a706ae04142388041024e2c2202dc05b08e200da02dc0510099016657c87a7129620ec26a812f105e1f2428188811145003e007896706ae07c2028c017092e000c583801f047a186c5848af9160a2bf4581859f0b362bfc16c812e809b005c24b8003160e007c11e861b160a2c243f5823515fa2c0c57c87a7084e13cc002804112c628bc41d80cf029a09f40774041892e040c5598003160e005c57c823d084e13cc00f8afd000a2c0c57f82d904aa104c025804100c618e4057404b95fa2be43d38a2f019d010657c87a70cd2053412c8503012d00ee3518100805719cc3c980f4803f005457f401780662bfa004c00915fa005457f400d926602da004c04d15f22bfc5828b0309aa104c03784eb0026002402684391d32014469080171942231c0208aff1b4224c444688a715f22c0c3d3801f00663b0c5838b05160228bc001824105c608fc11c8e2f0afa017c275800d02be0f6436a82ad0b5e0a044b386151c8e140406e8e8302963234792806b00c10036120805f09d6014469080171942231c0208aff1b4224c444688a7160e007c0198e2f0e5228bc1718f131a1e2bec581804d15f2104c58284d508723a6476185630f92084c04381a90f6616cc646806b01da0034120805f09d6007c00b8b0115fe00cc583823f047215f47178a2f05c6013421c8e9900a2348465088c700823684498888d114e3b0c4b18999022a3c947418e4700c1) (ReplayFast.packedGroup 5 0x16845848e83046a3c945828e2f02ba029421c82df1c8e00844988837001a10bc1498205161210e4741847115f23a6457f8d5f028e02cc1c28c8d0dfa1d2c78985c104a618c42b5879300e203043d4867309aa004c012400d9b42002c007881100060074650801f1a4201f446385a1092e04b42be80211262001409585af014a06340ae8b0512ce2c24084847115fa28bc5818af90f4e003457f8d5f01421784687813f0286005c351809300f621cc009400d892e003c0958003003a259c5848ec3001620447178b03003e2bf411e812d160a391c3398e8300321ea40608da119422234690807d01d60b7c21c81251e4a15fc21384f31d321ca4499800d0c621e4c11d804b0052002c0078811092e04b42be810308ea000c11e812b003a244c18b8967021211c457c842706460c945a48011003e2bf419783ff066a005c0218193028900a608780711e262bfc4a580f9008100866af84008033003c09580030b5e2044005812d0afa1684052815d003a125c5828967161215fc092801f15fa08f45178af9084e13cc5a480111606006437e88dd0aba0d2c1df814906aa18fc4108aff014612ac1c84011803a007c6908afd1d863a64007800b1b42000c0188aff1abe035c1a0802f16123a0c21c80211e2600444088139025a04cc07e80371a1e328469a83730706231c2f08f37048a10040508931017e0a4c12980231e4a15ac014801d003e2bf457f80211e263b0c005802f161210e47418e991b42357c06b800f002232844638401126209140998d350272343c69085e1014202fc1498253102200dc1b98f37068204b41c180231e4a15ac4958003047a125c2138323064a13cc57c813107e6083c0f688b504da097c6bb8e5b02ee391c71781c3126a026c01540298afa16bc2d08e2f014a24cc3ee86310f2601c406087a91c8e19ca011c00b092e0d4409240118052007c57e8afb001e03fc57f8b0516061f2c35086a5055e04dc005802f161200c411e8497000603cc14f85af00462e1c5498a8d00662be4032801115f900ce584827d029a11043f987e502aa0b541fb849f09e60272014c01d003e2bf457d80ff15fe2c1458182af026e002c0178b09068208f424b8003084e20042798af9021a00a4439801280532c0c3d3800b005e2c2424b834110022bec58287cb0d420abc09b80230cd219141a14023961209f4582813d02a205345d68925123e055416a87f309e6127c3938aad06b50086005802f16120d040078497070e2a5408480f3102204ec57d813701a604d40a9810d0b1d00463d38010803f005457f401d80662bfa007c341001d004657d803b01ca24f4174400f960e))) (q (q (ReplayFast.packedGroup 4 0x2c24209801f15fa2c140068001092e042400883851e260dc479b8ec308723a646d08ca1118e348403e8d5f080224c47418e2f126618c43c98245017e0a4c129810b0026343c2388147191a00e4098823d084e0c8c1928461005a28bc339800700ca00d40024007801a00447178673001600bc7418b0908723a646d0801d003e000c00788111942231c690807d1abe10044988245017e0a4c761849702120e14789825306e23cdc49986310f26042c57f8471028e323401c8b0315f2104c098823d084e0c8c1928461005a2c140008afd0f4e004c687800500a601143c640059e6e10e4001800f1022328457c801f1a423b0c74c800b000a125c6d08d77000e02c4060812100e20324792806708f603dc3ea85150342041c2888d8b01b6006a008c00b005e3a0c58484391d32368400e801f0006003c4088ca1118e348403e8d5f080224c412280bf05262c0c57c8aff082604c411e8497084e0c8c192810908c200b4582800d000213cc0968afd1d86008c10781ed1e4a22d412f8d771cb6391c02580131c5e24d468786730c6217843d487931016030411d89470ade01a428a851111fa214c03a80d10b160234023400d8016003c40884970212007400f8afd000632844468d2100fa03ac4638b03025a04ac7618e991b42259c2be85af024a) (ReplayFast.packedGroup 2 0x2c017800115f62be400f8afd16062c2457f8b0508260aac26a80548003003c1f1801d003e000c00788111942231c57e8b0315f208f424b842706460c94690800b1b420424006800115fe357c582802f02621184584802d0826391c00280a10bc2004c68740059606000c00e800f10222be457f800b005e)) (q (ReplayFast.packedGroup 1 0x13ac57c84028007000c0038008800300140058afd15f21e9c05580008017005457f400180020362004c001004d001e0008122800b16fc000c009160e) (ReplayFast.packedGroup 0 0xb0716062bfc00280010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000804000100004000000000000000020084010000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000804000100004000000000000000020084010000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000804000100004000000000000000020084010000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 76, 86, 91, 101, 170, 188, 206, 215, 231, 235] 0x88000804000100004000000000000000020084010000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
    exact (j11.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

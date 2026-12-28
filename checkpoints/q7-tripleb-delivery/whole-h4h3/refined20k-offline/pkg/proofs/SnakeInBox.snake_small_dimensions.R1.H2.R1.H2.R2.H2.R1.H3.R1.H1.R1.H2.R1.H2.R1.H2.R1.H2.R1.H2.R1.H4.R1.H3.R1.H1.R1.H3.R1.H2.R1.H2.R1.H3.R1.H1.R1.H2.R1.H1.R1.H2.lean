import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b21842c855) (leaf 0xca58d240))) (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23a473869)) (.fork (leaf 0xf61ac2d83b) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd216424809) (leaf 0x19222424809)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x10e1c5)) (.fork (leaf 0xe619431843) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x116a2b)) (.fork (leaf 0xea1cc31833) (leaf 0x11762726c))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1da3ac568ab)) (leaf 0x1722c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xda1942682d) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x14227448821) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x19a3144684d)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12c828))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x2023fc778bf)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1ea1d439855) (leaf 0x126645274))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xba56d236)) (leaf 0x3603c0600b115c2a048030))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 2 7 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1b616c2581b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1d638c6586b)) (.fork (leaf 0x2022043c861) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23646b859)) (.fork (leaf 0x1d61ec3584b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xda13425845) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1822844f89d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b6334658c3)) (.fork (leaf 0xea19431825) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2644a893) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e63ac738e3)) (.fork (leaf 0xe618c29833) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb255d2b8)) (leaf 0x1da2f4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a632c61883)) (.fork (leaf 0x1be17c2b81f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1c23746a89d)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11161b434))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf61cc35863)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1b635c69893)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x5d03a)) (.fork (leaf 0x13a2544681d) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1de39c53867)) (.fork (leaf 0x1021e43b869) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xc357f23c)) (leaf 0x17a2d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 0 5 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 5 4 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1b61ec2e85b) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1021f43d83d) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c4b857)) (.fork (leaf 0xf61bc3686b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xe61ac31843) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x1be36c6b8d3)) (leaf 0x1d62b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1161bf)) (.fork (leaf 0xfe17c2d857) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1c23746d89d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x134838))) (.fork (.fork (leaf 0xde13c25847) (leaf 0xea1cc2a853)) (.fork (leaf 0x16a2a4528a3) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1b6354698c3)) (.fork (leaf 0x1ce1dc34867) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x85)) (.fork (leaf 0x1722844c889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de3a473867)) (.fork (leaf 0xfe1dc39837) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xbf57723a)) (leaf 0x1e62d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(bitC h 30 1 4 (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x15224444809) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1be3746d8cb)) (.fork (leaf 0xfa1b43582d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee19c1b827)) (.fork (leaf 0x14227c48821) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba334658c5)) (.fork (leaf 0xea1b432825) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da39471865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xb6565234)) (leaf 0x3b0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1ca354628c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ee3cc59873)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf61dc3a873) (leaf 0x114621440))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x17a2d44e895)) (leaf 0x1131a7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xd219c32829) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x14227c4b88f) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c852094))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 50 [54, 58, 18] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 1 6 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(bitC h 18 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b21e42c855) (leaf 0x121812))) (.fork (.fork (leaf 0x1620c417811) (leaf 0x1d239454869)) (.fork (leaf 0x104a07) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1ee37c6b897)) (.fork (leaf 0x1d21a432849) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xda1341680d)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1ce324638c3)) (.fork (leaf 0xd619c31823) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1a224446889) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61dc39863) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8c7)) (leaf 0x1762b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (leaf 0xc217c2b84f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15a2444688b) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0xe21bc3584f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xee19c2b847)) (.fork (leaf 0x14e29451883) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xca12422843) (leaf 0x2023f470881)) (.fork (leaf 0x115197) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xf21dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xbd5732e4)) (leaf 0x1762d459893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xba16c2a84d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x14624c41803) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xe21b43582d) (leaf 0x10760740c))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xda19416825)) (.fork (leaf 0x1c22844f899) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1d63346588b)) (.fork (leaf 0xda1a432845) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x2023e47b8f5)) (.fork (leaf 0x16a25449815) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1398c2))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xb4561234)) (leaf 0x1da2b44682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1aa324628c3)) (.fork (leaf 0x1021842f851) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1ea3cc59873)) (.fork (leaf 0x13e2444788b) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021c437851) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x2023fc4087f)) (leaf 0x34c3985b0ae15029c43026)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e636c698c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021e42c839) (leaf 0x13065927a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xc4d82302)) (leaf 0x3d05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 1 2 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(low h 83 [84, 87, 91, 67, 115, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b617c2d81b) (leaf 0x122894))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1d61bc35863) (leaf 0x131832))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1a232462889)) (.fork (leaf 0x101163) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1a625c49883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1d6394718a3)) (.fork (leaf 0x1e61ec39863) (leaf 0x138840))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1ee3cc738e3)) (leaf 0x15a2ac5288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfe17c2b84f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1121ef)) (.fork (leaf 0x15a2744680d) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xde19c2782f) (leaf 0x110619430))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x20238440861)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1e6354698c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x4f01e)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3bc738c7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xc157b2f4)) (leaf 0x1ea2d459895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xfa1742a84d) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1922a444809) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ba36c6585b)) (.fork (leaf 0xe21b43282d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf61cc1d833)) (.fork (leaf 0x1c22844e899) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x19a32c4684d)) (.fork (leaf 0xea19422825) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x13e2644b893) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x1da3a472865)) (.fork (leaf 0xf21d439855) (leaf 0x124e42274))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xb8569236)) (leaf 0x1622b454831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ca354668c5)) (.fork (leaf 0x1c619c32863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x11318f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xf61d439853) (leaf 0x115623444))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x17a2d4568a5)) (leaf 0x1d22a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21a433849) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x18620c21803)) (.fork (leaf 0x1be2844f88f) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1d239c72869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xc8589310)) (leaf 0x1f22e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 50 [58, 34, 18] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1161b9)) (.fork (leaf 0x1b21642a849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1621041882f) (leaf 0x1d239c54869)) (.fork (leaf 0x10117b) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1be35c63897)) (.fork (leaf 0xf21a432829) (leaf 0x1308b0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xba1340e80d)) (.fork (leaf 0x13e25c4781f) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1111c5)) (.fork (leaf 0xe61ac33863) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2782f03e04007a0e81a01c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023846f8d9)) (.fork (leaf 0x1e61d439853) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1da394668c5)) (leaf 0x1d22e454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xc217c2d857) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1b42682d) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xbe15c27847)) (.fork (leaf 0x10e1a1) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x110197) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d432855) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xbc5712e0)) (leaf 0x1101b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(bitC h 27 1 4 (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 14, 62, 94] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 3 4 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1822f45d89d)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x123816))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1d632c5586b)) (.fork (leaf 0x14622c41803) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21b435865) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1422741081d)) (.fork (leaf 0x14227c4e821) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d636c668cb)) (.fork (leaf 0x1ca19431845) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1d639c718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xb355f2bc)) (leaf 0x15a2944682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1be17c2781f) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x10f18d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021c43786d) (leaf 0x13583a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x2023e440879)) (leaf 0x1ca2d452825)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1e635c698c3)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x73066)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1021e434859) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 0 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021f43683d) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1d61b435863) (leaf 0x103e00260))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1101c7)) (.fork (leaf 0x1c61cc35863) (leaf 0x129822))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e63ac728e3)) (.fork (leaf 0xf61cc31853) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1da3ac728e3)) (leaf 0x1d62ec5588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x2023045f8b1)) (.fork (leaf 0xfe17c2d84f) (leaf 0x12681c))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2744888d) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xde1ac2782f) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf61cc2d853)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1b635469893)) (.fork (leaf 0x1ce1dc33863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x87)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xee1cc33837) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xc05792f0)) (leaf 0x1e62ec59893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 62 [64, 54, 30] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340680b) (leaf 0x1822f45a89d)) (.fork (leaf 0xc21742a81d) (leaf 0x124818))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23b4758cd)) (.fork (leaf 0x15226444809) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1da1b43584d) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844f821) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x19a32c6284d)) (.fork (leaf 0xda19422825) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xc611421803) (leaf 0x110a1f)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13a844))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11b806)) (leaf 0x2f0580ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ca334648c5)) (.fork (leaf 0xce19431843) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1e638c59873)) (.fork (leaf 0x11018f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1e61dc3a873) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1ea3545a895)) (leaf 0x1622a453889)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21a433849) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x12620c09803)) (.fork (leaf 0x1be2844f897) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3985b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xc758730c)) (leaf 0x1822e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 38, 70] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x17e2ec598ab)) (.fork (leaf 0x1b61742d853) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c416829) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1021f43d86d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1be35c4b857)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xb613425843) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e27c4781f) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ce35c638c3)) (.fork (leaf 0xe619c31823) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x1378be))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1da3ac668cb)) (leaf 0x1762b45588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1101bf)) (.fork (leaf 0xc217c2781f) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1da394668ad)) (.fork (leaf 0x15a2744688b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xde1ac3384f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xda1ac2684b)) (.fork (leaf 0x15629c51883) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x20238460881)) (.fork (leaf 0x1722644b889) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x1de3a4738c7)) (.fork (leaf 0xf21dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11d80a)) (leaf 0x1762d459833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 45 [46, 41, 109] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 107 [111, 75, 43] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17a2ec5a83d)) (.fork (leaf 0xfa1742d84d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x18628c41803) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1b235464859)) (.fork (leaf 0xda1ac3282d) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1d636c6588b)) (.fork (leaf 0xea1a432825) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1aa2744c895) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb5563234)) (leaf 0x3b05e0ad1542904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1021842c851) (leaf 0x12789e))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1021c436831) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ba3344e88d)) (leaf 0x1101a7)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1ba354698c5)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x640a813024043084)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x11f88e)) (leaf 0x3d05e0b816a2c852034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 1 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(bitC h 18 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xf616c2581b) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1b235c6a859)) (.fork (leaf 0x1d61ec35863) (leaf 0x105603262))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227c4e899) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d236464889)) (.fork (leaf 0xda19431845) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13a2644a893) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xb155b2b4)) (leaf 0x15a2ac4682d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x19631c61883)) (.fork (leaf 0x1be17c2b84f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x2023c4778e9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1de1bc3382f) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1b635c698c3)) (.fork (leaf 0x1ce1bc33847) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xae12423843) (leaf 0x5702e)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x11e88c)) (leaf 0x1722d452895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 45 [37, 61, 13] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 50 [49, 54, 34] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa2f45a89d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728ad)) (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6585b)) (.fork (leaf 0xfa1b43284d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822844e891) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0x1ca1d432825) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ae27c4c897) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfa1d439855) (leaf 0x125643484))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xb956b236)) (leaf 0x1622b448831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3883906a0cc19031442044)) (.fork (leaf 0xd619431843) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x12223c46889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1101df)) (.fork (leaf 0x1e61ec3a873) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x1ea3945a8a5)) (leaf 0x1722a452889)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d21a433849) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1322240c809)) (.fork (leaf 0x17e2844f81f) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc3583b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 46 1 1 (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3703e0600b916c2a04c038)) (.fork (leaf 0xf21642a849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c64869)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x130830))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1be27c4b88f) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x10f1c5)) (.fork (leaf 0xe619431823) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x2023846f8dd)) (.fork (leaf 0x1e61d439863) (leaf 0x11762744c))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x17a2ec5a8b3)) (leaf 0x1d22c454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1822fc5d89f)) (.fork (leaf 0xfa1742681d) (leaf 0x12589a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1962ac45883) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1da1b43284d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xea1942a845)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3746684d)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x10d197) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21d432855) (leaf 0x126e46274))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xbbd702de)) (leaf 0x10e1b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(prev h 3 3 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d638c5586b)) (.fork (leaf 0x12622c41803) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x106605262))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xf616c1d81b)) (.fork (leaf 0x1c22844f89d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d6334658c3)) (.fork (leaf 0xca18c22825) (leaf 0x12a824))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a2744a893) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11f637270))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xb2d5e2ba)) (leaf 0x1da2b45288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c634c61883)) (.fork (leaf 0xfe17c2781f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x10e18d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba3546689d)) (.fork (leaf 0x108a0f) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x2023c440871)) (leaf 0x16a2b452825)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b635c69853)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x72064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1021e43a839) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xc357f2fc)) (leaf 0x1ea2f45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(prev h 0 6 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 3 (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1762cc5583b)) (.fork (leaf 0x1b61742d81b) (leaf 0xced96242))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1021f43a83d) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d61bc3686b) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x10d1c7)) (.fork (leaf 0xe61ac31823) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16625449883) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39833) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1d239c728e3)) (leaf 0x1d62ec558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x2023045f8b9)) (.fork (leaf 0xbe16c2b81f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x104139) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744888d) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfe1bc3582f) (leaf 0x1348b8))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee1cc2b853)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ce1bc33863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7)) (.fork (leaf 0x1b22844c889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xee1cc33857) (leaf 0x13c848))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xbfd782ee)) (leaf 0x1e62ec598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(bitC h 34 1 0 (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xc21742a84d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23b4758e5)) (.fork (leaf 0x19224444809) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1be3746d85b)) (.fork (leaf 0xda1ac2682d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844f821) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ca1d436865) (leaf 0x12b826))) (.fork (.fork (leaf 0xa611421803) (leaf 0x10ea1b)) (.fork (leaf 0x16a2744a815) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12363f272))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xb6d66234)) (leaf 0x3b05e0b015a2a85202c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1aa334648c5)) (.fork (leaf 0xe619c32863) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1e638c69873)) (.fork (leaf 0x10d18f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xee1d439863) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1ba3544e895)) (leaf 0x15229c52889)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1ba35462895)) (.fork (leaf 0x1d21a433865) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xb212423809) (leaf 0x11620c05803)) (.fork (leaf 0x17e2844f897) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xc758723e)) (leaf 0x1822e45a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 1 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1b617c2e85b) (leaf 0x121892))) (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3b4758cb)) (.fork (leaf 0x10817b) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21a432829) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce35c648c7)) (.fork (leaf 0xe619c31843) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16228448889) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf61dc39853) (leaf 0x13783e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ba36c668cb)) (leaf 0x1d62b4558a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x10d1bf)) (.fork (leaf 0xc217c2b81f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19a2444688b) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xe21bc2782f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xa213c2684b)) (.fork (leaf 0x15629451883) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x2023e470881)) (.fork (leaf 0x1422644b889) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21dc39837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xbdd742e6)) (leaf 0x1e62ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 30 1 0 (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba16c2a81d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x720dc13817) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x18624c41803) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0xda1ac3284d) (leaf 0x132834))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x15a29416825)) (.fork (leaf 0x14227c4c821) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d636c658c3)) (.fork (leaf 0xda1a432825) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x2023e47b8e9)) (.fork (leaf 0x16a2744c895) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb215422815) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2904602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca324628c3)) (.fork (leaf 0x1021842e851) (leaf 0x12781e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc71873)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x10e1dd)) (.fork (leaf 0x1021c436851) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x17a2b44e88d)) (leaf 0x34c2d8570a814e28843026)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e636c69893)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x2402803004003004)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c84a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 11] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(low h 83 [84, 81, 87, 91, 67, 19] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x1b616c2981b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1021fc3b86f) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235c6a899)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1318b2))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xee15c1b817)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d232462889)) (.fork (leaf 0x1ca1a432863) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1111f5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1d639471863)) (.fork (leaf 0xf61cc29833) (leaf 0x1388c0))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xb0d5a2b2)) (leaf 0x15a2ac5282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x19631461883)) (.fork (leaf 0xbe15c2781f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x114a27)) (.fork (leaf 0x19a2744680d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xd219c32863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0x1e635469893)) (.fork (leaf 0x1ce1dc37867) (leaf 0x12e82c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x5602c)) (.fork (leaf 0x1422744681d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xee19c2b837) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e80c)) (leaf 0x17a2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x17a2d45683d)) (.fork (leaf 0xba1542681d) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1da3ac728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be36c6985b)) (.fork (leaf 0xe21b42682d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1422744c821) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346288d)) (.fork (leaf 0x1ca1d432845) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ae2644b893) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1da39462865)) (.fork (leaf 0xfa1d439865) (leaf 0x125643274))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xb8d6a236)) (leaf 0x1822c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ca33462845)) (.fork (leaf 0xe61ac32863) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x11518f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x3bc3f8700df1ac3384f05e)) (.fork (leaf 0xf61d439833) (leaf 0x13683c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1da394568a5)) (leaf 0x1622a452889)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1b235c698c7)) (.fork (leaf 0x1d21e434867) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd212422809) (leaf 0x12222408809)) (.fork (leaf 0x1be2fc5089f) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3585b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x120810)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 94 [90, 86, 30] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(low h 111 [112, 107, 103, 127, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2f45d83b)) (.fork (leaf 0xf21642a819) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xe20c417811) (leaf 0x1d239464869)) (.fork (leaf 0x102a03) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1be35c63857)) (.fork (leaf 0x1d21e434865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2fc4f897) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ae324638c3)) (.fork (leaf 0xd619c31843) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846f8a1)) (.fork (leaf 0x1e61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ea3946a8c5)) (leaf 0x3a05c0b015229852028))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17e2ec4f83f)) (.fork (leaf 0xc217c2d84f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13a2444688b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1da1b42682d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xde14427847) (leaf 0xde19c27847)) (.fork (leaf 0x1141a1) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x390360680ca18822024) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x2023fc70881)) (.fork (leaf 0x114197) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xbcd722e2)) (leaf 0x1762d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742d84d) (leaf 0x123896))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x18622c41803) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xbe0840f81b) (leaf 0x1f23646b899)) (.fork (leaf 0xe21b43584d) (leaf 0x107607262))) (.fork (.fork (leaf 0xda14426845) (leaf 0x14227c1081f)) (.fork (leaf 0x1822844f899) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca19431825) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x112a23)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d639c71863)) (.fork (leaf 0x1e61cc29833) (leaf 0x139842))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x11a804)) (leaf 0x1da2b45282d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x19a324628c3)) (.fork (leaf 0x1021842f859) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11218d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3746689d)) (.fork (leaf 0x1021c437869) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x2023f44087d)) (leaf 0x1ce2a4538a3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e635c69893)) (.fork (leaf 0x398370680ce18823026) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2102202402803004)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021e434839) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xc4581300)) (leaf 0x3d05e0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 47] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1d61ec3686b) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19231c62889)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a875)) (.fork (leaf 0x16625c49883) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc31833) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1de3ac738e3)) (leaf 0x17a2b4558a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x2023045f8a1)) (.fork (leaf 0xbe16c2781f) (leaf 0x12689c))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xfe1bc3384f) (leaf 0x110619268))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1b23542c855)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1b635469853)) (.fork (leaf 0x1ce19c31847) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xca15426845) (leaf 0x4e01c)) (.fork (leaf 0x1ba2844e895) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ee3a473867)) (.fork (leaf 0xee1cc2b837) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc0d7a2f2)) (leaf 0x1722d4598a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x17a2d45689d)) (.fork (leaf 0xc21742681d) (leaf 0x124898))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1e23b4758ad)) (.fork (leaf 0x19226444809) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ba36c6985b)) (.fork (leaf 0xe21b43284d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822844e899) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3346584d)) (.fork (leaf 0x1ca1b432845) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x2023f47a8ed)) (.fork (leaf 0x111195) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da3a4728a5)) (.fork (leaf 0xf21d439865) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xb7d68236)) (leaf 0x3b05e0b015a2a85208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ca354648c5)) (.fork (leaf 0xce19431823) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1e634c59873)) (.fork (leaf 0x11218f) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1be36c4f85f)) (.fork (leaf 0xf61d439863) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1be35c4f897)) (leaf 0x1722a453889)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1ea3746a855)) (.fork (leaf 0x1d21c434867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xa212422809) (leaf 0x14620c11803)) (.fork (leaf 0x17e2844f88f) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0xc7d8830e)) (leaf 0x1822e45a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 50 [54, 34, 114] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 2 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x17e2ec5983b)) (.fork (leaf 0x1b61742d84b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c416829) (leaf 0x1de3b47586b)) (.fork (leaf 0x1021f43d85d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1ae31c4b857)) (.fork (leaf 0x107169) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xd613425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1be27c4781f) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1c61cc33863) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x340580a012223846010) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x1ba36c6a8d3)) (leaf 0x1d62ec568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1141bf)) (.fork (leaf 0xbe16c2b84f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1da3945686d)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1c23746d8cd)) (.fork (leaf 0xde1ac3382f) (leaf 0x10e615428))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb215c2a853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ae35469893)) (.fork (leaf 0x1ce1a433863) (leaf 0x12d82a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x5)) (.fork (leaf 0x1722644a889) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1de3a4738a7)) (.fork (leaf 0xfe1dc39857) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x11d88a)) (leaf 0x1e62d4598a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(bitC h 30 1 3 (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17a2ec5689d)) (.fork (leaf 0xba16c2681d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13224444809) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1b43584d) (leaf 0x10960b264))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0xde19c17827)) (.fork (leaf 0x1c22844f891) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1d636c6584b)) (.fork (leaf 0xd219422825) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023e4748b9)) (.fork (leaf 0x1aa2d44c895) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12263d272))) (.fork (.fork (leaf 0xea15422815) (leaf 0xb5d64234)) (leaf 0x3b05e0b015a2a84602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1021842c821) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3cc69873)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c237c6d89f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11462126a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1da3345688d)) (leaf 0x1111a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1aa34c62895)) (.fork (leaf 0xd219c32849) (leaf 0x12f82e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc658523e)) (leaf 0x2f05c0b51642904a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 1 5 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(bitC h 18 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1d638c658ab)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0x105e04262))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x14227c4e891) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ca1b432863) (leaf 0xeadce252))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2644a893) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61ec39833) (leaf 0x11e635270))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xb1d5c2b6)) (leaf 0x17a2c4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a631c61883)) (.fork (leaf 0xfe17c2b81f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x2023c4778b1)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11161b268))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xee1cc33863)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1ce19c23827) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x5a034)) (.fork (leaf 0x1ba2744a88d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de39c638a7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xc2d7e23c)) (leaf 0x1ea2e45a895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 0 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 5 3 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x17a2d44e83d)) (.fork (leaf 0xfa1742a81d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1b634c6585b)) (.fork (leaf 0xfa1b43282d) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xba15426845)) (.fork (leaf 0x1c22844e891) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1da3346288d)) (.fork (leaf 0x1ca19422825) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xea1cc32855) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xb9d6c236)) (leaf 0x1e22c456831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xd619431823) (leaf 0x128820))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x14224447889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1141df)) (.fork (leaf 0xea1cc31853) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x17a2ec568ab)) (leaf 0x1d22a452889)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1be3646b857)) (.fork (leaf 0x1d21a433829) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xd214424809) (leaf 0x15222414809)) (.fork (leaf 0x1be2844f81f) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61cc2d83b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 94 [90, 78, 30] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12863c78a2c893f2684517449d843209a20f7c1ef15b9126e0e58205055509166a882451aa5125647482a6891322945154487857a17aa241cad712ba1b92240c30b060a0a9223fcadd0336153c17e4469862a11a223ec19b09c111ee15987550f161d3a23cc271167209b223bc3e907ca0aa223ac1e915b911ce3748ad688df17542d4446d922e246c155446b8dda2b5a234c30f0549119e0a18145055111962eb809b0465117e2eb85a887330e6c1cc82a488ab17043f3444b87220e3c15244479192251a222c36b06e20aa221fcf511ec10bfe17f8db288630bfc6d8442b85fe36ba20ec2ff1b59105e17f8daa85930b24666440f8592332a206c2c91991102e1648cc688130b2466242d585aa32fa201c2d51979100616a8cba87fb0b5465c43cf85aa32da171c2e319410f261718c9e87830b8c64e43bf85c6326a1d0c2e319310e7e0058c9085f30be461f439785f230f21c4c2f918750dee17c8c3885af0b5c60f42f185e2303a1bcc2f118190bce1798c0085a70bcc5ff42cd97e20b341698be286b70b345ef435995aa22421a4cad50ce10d0656a866e86672b4432e4183959e060a194cad9013a0c9622d813486470e5c152431d85d60d7218dc72d0e5e2bc2189cae310ea27d44e1430d85621a9c46a869a827304e456c43019b8a0bb46e342ff9b4e00046d442fd83ca2b7217dc05515b9016619b8059067d0bd660b8c1905df1acc56f42e3992a0acc64b42d5996632d40cec19d15b90b3e6518b2b19490b2666082b719850b066408c7f18aa2c9462b400b9886002c17b82f918f60b046178c3f189e002c17c82d718f60b0463e8c6318ca315462b8c4b187a0bec61642c198da31ac6128b19184d002e17e82ff05f2310417b8c3305ea308c1788c1505de0b2416782d505c60b040058f5f1eba2e92005c00b17650b061608bc085c70b8c5e542d585aa2f62167c2cf17d10b261648bf885df0bbc60342ff9886314a17ec2f905ee0b5c6338c6918aa315c6218c4f187e30c417dcc1f182e2c4c60c42cd859a2f341568bce859b0b345e842f9986a0ad461b42f785ae0bd461042d785ee0be416b82d3059a2fcc5fa8bed17c22f8c5ee8bd1030e2f3a17cc2f318050bde1788c1085eb0bd417982ef18090bd61788c1285e72fec0018bfc85e330241588c0a85df0b2416b8bf685930b3c1648be6859f0b541678bd685ab0b8c16a8bc885c70b8c1778f5d1eb62e8a177c00b17610b8e1608bbe85af0b241698be485930b3c1648bd4859f0b541678bc685ab0b5416b8f5b1eb22e8216bc00b175d0b561608bbc85a70b241668bd285930b3c1648bc4859f0b3c1698f591eae2e7a169c00b17590b3e1608bba859b0b245e182cd059e3d547a98b9a859f002c5d442cd85822eda164c2c9059a3d5c7aa8b9c859b002c5d542c997720b065698bb480172b3c5d3400980122da400542bf80122d9c00542bd80122d9400542bb80122d8c00542b980122d64005400780122cf40054005800a2c0400342b7800a2bfc00342b5800a2bf40034003800a2bec003400180022be400142b380022bdc00142b180022bd400142ad80022bcc00142ab95aa2b4457642a995a62b3c57542a795a22b5457442a5959e2b4c57342a39586002a143cabf00150a16557800a850326240054265930a002a12dc89d000d095644d80068463225c003422f90be000a116c85d000508ae42b800a844b214c005420b8f0a001a102c77d000d079e3bc800683c71ddc00341e18ee6001a0edc74d000507563a4800283971b4400341c98d9e001a0d8c6cb000d06be34c8002835b1a5c00141ab8d2a000a0d4c6930005069e3488002834b1a2400341a38d0a001a0d0c67f000d067e33e80068327190400141898c7e000a0c3c63b000506060038639000905fe0038637000905f60038635000905ee0038633000905e60038631000905de001862d000105d6001862b000105be0018629000105b60018627000105ae0018625000105a600186230001059e00486210015059630c800882c717a4004415f8bce00220acc5e50011055e2f1800882a711bc004415188da00220a6c467001105261808004828f0bfc002413385fa0012098c2fb0009047e17c8004823b0bdc002411b85ea0012089c2f3000904461788004821f0bbc002410b85820002083c2bf0001040e15e800081ff0aec00040fd8572000207cc2b50001037e159800081b70ac400040d7855a0022067c2ab0011032e0d88004818b06bc00240c1835a001205ec1ab000902ce0d480048163069c00240af834a0012056c1a3000902ae0d080048153067c00240a782de0002052c16d0001028e0b580008143059c000408981660012043c0b100090216057800480ef02b4002407581560012039c0a9000901c6053800480df0294002406d81460012034c0a10009019e03b800080cb01d4000406380e60002030c06d0001017e034800480bb019c002405b80ca001202cc0630009011e0308004808b017c002404380ba001201ac05b000900b602c8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x36521dfc5971b450dee215837b0bf2364a1bdc5971b410de620e83790bf236421bcc5971b3d0d6e1ad840d05e632ac200435b999e335217ac2f508160ff41df8ca885eb333c66942d386f615b417a837905a60d6c2cd468b8eca2b7a02ec99f0eb21f3c31f4045808a051402e815515ae0ce44ac86e88d130ac4350869a8bd72b942e985ea8acf0ac405b809700f114a6156856689bb0acc26e45258562026c03c44b793e227cc294852482e30acc0cb81708013002425b4687852e21221cec39d08bd1a163e4830c8d0701dc03483d88d0301b404383d88cff0f7c58b83d88cfb2b5c3738b7308d516ce2d98b390b5902d615a80b489c31384572467b8fd62b7a003c00710b119c6000886485770aec530466f93822b8a336c9e515c919ae4f68ae48ccf279c5724663857a2ac2330c005113d197e4f18ae48c2f27ac57242bf857e185a32ec6e515ad19663738ad68c97067456a876a858700041614649813e2b543604647856605c2238c2b908e119161588078822b045456b4117822e2b5a08cc11915ad190e156802a83d707ac56e4303800a0c0a320c4e315c913ae2758ae489d313a457244e789ce2b920d9c2b7036501ae001806a8c7f0acc3a742af800e0aba31ec9c315c518ee4e28ae28c73271c5714637857e2ae231ac009158918ce3f38ade8c6326f45714137826e2b6209ac13515b118be38b8ad88c5b0ac434d462b8e362b62314c71315b1187e38c8ad887831c5456c43898012187a179c3c1071232246458c8118fe0b04314838919120b0463f8c8119161c946368c7118b6310c179462995ae052c6358c7118b6310c1794389871218a4315838918860bcc62e8c4506f615b417a837905a6166c1ad8bdb160e2f72315c38918ae316c62182f28c53315462d8c4305e5189e14982728a0b39942828e6686330c6418f82a48c4b2b942ed8ae503360e7a311cad710521ac4239462195ba065417e461d92822e2c4a3461b95ba063c0f981ee827704ec56c461986ba0d8416f805d055118565168b8d144d166e2cd8bee8aff15fc79246138afe3c8a1c4c38918ed0bd617a8c1a8adb15b4614461183f62b72307ca511459183601d805f0671182e04e829d046518167808a551e05180e70b83731c31118614b84610e2204da08ec337023a0ce2300c005055117e66c682971b1517d66b08d3f1a8d17be56b8117163a04522f5c2eb09d517a60cd84e88bcf0cfc582833a8bcb028417e45e38bb6025411945e188ee0dfc21483bc8b8f03442ff827283db07b456e45c5950229f457845c3813a17062ed82328b7f155429145bb8f161e4415345b79566198a2d3c22304420a922a7c7930f2a0a9a272c4e515c90e7e2ac854e86fb0ab432242f795be1fbc5be87ea85c71d643f342d791aa2344153413f95b204e458b813e85ab0f9c1f18aee859f385c1be8e18859325145c7894080170b3c2d382c905aa0bc465882e30016310c16b8c4b073e0b0462f400b873e0b0417b8c6318f2002c64945a7999e3362167cced19d6169c1678cdc8b4f0bc46568403081e0f266678cd685e30f242d3838918f20bc417b8c648b4f323c1c48c7518d631b46468c81164e31fa1c4c2f118c2310c179c2cd188d0bc616682d718990b361c485a70b6e0bc4179859b059916de17a8c1c8b4f15b4615459b95ba2fb402b8bea8b2f36640038d9a8b27374c0028dd48b1737844578de28b0f3a4c22e8e948b0b3bdc2a38ef88aff2b8c79085431e3d0e5e7a082bf1e850be67a480091e950bde16b8c5105f215b417b8c2e85af0e5c2bf82f505ad15fe2b68c2c85eb305c60c82f501062b5a2bccadf150a15c63b087e68adf06440f981ec8adb309404f8c268ad731fc64087410e760aaa0f4c38105960ef20f2cadd03ca02ac0f445698fda2b7a2b3c64d0c8915960ce809f0465158e35682b111b61ae434d424795c6270c5c389c4848308ec11980950552091c1208aee8ab7025415445519aa2354c4008ade86470e4c191411387aa044c1ed454f85d613822a4c99713320a9a2a1ca9715bd150656c8715036214be38f82aa8a4f149c2978aee8a7f1bac56b453d833208ca29cc0bf01860a9229bc49309220a9229ac45d06cd057e002816302be0c0a0d8cad90e2a06c43894531888a0ce2296c1fb15b914ae4df8ae28a531cf439f8af08a4b27dc4f989f113ea0aac39b873915e1148676d89f91db9145e513899b15c5144651d88a31451143e14c84788a1b23ac4a0424f9aa2093c6a944c195ba13042aa84ad06ba0794088850b81560aa224ac8eb0929142645082a68a0f3c9c2ef8f288a0b24ac49282aa8a072cb40f54501934a268c15344f99a12347a09ec13d15b113d62268aee89e72b740f78b2f08e913c62ac836289df2b6414c813e89bf1e2426ec7570e9d1346378846a899b3c2c15d8f0c84d72cd4135449d852212721f5ce6507d6399a265c13f15b113261c185ae898f38ec72744c59d3e0ae475044bf9e5612fa261cb510b6113062aa8360895712ac79a44bf89563cca25ec9f313e22bc225dcaa1153a2bc225cc9e915c912de5508845158912d657289e5173227a2259c78f145912c62aa8362895f2b740f78475095a15845978ae51486229424f44ad95ba155423a44ab9e5e0af479844a992ba25dc25244a78faa1f4c15344a5914a2512251c6e515ad) (ReplayFast.packedGroup 6 0x2056175844f07bd0146028802e901b265453c402f805e190a3d3c62f034218a2177c2ef0d620eea0d2cad70e3e069429f465595ae1c7c32a87a7100b2dc432c48038e421c8c57847a78f4e2b5a3fecadd00a62b742ac819b05f9081631982050cf51fbe17382c28e5300cc321407b811e01ea393c7290e4e2bc21bbc37705511fb614882688fd7027c11942099a06082468242f599e20ff2166ce471cb239aa160c2cd05820bd23f4c0810e791f9615487e381020eea3f0ce210fbf37dc70547db9a0607ec68243fb9cca0fec73344e995ca13945a384e88faf3af476747d595b2027409a4215842a085c15245dd9546177457247d39aa21fec6a947c5990231fc0ae816105511f0e72e8e6e80f701ec32247c19b6a0b646db47bf947a2b8a3ddc29904d11ee62dd8a288f6b3b043d9ced31dc5101620282a88abb3c042ae8f028f631c242c384ab0d660f2425f840e8a1f09e428747af9a66351a3d6c001054d1eae351862c8c5718ac5bb83c08f4f195438f853e8f472b8c51d898d0ed90a2e35f862c84ef09dc14584788f43182c3cf819d0cbd1e7e2ed819b0c15072631981c90ad11e7656b871d0d5611ca3b6cae30ec61db23cdc5d70b511e364a8895f09791e26299803d066d1e1e11b8b2d04711d3e3a781ec840708641014785946a28ba3c1cad7006e058408c4781823a1cf40e9477f8c9e0df23bec05908ed1dee04f809d0c511de6421884509791dde3c68789054d1946328837c891f123c4d38ae48eeb0adc23b477395ae20a438e86ab12ba11ca26ec78909b91dc656b86ad0e3a11ca3b7cad712ae1ab438e882f08e51db657186390c7621d43af82aa84ab18ec12a852a8ed726444c982a68ed321bc3384765904e1e3c40f4203818e1cda0fec1fd040611da3b1c9f513ee0aaa344c6b90d111d761778ad68eb708ec58d823c8a072b7428184748eab1e3c51e8a308e9f0a3c14f8aee8e9b027c35f83d88e970b2c161474985d20b0a3a3c21f043a0a923a2c1f303ee11da3a1c1950c8d1cfe246848b05491cf60f981f705511ce6068845308491cde148827904e51cbe2a18ae28e5b063c12482368e3700c43214719933a267c1534717915a250238ac3eb1cdd1c4e75d8ed0883b3abc745841c8e2339a473c470f9c86396a354ce431ca91a9670e8e328d4337cc70345979be638322c5c5970b151a666ab8d6a8d2f355c6b8468f8d1e350a34acd2f1a851a366978d488bf31a3468f43a1874233ea2c9cce119f5105e1d08cf487fb338467a437986f21aa472b437986f21a94722437986021a8471a4301860217e470f43018602164c704430186020de41fe84171b790c061808df486f31a4c1bc86991b051a4e34886971ad91a4634886951ab11a4634786931a891a3e34786911a611a3e346868f1a411a36204868d1a1510261d0840919ed0e861e783a119c500ae007800d055a0144240802a8d8f11744bd4079856202fc03f821700f11a6e47386a305621f4435f869a89bf0acc4cf87d309bd19e652d86788d6f2a9c35b46c5956a225233acab51099182655a876c8c0f2ad43624585956a19d22bfcab3110110fe559896a84a7182412941858c0e0612166c2cd0d8d0bd61668c7105ea161464343cf859a0f3c21f8c72899b13342bf46af8d5e15fa360c4cd0d811c2635786c08e0b3b6477446ff9dae3ba237eced91dcd1bee76b8ee68deb3ad476346f39d6a3b12378ce8308611bb67318e748dd7398473a46e99cc639ca373ce611ce51b9671d8e508dc338f472746df9c2638a236dce151c511b5670a8e2a8da710346ff42ff9aee0bfa368cd7905fd1b3e6a78d628d9b349c69d46cb9a5234f2005c00b1a2d1b260058d148d8f31c41e742cd8d8e0b3462446c7988a317217ccf3905f1103e79b82f888073ce479e43c99e6e3cf2178c2f119fd0d6e1788cfc80170bc40058d0085e70d6c67242f18d8e0f24207840305e60bc465746c786b633a2361c35b19cd0be679d82f889573cb4255457f9e3a15fa360cf1b0afd184e78c86128d673c5c30944cd9dea1332357cef30999166e778859a8b0f3bbc2cd456d9dda15b2218ce91086110ae747842a898b3a3426285871d3113162628ea48d533904352ce310d43386c2fcce050b270c046f8440d9b861032205cdc1081510066df84008b1736ec1fe4301882e162c2c98db9060237222c9c5931bad162e2c58de485ff362417f43bf9b0e0efa1bdcd8506f5165e6c08378882f1a6420b85971afe17e46c745978b2e367234ccd690d2f355434acd410d2734b4348cd1d0d1f341c346ccf308130e8466f43cf990a0bd21d0c5850d1a10241e78ca719060e82346cccf19a11616637843f988a3162169cbdd05a50e5e5ed82d285f310fc17c83971e8d0be617c8f4e887f10fc2c283971e89161617c8f4c899b133478485851dfd13362668f128b37166c78385851df9166e2668f108adb15b478285851df515b62668f0e886310c42c38e9c88631314754442b8856161c74d442b898a3a9a20ec41d0b0e3a5a20ec4c51d451036206841d0602374220ec5931bbd10362c58dec8817102c20683011b9d10362c98ddc8817162c6f544018802102c1808dcc8817164c6ed44018b1637a21fec3fd08020c046e544018b2637621fec58b1bcd0bfe17f83fd0bf2365a1fec5971b490efe21883bf0bf2))) (q (ReplayFast.packedGroup 6 0x1314442442b9d0210aa41fc0d3144115862b08adc85072b7c41f828315ad130649084c0911305e450e47ef802a1fba435c88910d51c6638c8ae28d931b245714a5f889e117452b48cb91921a9c145487382ea232a2eecaa30bba21ca028c0b900a11f3642187210781080e2ff82028f371f2c3e6879a94bb1f24353862c8e370c5438d45e995ca17542f449fb809e27ea4d8c48b1361296e470828a91df23a4477402f818600ba271cae50222051c2714a598f921ae434f862c8d6b020c56886b490ff0b64568887e8b271a442c94a5792ae251a40ac37f1029295615982a4949f12f425b883508e5292e45688ab054d04f656c813d164204da524c6530ec5291e29b82c2948b21e454a88f8948339fc2154a358f8e285a50eca1d15c5190e02986429447034405d844715ad1fbe39f87ee944303541524a1d8ec61d7c3374a178eb218fa50ac1f508e9279e57289f51116199a465c16d119622344f34a0d86de0cfa504c5ff0b5d281e5498636938327045714a058e7e2b92501c457084928060698644888f255c22349ff8192033415249fd8c0a1bca4fdc0b9005d132e20485f909f21f6c677405780ae2b7209dcad902762c3426549ed9cd627ae4428e7b0989053e0a7872515b103f607e82a491ef2b5c2398b6b0a7d216647a88f70a552076010801f190231fc3e2814f15ae217456c470595c63adc75e8ed50e0a1c24255881d097e1acc42c858693d32a3c31b486b8ed621ac33849e78a921c464388670883b1c4420e49e595de152c0fc847493c722ac2a74509914e14224f0c05515b9277e2d58b530b6126064c08adc93bb1e4c4d28a26938f076458481d6938b052c39d8ad6938726ec15388ab12811bc63788c43058231b4635885d017631541e746f195ae315c62186f093831d8451e852a937f04cc15449bd95ae315c37847b591021ed22b7c56f15b9093e127824515dd26ee46e88e1054d26e645588dd128526c61c782cb060a1fba4d7cae3150a1c624d6c26f163e09a24d5c8df12e618724d4c363168a0d82428c8d310a1269e15285390c85267e469899d92ae250a29ec5db0a79266e6b38266932f35443ff8d52931709e40e9421386762cfc19c42118422084c57749898132191205bc0b701720a9221bc43715dd047608e860d0551261e21e8946930b22047604983813a24aa4c0c55505f925f64158a490c6d25ee16882a892ef2cfc1dc496b90361d8c5728967833213a24b0c52f0c3d24ee27e89f915c924de09a8b1d026d24ce21e895307711a2e571868b0c6124ae1ed8b4507b124a61de8b11076d249e0ca8232922b2454571492595b202741ed492195ba01342aa836100be12b248fcae31506263c48a48fb91f60aa23aec8290d621972041c0830eb92476299890c9237206c48cc0030551245e3e58a8714f124563378b7b0c71244e497876300060fd4154490d807a0742298c3090a6123f60cb84e091f7000c15548f3911a19c2478ca8514f123be4ce876891db08ec58a823691cf015456c48e592ba250a3b4c8a10ed1236e4a087171156129a46cc43b076915e62bc8ade918f0a7417e48bf954622fa461c98f154629e245fc87d15c922ee04e81368af31f2c2bc48b985960a9209cc13900da04d245bc68b15c522d601e853b066d227e08b80730231117e10c845e913b116c04e83d48a5f1c74297489b950a2b8a44cc1d10162074a44bc95d12892256168833e91230e04174874a905b052415447b1852e0a4c31746f185820f3c40b8c6a87670ecc5a783b48d872b740c881f303d5157615b82aa85e715746788add19ba1f6c1798cf91a190e5e1cb87b08d5f0e5c3574605905a1bc220ec605105a10722b6c3970ad9131641684c48d231574361458b8f82162a200c7c108010b4e2ae82d30d2235c2205c7c108151b4e3e086d286b715741ad488f8aba0bca1d0c2d30aba0e82178c55d05e11a3e2ae82d30d1d0de616987c10aba0de2180c2d30aba1f041808e32882f0b4c2ae84168d2715741698692910f0b4c2ae86911ad517e62ae82d30bf110262ae82d308110f3e2ae82d3079d0b062ae82d305811b3600586cc8d97002c3654709872e1c22266c39709991b061cb86c08b370e5c2cd4587872e161a37ac6050de91bce30286f2885720b42154431905a3a1421848858c0a3ac2440c6051d6521f60cc8646808f074402381d690e72b94436c19b047521a61378b2304e1219e2fa8d2b1a6521965198a3915e11ffe3ff87fb0555218e1b7847115dd218613c81d087ef236446d82a6823f0fbc08f82a887df0fbc1fb8aee90bf0dc401c833c87870f0c1e2823290bb32043928c7e859b38fc1f582cc8e33263c3b1863a8d931c6436482a690b70a4413748599dc63b942908ecb1d9d215e169855d19e217e242ac95712850dbe1b6836f15dd214e22282e106cd21464a98942909f2b74148819b03d921363018e249097180c710484989561acc25f881c89ff27e427f8ae4908f15542b088a5107728ec5174839904e2b7a364cae3150621c4295400b8aba1b240058cef0fb5002e1ad800a8c0b3aac2478eac8abb328c571868b19490e5e3028ae50aba2b72169c39700820b4a416ce89087a3a1a40ecf3f05f115362a68522873f0e7c572481b9412281c155450f8176143a278c2eb09e1206622e897307bd205e640814b18fd) (q (ReplayFast.packedGroup 6 0x26545418a790bb622bc56c8b43116e229445782b30142292c4868689150202844eb84e90bc620c2540ca810bc611125a1c8910a712d062e983830b51247e45b891e9503091c337854705b2179a48fc66f172a1a2a486c64701661d6a2a6c9f9116e2a320dac1b50e92099c184854d0a6506d657182630186099c3a4825f018e02fc0da853909022242440ca3d0f1e28a227ec54703a506d617582b3121a22dc050888115ba15640f682fd016200d448f8795036a2b7c2ed839f09da2d244fc8a85092a2a344a1843d09f9247e05082eb11022b742ac82fd03da00d40588a291476176c1cf84ed16922b7c01e80a1116e10ec54284fc921b05c456e4881931a220456e4749818602fc39f46978a8e28f448642e9950a2b7a0a4c0690775038e5968c43082e13e43ed40c581122d0a01fc03f06f902be34b837a8157151c514402d84be00b456e80c501ce038c07080bb15b2031c06180bf04c6099c12b85d30e7e2d24055873f15ba22cc1c18add032e174c2da814915ba065c01681730bc62b6a055c539073216d43978b4d0ba60e6417488190002234c1648717115e1d242ac8ae305b20b145a08a81055202bc05589d7123d2d3616583ba89fb26842f18445055204c427e83350a8e18ea5a4c73f0ba60e0c2d44149916e1cbc2e9814905d615641cf84ed15c627e44c6863b0cde151c16c8337168f2d2c19a4b4388ba25cc1eb4b4180da021411c4b3d85521114162833c8157174c44c854701552cee51d899514512146059875a8293229442840cb8292016e06582a8805b00b402d84f2922f11641c4485190a20e0c2d444e583361d6a062c25f018a00b402d84f2818b11dc56e85590add02ae5718995017a234c05581d9116e02a41238adf09ca275c48b40ab818202ac3ad40bd818a02f40ec418d831a1b2e0b986468beb2cb469286ca83ff35342fa41fd83fa07fc16a4b3788e62db42354b358fba188c32e81a309352cbe319849b0cf52cb668c821b1a35219e69f8d4b10cd2cae1e086d906f92ca60ce875a95d73b3c7358aea964f151c58c4b2580760dc41094b23930a3b4a590c0c108ed2c760bf817b0ec62b8a58dc041066d2c6657189f50c710e1634c858a80f3026c1c28078962f0a4c4ff8268914f257445389448d53010432e441d8d52107258acae313ea24521eec3dd16360f7a589cd510492354a588c29301a209a2583c45b00aa2c1a586c2a7137619c2585c5d70c152c1e2aa830906b92c165258a26937b310c56c8c6b10ba10221e7cc43079e26f2581cd351a8e246a264c5d709912c0616b8942955702745554aff910a383a451c8a311520a9a57ec09b07a92bee5718a3b0c712be63e387c9054d0f3e1e782c110ba31b247ecae50e7e0bac47e48b38e7e05c2458c8b11166197257bc7930c7d10b625c8b890c2d109e213842c8abb0fd4496855c95eb0dec6ad8d6e95e703041544aed814a08ca575c9eb1d792ba6149827908f123e64ab88f895cf0ed403b83bc91f31ac447c437b954e0dea2c5caa70b150efe55383be8da32a9c36842ff954e0bfa180caa706012b8653d880295b70aa423b82d107752b564ae894a95a71d7c2974ad1812a0f622aec55d05512b3e041862d0fa22b7a566c7ff0eb50b7616e82c2959702ac05481d68fd30a4413445eb877a0ee416887e889c316e42de8a88815f2b9417585eb015e1382564c5bd057d1fb62fe87ec958f117440c8abf137d0196031806504652b160cd84ec9587018c03383d49583015c17e4abf87be01c41ea47b588520dfc21246e19bee384455e86d51c721b8472586e71cba27f473786fb14821ed41cb4abd9c222132430c03d10c12aee414881e9573266450b4ab795b2015409f4ab5950a2b7a27fc93b09fe0aa228ec5af0a3a16b2559c7ff15bd1fb642d8b1f0fd92ac668187bd1a09246e6ae8d2b0d2920c627f891a86ef2b9432f8b930cd90b3e70b8e19059e0dda411c82310622bc248dc93b123502b61498239015a08ca557c283155b0a5c1374aab852608ca258c445096104ee048813a91071f3c3e882a68d8b156402a835c88871b144414437888610da554caa915c903be07780eb0679144e2b0851314592aa62ac847c954f35f41418d7a85e30bc46788cf8953738bc1c38e2c95332b7c5428632952f2b8c3b088790c6318c45c9852a8e571cac39882aa952726545714a8f8102045404383ba88fb2b942ea847c8bdf2b5c21d803d0bdd2a36571866f170a18ea544c1f903ea2bba540c995094e29e253eca2f1702289a136ccdd0b26343468787db19de0ff2135c0c704f209ac136499d85ae267253ac495128129ce020837c94d70bec17e452982da14a2216c42d15dd2996329865894c73b7c2cd4207814620fa0ffc1ff040e11da530c8df144325cc4a045298b7614a2440cae50ba6123c1cf47b9947a1ee2367c6cf1a7e352a43dc5fd0a6e16a23e0cae3150a14aa3bac38706fe18723a7c8ad14510c8e008801706460b9422783d48a8731ac62182c086271db457187630a862df454a863d062621ec155877507791bd656e83e707c61d143a746f395c612f45788a8b0cdd181630286f4886310c437a440188621bca1bdc37b08010d6e1ad8d1085e30bc468946f591021bd2262c8811d8510362628e691cf9102e20587c1081a380250ec40b1bf922162058dfa898b) (ReplayFast.packedGroup 6 0x2b8c3038543007a15844c68bc1145a22bc2a3833b178e0d1c1a7802f0a8e09e410c803d0bae1a5c44c8445157e02541cc83d70142022411b46078bae150c13c8219007a204c4058ae315ba0a4456f8561131a2a5430389e30c9328bc4a185471791181e56f86a70d0a18cc04f88b70466077c4e3454395be2b5c41486b10bc6255c239865d115a251c02081a30666199430388ad15be22ac57c86b110522b8c4c68a9505ee18cc59781cb0eb2096c5258a130d0a207c3838648872f00cc19d426b9bde337444782f10bea22446958d370d9e359c17f86d304323c5469f8ec915ca394c7758ae90bfe09ac5888ad718aa2b8c75b8ad918d6150c290885d04da132c4248b030d2a219c6ba8d6f077e0dec4428df7157a384441886d50dca0e5a5c6c75f048d0e5e3f08307121a393472e86ed0e2a100437d83971dc63b4c4c2842b16de2f542c5869916ba10a45bb4b679aa2354c4cb824d049218025aecd511aa60934124844495d3359c78a8b6715d2150c6f78cdd111e0bc44488d2b1a6e09b442488671ae60efc4428d3f1a66351c2fa86cf05fe1b4c5ae4b679bde337444782f10bea22446958d370d9e359c17f86d31e2a34fc62a83cf04da21244338d331ae6351c1df888516bb39dc7758e030c06383c36d8e2510621b945c6890d0fc20dec6b78bb7123509fe0fa827e966b1314769441f889e0c1c5b34411883e10445ae8337008219721a4c05706912c9e4ab8a950d6220a4227830716ce2cd432e887708520104593834297af08642644bd59bde380c30186a4965b2cb432e4ae981762ba25e9c28310d12f462a183cf0a1e31525dbccdd15ba33c43ed8bb6979f382c5de4bcd8a9228ba1fcc953114a250a1f8ce651cce0fc41fc8aee851b0a341384bcb9ae60efa5e4c43d06852f1e1a58a5f0bce2b5a5aec03d16b92f1655f89bf80be26fa5e1cd0d10910d0e1a18336978328ac5ca8a269527151c5498a2c977f0dac44a4705948239ac4c289eb0e092bf61cd8afc977b38844864bbb807a262a1bac37508e12ee614e832886870d0c19a431b86361d8a5dbc3fd09f12ed6037808912552ece22e834b128e10f45bb4bb1820e125a108ce651cce25e41fc83f104212ebe1b58302975b06543054bab8e7a271a5d4c0af0a0d2e9e2a38246974b13e469a4ba389f21a525d0c37f173f11dc2ad455d9cca399c1fd855c971b3b245728ae31d6e14845c64b9d8ada24be30984be8abb24bc2ae42299c4224347234227844e08a41ea4b9b864620fa425c84b12192e6625d8a7897270b7c1b58364971b394c72681588ab70f7c1ed82df0ab52e2e6b7837a97130aa42228302905b0f7c55f882c970f0b941ea4b85813a02b2347cc5515ae2b64635885d0d1d056672e86ed0e2a27f452086fb130a3b4c771858702e105461a383df02b20542047c08f0c892e0e17282c282a3054457741598b9205641ef4b81931a20ea3a4c3070e912dfe209833696f71f844864b7986de2dde19f8b0906791a4e349858a8f671bec4c287b3072d2dd676d80391db92dce4ca875496e31d8431d4b6f9c9239641f58e6a84ff09fc0e94b6d857a2a2238dc04f01721c6a5b5cb6b15c51d463a8876715ed2dae54a87a296d31614332402b806200aa5b3c395085e031c2124b65813a24da5b1c953114a252a5afc6bf14b91a9635086a496bb10bc19b4b5b926e2b625acc8a5146115c656f8a950ae12d5e6a8824d1aa52d56525899e96a3194c38f867c969f03d419b4b4d8aca187a5a4ca9f15e12d0e2aa8adc84b72b8c54a887704b623e25a0c37100d52cb60d1847285c71ac454a82e28fc3380c6f786030fc12c6e4ab865c9633166c0b84aa7833a22dc3234a9b849a0aa212dc25b0c7125e61fd82a907eb39941fa8e669097380c6fc8e0b109518d64bc863494c73b8c7678a6302e11b2e0c586ca95032b8c0bc817d0ebe1c62512cae310ee2c62506ca4b12e6252a213c42716350e7e59b839f08e50a2613a828904dd1ace35984be8dc323244b98a568a0f2a6c28386e089972cb462184ca8e0b141c3824857965a310c42b43978a0e0e5a352ca9b0d490b4e6218b2d05a51b9654d86e4898f2a6c26343a198860e82347cc43165a1a3a1bcca9b165a310c5538378882f310c20b469398862cb4349488798862cb444345f998862cb42fc440998861022160cc43058113e659684f88d9b2cb4366400b965a002c6938d3c8957141c25544bf8a0e12fa486ca9b1c6d22465968d2490932cb46914831953638e240dc0410f520742354c54f1461196e32d86a9067d196e4b1865b0cb91fbe512881e89d320a431184e90cf91aa621e86a88e93109c50645e392ae250a29ec033005513fe048813689d301041cfc43d066d0c064148957166906d65968a9b1886380c18041718a0e1b04424403989fe0ad440d402d84ae099c12f8263005a1d240da8b41115e22b445584a70072098c3a484e910fa00f412b8ae309d21a5c133826301861d240da8b4111a622ac45684a7132a2a0c53c85db115e14e41cc87ef05b214ac31c81710ec22b7a0b8c9d7138e07441938add073e07742784039912214e41598a4b092a05c4050843b07062b7c29e875b0bc6027c0598acf0f5600e456d417182e22b7201cc03902291a2601e811489d3099c12f826301762b8c3a481b51682234c45588ad094e)))) (q (q (ReplayFast.packedGroup 6 0x2b92289c5470a25162e3e68ad8830722dc0c1434180ae0d021acc2ed06b1032e04480ca809305140fb804900d5128e43b858a8687153c4518a2a8367320463f81b30f890b6e442869517510b0e57289f70ece10b209ac13515ca15844528b8115c5090616d82c2826b2b9409a898d15c5068e443858a826b2b7c09a803d034610bc1a1830716ee0d2c2a38add161e09040178561094513fe7378e590e09128e5178a2d13c62d7c3428ad9013e181a0d1c135007a128c0d18ade8947158432441a3807a2b7458788af1766068c56c829d097d068e1208ae5005e2d7c4b989e3128e10f4251413595c62b7c2b08241026a28bc572802f10e6151c0d1830715ae2b7458786b1105213a427f834b144e153c5af82910c36079c22244ff8cb62b5a09acadf026a068a236c5cb151108ae4b28a0683cf2b640a784fe826b2b5c12088290d622b745878ae5005e24e445584730cba01040f383070a9e2d7c3428ad9013e115c14e861b026a04dc209814f0c25079e21484a283472b5c120802f0bc61b842238adf12e222b44558ad712ae1584414825b0c462be402081a306661994304867508da08ac3c9854f0d0a241448481e68457207c115868688db22b44558af9105225c4236868513c62ba440f446d920a11b2485c23300de08ea47cc8b7138d196e32d833a8ebb356c05746619a7e2c0a236c9090cd50dee23687630cc20aaa169c2d306f5171e10c82930b8d096e3ae8ad6848300bc56e824104b6080c2878ad912a620ee4b9894684b700bc56e824104b61c1c1fc425b84320a4456b896315ca2b64370886915be0a0c32a879d16d509061208add04062b9412d898d15c51dc62108b7e84b709042ff8add15ca0a4410c8707093a21a456c8adf0506096a251c561144e1ec4457833684b72b5c35889570842104c239877109461c7c02083370a8e096c571852f0ec62e32120c83b007a09e456e829115ca00bc10c850f135a2b640b285f112e6251c164843d115e0d0c19e885f0a8e1ec450f8adf15c62a541b5836d0a9600f42eb824103be23d40d2483b95ca20ec4c68ae290772b7c0178ad715ba2c3c370830110762b8a45ac44505520b6c1b2483b805e2b5c4ab86e115b2288c4b8896d15ba1ac410c8ae50ac220ec216819d1615222e0c482a6871f0e3c2d547b394821a367648ae515c63adc29087b289f313e434648779a56221a41dcad7106a28e441e8a06906b293c56b47078bfe1c1a3f0c95714191ec62a385130f5b2634571470784322c42365c30517051b26485890706ed198644588770cc11a6634c8bc085e70bcc424426d84da2122353ce2312191a6651d87930f2a228c5e6441f8bfe107a0dacadd19e21f6c0da464b978a0f7a309c44516ed1846640815518fd17d64528995107500be017855915b9150e0b7899c8a7b033429e402f95ca00bc452856117022b8a1a7c29904e5079e32f81e70c950c065dc8ad884d701fc4c44227834a2a5457141b3800a1caa0d2c1d9116e14aa0a8c9ad08f2030c2d3402f95be09ac0d285d7060200bc2178395007a15842278307068622d45bb85470a8a2a4c1a3836b069e1e4c3ca83d5157e2b7404f84450e7a157c52e861b031e1b241478227116e05440d9402f95ca069401744cb8d4e2b6225fcb6515b10c061358ae5034a150c56f8a8713421f2c56b86b1105219ec3198ad70d6220a41838957060219740208429066e151c12d43a78f5a20fa124cd511aa6092454d42bb98aa2b5c66e8ad918d6217426541a5834a2b941358adf0bfe107c56b86b104322c4456c8395060e113c57185d7150e15844ab82bb043217fc209826905222b7215dcb77068e0f5455f83dd013e111415b82bb15ae255c4d08547145e289449e852f08e61ec45e942bb8686010429f852f10ee24b447c41a5834a00f41358ae51342158415d88af145e151c5e48942857708640d282bb0432069401e826b0bae16642ce8b8308762ddc1a3834f06962afc57e84450d96269a15dc9ad05222b720d2cdef1ace337444782f1112234ac69b8c55079e09b442488671ae60efc4428ad704d634fc56f8e530ac2380c3018e0f1c4a20c40d283a7115e267a0d2cdef19ba223c17885f5112234dc36782ff0da6380c30186df0dca31541e7826d109234cc6a38ad712ae39dc5728ae30a423adc5438ec91dd62b646358a5712862174265897512de22b445586951236220c6b7880d06f62a743f0890d1c9a3974376871513fa290437d89851da63b8c2c384cd0956100c17c84bf0c2615b476f8ecf1d7a27ac5b78bd50b161a646a88d530fee21945718a87101a2a8454e8a811342289456b89570d62295c297896f08e60a0c41a883d15e212f412388b70eb2271c5aa86110ac6069415d43a78bae0e0c44e8411074e260a208c34716ed06960d282aa84d71c1c208842f007a0e5413585d715be1584227830706862ddc2a3834707aa027c52e8ae515c6263451789e3145910461358707126e2b5c572856115c626345e08a2d0a8e2b7c54a898d0d6220a44ab88ad1156104457c82f7164e18ca5e3c29d026924de383826b126d2ba61158686926f2b9456f8ad70d6220a44ab86230cba068c020856115c6263449b8adf15c62a543ca86b1105222ac5098af904b62cba49bca2f0a8e10a41a1470795ca09ac01746a7813a181e14e8936805f) (q (ReplayFast.packedGroup 6 0xb1616282dc89d7034c50144e795ca13ac59884e691172b8c75b8a6283b7076c445423580ea01a411a4c1d85b20ed260dc8490551101673383fb0809298e75e8a628d7b2b6429782ab0d7a187a531cae51d9214845314c1985960ed260bc04d08e91dfe454854f0efd300e2998212980330045724be186d60cf419a88af0616151c5158c02978b140c0f6804d178908fe0448071047d00d60f6803505f928ae5f08a2a982b0fa41dc4c13833a0bf25a5c55900aa2d2c3624c1188ba113c30e4c0f932a2202606ca6100aa2b62605cae7137e0ef2604cae30ec22a1412a47bb8b4e27fc3dd4a47948e0a922b3c07f0acd15e60418578980f1d84542863a980b0a9402981f098072b9439f8c0185c22aa25ffce5f0dda27f437d870905f21acc2c38ee31da626145208bfd87d639ba00bc38105960eea008c01700220e642eb83d48a6b117429a8b0f06c9114e22e84531289259e57285d512cd2fee43788f297f32b5c4ae865491e3063c0f680c10eb5142e3e588f080bf017c2854bf791a6295a44ac36b05be14d44a2843d11292fd61f282df10312fce1548a9780ea2a5a5f8cbe70aaa2fb45cf847706ae24ac310809b06312fbe3a285ea97670c645d94bed83e6063c0f649fb9572292a37acadd0dea11da135c0890551032e0658786816f02dc4fd826b05492fae45b876103ad2fa654288c28deb063c37a48c391be230a5f3cadd0aaa19d25d6cadd0aaa01545d64be58bae22725f1c56105f60d745a5cb4b06bd12262448be1972e28a25efc5d30e7e16ca5c1c2a5059612045c14bdd850609e432e489f95ae10ec44f407780ee01a41ed4087810e01b41ed4b0194962c025edc27908f12f6615284810c8524ce4528897128a2b5c040893297732ee456e497792ee0eda54bc08912ee2a5a5e9c69115ba33c467c8b54912f229444b468995ae09e4344413d978e04f40438073076d2f1e0348071076d2dae56b86b112ae11ca54bc08900ea0eda328c651054d29361e7869119f22f0c33041718b0e05c232bc657149a1eda4f4c7c90c59275e51e8a288d773b244eb8eca834734fc0d1409795b2025c5e342098d7618b2100cd031a0a2b7410482008c17063c3054827888a084a3f4c38707ca24a238dc477125119d60fb804d0a0518c641f82150fd117064aa89e8869f0c241a7457183361702274c09509832ed411c4457852e2daa1a7cae317a628f42428ae5091e19d456c8ae315be2a543b0852b10e20d3c3e387c915f20ab414e8537012e2b7c5718a95152e19d456c80550c6214cc525845716b604dc2608ad7029e13a21a7cae315be12445b0867515b2209c2b886b115ae1c6c1a74bd395d617f233acae317a628f456f8219090a2b945718761092612445b0848f048e19d429c873697a715542fe85330a452f3e02982a4979b027c588439387260c5a5e4c09b15f92ec61b58bb088af117422b82c8978b063c1544bb9951207b25d9c05105492ec616f8366975b0a74310473399021ccc63f4a9795c6293454b431b8bb2245a0d8c3c103620c6a0aacad903ce0552562c5db05d62b125bfc82f103d080610082a8826304c45bf4ba9809a0d825c6cae309f728f44ca852a89ef13ec27b8aee96ff043c320463195be0b64318848f15c62a543b08a3d0a5518c656f82d90c4a2b8c51e8a950ec218c25b7c9730c392dae0ce82fc96cb0a7457e4b558fb62f0a25fcad900aa0a7425f4b51832207c259bca4b129527c6397852a8b9f173c577431b93e227cc18d4b278b9e245a588c05700aa18a257ec5d5033608ca436c5d510d92bae29985be85eb164c17a87cc90d72b942e9886a82772b640a1813a897f2b6422d84be8edf01341b889a88ceb2b5c417876f0cea1d8a212c44f08491aa651d898d0d51136e76484db1d952ba654a87590d6220a43f34ac79ab60efa3d6c5470f5a28ba54dcb6906912a3e4058a2682ab05541544a4f94962f0250fce250dc928365a18134940f07cc4e34a0384c6035443d4317862e2e0a375c223019209a21cbc30b072d13fe75b881b1cba1bac4fe84fe8807380c3018bce85f3100c17c49a59052207a4cec5d7073216d21a7c5a7069d262669f82d292e320a417b442b9cd610aa1a7c0bb069d25b641f849c92cb28747074567843e159a496c40112591ece4fe87b292c71d6429548b3968622ca49bc5d7043a2eb23a9c19d047d103e3a9863e87930f24207492d88561a3248fc5d715f9189e4ff86268e5732043958c7e89b7136c26985a892370c1c50142e395be1f1c41482e2869f09e41a7490d85820ff247ece251035239e04b8644916704d42ac8adc91230e0c16a83da82b320f40ac48899cbe39ba443c973128d21de5758ede89ff391c27f487393fe14e456c86e115ad17ae21d85ea90d7004c00788fc90932a3c56b48318442004c459454382d2150a3a8c9a50f8e1d42368c16d02ea21aa205c6d108150bfe17f840a8da71b4436944ab85fe1b4a201c4ab08050f2625583c88dcb20c4372483d9062393240dc8311c950d6e1ad889085e30bc444843bf9aea0efa3e6cd0f10911c164b98ac68d0f123c5d8467596a22b5a32dc5471035192622e897311ce0d82294c1690a51184e0be8888892f0fa42ed837f089e025417583e08457123c24b40b9907a08aa015c0b90055182648f8ae28c0f2cdc56b442d885a) (ReplayFast.packedGroup 6 0x308e5218c22989b25746258b911289239624a88e485b70efc16d4c4b914a2392428c18f10a131260ae8081022920ee0fe88388163237c41d40a9816202a460f4b4f867e10f442b439f955a0e7a594c43b169d215e19d80410bce196231fc945128e23ac5088a4b165218fa17acadd03ee305a012c04703a211dc01282a500ce018c49542d38d46296a100c8571a561a541e782f50cc22b7c05782d316ae265c002820087af0b9429a4347888a025411c824301120dbc18d8459068e0f5a623c2d90c713116456837c988733c456e8ad718aa21740714c3f83c230fa620c5611351305629983091649262e0408c14806f0aa439e8037131530fe0f18568987b229459d4c3b97de074a13ec27d04e530e60ca8b0a986f0b645718763131e19ba61ac7450e7a30ce04a892a986314cc56e8555164a29a45cf4c2f85a20cf2553c033154e04740e94c2d8a122512615cadd0e8a307a614c38308ee0f82613c3150e5130964cb800316260aa24e0cae3131a2702611c8a5180d308607380e107692f46178835b0d2233bc5e84031818600c43214c1f95ba07b458781ee980f1e3c51545bb88c62f8a280c9a30b7614044568a2a9347268c4558a2e8a0316ec2808a2c97fb17442fb82190b612fee2fb8b268a0b1414001840497db0c5c0c882a8811701f4045864497af067455c4bc581060bda5cccc8102aa31fa362c45b05d61b125c1c5610ce92d7e5718761147a0952429c85305512cce21489868f673adc72f86ed17fa1eca598c06d0f0d2c7e26c82fc959f06744c048d993d60fac735432d98ae03ec62a40f78b320e0c5718b1f01ee15e446c40f78b32123c1c18929163e03b407985d715c62bb423b80f7078e2b743a281d901661e1a07bc92908ee226456e874503b202cc07b8add1252153c4758787013e0f145678841065a0ed207bc513052229a2076c0f701da0eca58fcb1f10b62b72079c0eb01e60ed2576caed0bea158433a4aed8876217a4cec01101fe2672575cad90bae027414e8113026e021c1544ae9829e02d2562c5df0ba60dda560c29d00aa07c2557c6a30c0d2ab6020846a88a311441c445cf8b92173a35cc5d70ab51a7e34f86b90c59006600f8019070e11dc4954aa780662262549c17f02fa205c3958ad886b70d6c68182f1111e33745998d0492d32b5c21d8968866701041994a4d8f8e2ba2104c30504111c464f1871090732f1456e46518a1219420aac72502a90b4e2fc82d28fc323243f0439f873e2b5a2fcc5f914991fa646987e88eff05a43bf4579907215e2538cc0715c519d633a8adc94d32fb456e499193222fea501c5591589233e1848aea8f5b14cc3d64873907e21ca2b3c5331525130e26185a8863f0e442b3407b8736088c05f807a80a30c7c0284831919e2d7a007c00f106110162028e6485130864144492d8f2a2b7c2a78af90d46115247bc01d00320802388c7950a9e1e4c16b8710917f0a5c11948099bee2d9c057479991d61eaa3c2c77317f21e8a38cc97514a6002234eca510f0900fe5138a290ac2151c560803f03a1185e5428ade8bb317642e68a888b8b11dc1ee44118b8a2e621c9c79d0f4508de4d08ae480870d9c021835c84130b2c208874a835b1a74104418b95ae106c06a80d3031606b452582b31705062e0c58a4b056620fc1658392835b1a8c56f418b914a034456c841b127e108c20c8413115e08dc04f81ad0d7e086422f85d70b6a0c8c1ea892b0e5e20fc1758ae5134229e40c583a916ed08de211841b127e18b410d88ab115a08dc501846e846f2b5c0688ad9084624e449e893f0c5a106c57188f710121c7438f883f117e086c572898d0ec608dc505863b15ba22dc3a1423795c62b5c0688ad9084624e449e893f0c5a106c452871911ee202438f8ae50e3a1d8c4c6883f117e086c11b85470c2e0674323860915be0b644f48771038a216c56e423795c62b944c688bf0e32086c56c8ad7046e0b7456e42378f3228b44fa89f7102614bc2398aaf0c5d062e11b83710142062a11bc647046e05cc5da84449013086c239862f0506202455648f785960e4a45fc21b0e5e29a42d547998c762a9c30b47979d6e24b2053c0a715d91c6610d85df14e216a20d4c1a9115a22ac38c8ae30f2e031c3cc8ad68317177c32388bf03162e7a441cae3035222b445587190f2e031c56b879995be1d84441883715311e5e20d842308bd1c6606a80d30e7e2cc40638ad701a22b6449c81a911ee1c7c38e80d301aa1e64572871915c62a1456f4719891e14dc5718a3d0e321e5c5164b319416031c56b8939035223dc0688ad90e3e1c7406980d50f32123c571873f15ca1d8c6038ade95e70adc2824ae194fe2b823ccc48f035224e421180c701aa034c068873f15b22b9456b88f715c61e643b08ade8f332b8c51e871f0e3a1d8c31d872f17ad1e5e3cb87990cb929961ae82fd01fe029441f4a63888a2102496ce530e2a0b34496431783da00d457941a9862e20fc15980c715ae24fc52581a703521eac56f49278522249a420c365161e0d9a18bc0d115b2031c20d8413062e031c56b86b115bd0c5e18b8001010624e424780f9076a1cbc24889b115ca210218bc2cb062d280e4418ade90832b8c56b8a3d10822b7c35186ab106e1d842dd863b145a183c4f9876314a6200c5324841908218da16ec8af15d5))) (q (q (ReplayFast.packedGroup 6 0x97c3ed823f19ba28f46038a2d0ac229ac23a8c13014a070c52589ff0d4603e41cf423f9a5626220e0c6f10d220bc40968c6d19022b6405d8c5517a634e44338d3f15c60324066873f15ca148429b8eeb140a3c54764882916d638fc0b58e770aa2123c75b825f04ae11745c88c4b1bde052462c893108e61964351804114960e0c1598a1713fe067456e80f901fe307c535805510820d74516836d06e2144c2af8a3d11320e9c270813c8293380c301869105e2002c5e98d390d9e1b4c36f84c70f1e33745db8add19e21f6c58183bf110a383c712881b17fe391c2018df71a562622096c97315c605ac247812d18a61d8451e8843108a0524571812d02d61544131825f091e1e3c1698a4b142e067460f8973112e2b740e181c103e6084c222838300e105264408755128a12144a8895f15ca12f4528814883931e4c1da41498c762a2c578412d82d625cc56e86e105a62b8c2a8826304be052406680c9025a04ac0978c650a6e2b940e4819d014a27fc00080ff0a9e2f8c4fd85168393186c29b8add091e29ac0f78233047a07dc2b9858f152e0e9c4ee83b5144d05260b58973112e0b4c57185511052123c133826304be05240b58973112e37bc378869105e22f4c69c88671a7e2edc58183bf110a2b743ed8cdd00161b3c3698cf10dc238fc1698ae31cee123c133826304be095c16c80f905a20e0c1b9819d014a066c29c8ae50d1e18d45f48f15039222dc3ac8b7d138e292c4e1873d128a1e545ab895112be180c4d280af0db6210c6fb84c7097a2af4201842d047e283c31c423f9036391c77587b283932b9431a82d312e62b8c57b8a4b138625143ca895112be269442184bd06f61bca0a4c149087a02c44a2838313c6292c4d28a17033a0dcc1b58b4f0a26115c26480570ae62d320a4c3830aa205ac4b9889716ee37bc378869105e22f4c69c88671a7e2edc58183bf110a002c36786d315ba1b84169882904ce098c12f8257047e15cc0e480c30f122ca40788c650a8e0eec57281490e5e20a42478ae3116e028c22a863b0a721b8c00089450a9e292c51689cf142d05264e381f3137e0524044823883931b844148add12e6225c5bb823f1a5631ac3ed8cdd19e2320462a898903921b8471f8973112e37bc6fb8e110daa131c55e881b0b063c545bb8add1cee20a40f9814915fa016428a8eeb0f66100c72341c9938e15cc3978b7715ba20a445b8455039215a417781330796123c39680590472151c3fd824d04aa23ea1dac79513850e9e52588b514a90dee528842c86e72b74038873d183d01c6370837300e201bc2b9823a80e301c403486e1178e2cfc1dc4373846608f42b98a9684d708cc11d806f0e790526370844500e2052211fcae3076a0ef4573808302661cf44e388b7153213220b5c5511052123c12f8257018e0344209841b15b225cc169816b01a6035439f416b95ca09ac0688ad90e461c8438f871d01a60354414848f15c6098c12f8ae50ec614dc31a8c6902d624fc515886515162a7c552852f13ce248c0ce88010cc505ae414841301a22b6406980d50a6e18d4634816b0e461c8457188dd115628ac3688865154a14ba0b5c9a50dee2b7438f871d05a625cc20c841b0aa22b8c131825f127205ac15987510eb20e9c41f852f183e03e407f800510820dcc1bd81f30e7a302c2b98455047e0bba49cc2a718de2cda135cb6b04d620443c987950f1e278c2a783c10c5e26ec56a800111e6015c04f883f05b2186c05380a316ee15cc631426b81a6035429b8829018e2dac20c841b0826123c571826704be09ac4528939115a292c239865905660104041883f01f203fc60c8c5b0ee215cc2dc85bd06da144c1d38389177109ae06980d50a6e03442478ae304be22045158a270a8e28ec2b0826b14ca027c02b861e900320043ad4c6f8db23112634c48f01a22b6416989730836104c2a8882915c6095c3c987950f1e278c2a787e11376252c368800111e6264436b852f107e0b6415b875f01462ddc22a8c639816271a315c62b15b1081e0638257155a0e7c0e880f9040d09ae214838b018e20a4131825f04ae011c02cc33f00b209aa1b1c1dd06c613846054ad385a22dda552cae315161d7c3fc85688c6b2a944228a530c6928965718a95144a2b4c1234bf38c360aa21d3c19d014a2ae41d3426b873e0bbc0998083076a15cc1198239159609aa023c38b04c6097c12b82cb05a220fc05180a5014e011c0eb823d0ae603045f94c4d989a2b8a609cc13142d1546083826704c6097c378855115b227fc61c8adc989b1c7438f880315161e8a502cbe9140929ae2b08a6a8aa31a44178800b15c6147c24788af110209b469c86cf084231346f78e771dd600a4370897314c238fc56e8bb71282251478a8d3511c223744a881ff0a9e1b4c4d28c63145234fc4218845077e219444285511a561a540578df7157a384440d86d5098e31943d98c678806391a632c73f00c62bf2631cd3f16053186053883e9743113c5d04c5f860e298a62ec3170eb5316e5bb83670ac2185262cc0c904be145c2b082fb05fa02944ff8b1901fe0d72629c78f16fd2c660838029054920261f58e3f1ca6380c3b786031c1e1b7c71284c710361b9c72e89fd1cde1bec52089851da63b8c58c8edf1d9e3af44f582cd1012100a628cb130c02265a627c6ab0c0d) (ReplayFast.packedGroup 6 0x156456e465b92e6237c46d8be915bd15462a8882915bd18ae2ea84c28aa31544571875f15bd15462a8862b03362b72315c551008e099c131862b15c6154432d8a8515bd196e0c0817904c6097c2ea823b1566163a315c5d50985163e56f87cb0ad115465718ae5131a154455188df0a162b7a2a8c04704ce098c2eb84c2893312645254241858e0902288c55515b9103e3b3840e89332be4169445780ae06744c0444798d6310c56c40ab891e14540554427888a15645d488528827029417e43cb814a2c621dac80b0c290e9e2b08034871317441bec55f07110dce2a7815483cf0dac61741758a8e00f419b4071947220cc4af8a7f0c6d011e56f8add02ea01c43e487c71026123c12f804706e6011c02b825f03ce134c26c82fc83cf011c02b87db02ea01c43e487c71026123c571825f1496220451381e70ac228521b9cae503362c14115c0570ac20bf20c1ca270ac20bf2023c18302ea01c43e487c71026292c1158175091e01c440987c70f92292c5148547144e2b8c440818315f21444000880f04ce098c12f825712e6270c06a80c701a2104c41f8c6515ae18ac31480a315ca1f843908723013e271c5298865014e011c0fc81f515920af42e8874884572b6406889c308ba31620c2c63916fa18f20c1c17500e21f243e38813091e0df403881751026123c5718183147a1d3a0c1c17504be098c03882ad18ca2b942b08a690fb61f243e38813101e123c57182570306097c13182ad18ca15843ed8057032611d40fa81e68307292c3a78155188a151c020865b03a6028c0fc81f503ce01540ee8ad912e618a404f82330ba2172c0c18185093208ac34380f9084e0dcc19b437d9496289a1bdca8b10050dce21e823c83cf33c466e888f19f22f0c2b08d3f04be1bc45db8b0303ce108420c8a6483cf05d45728cf106b6002c4478cf9178634e4367807110ce2b8c4098a2b147637bc3698e030c061b7c1df88851c1e3894372856104be0bf405285211d923bac3e58f151d6e39dc11e81e7020e27fc29c887315b231ac56b8c551c7e217440d823f06c62ffa0f3c54704ce098c12f8257087a2b240f343639bee319a11ec9451722250a0bac0710f961f243e38813101e099c131825f04ae124c248883f13fe14e456c8ad712e614cc56e8175087a2b24525894113762cac02b83090aaa12b40fa81e7935213245fd85b906dd06b63b087b682eb292c4a2412d92ba30b2038c12d00e22b5c05d8ad9018e030c05f85370e7e097c247810f12e623844658a5b128e2504041843d115e2b745718ad7017e030c39f8ae502aa098c12f8257007a1a240ae816b014a063c29c844b01f2217c60d416b95ba307c39e806d010a08f20aec2d117c104b60388ad715c6031c06180bf0a6e1cfc572825f091e02ec0878155007a2b644b9825702ba151c34b80a3163214e408580f9025a0cdc464898682bb2b8c0388ad7018e030c05f85370e7e2b9412f848f0176043c0aa8a29145a292c1598a170eb214e44e78247021604b20aac8a5147628aa096cad7017e2b8c12b843b007a05542a3812d0d2d055656b803d0876123c12f8257145228b44578a4b0ac20acc17a8a690a722cf407c8848825b028c58c853901f20cda087cae515b225cc56b8ae310221e4c3ca89bb13862b745b78947128205d44658a5914b61afc21e8a131436020c3d3862f0c521a243b18281068205742168673033a10fc2bf8c1f12d21cf4548800510fe18e2038c829091e2b8c131810f029201c422e897315b202ec06680c90a6e3164096819d02a904b64988b9115ca2ae452586a30f5606b45968909120a079a038cae3021e0524096816b0aa220a4247826304be095c223836315ca26942478ae305a61bdc1b98a170ea206742978c1f000a2b741c180710e790dce4e18a4b06fa1b644a2436395b20334064853706c606740aa436395722b740aa8055014a27fc22580f901fe0dcc56c8add00aa111c2a38a3d15960dec2b08a0b17c616ec23a8945089a10f41b1437b9572123c28b842d149626dc4d986a30c650dce3a78a2d137615845f185bb1666079423a844d06c5079e3b1866682ab2c2c56e414984c6097c56e87fd18c9043e0b587930f2a0dcc3ca8793137620440968ae302d61bc42a888291d6e098c12f852117d23c540a4816b0f2a1e4c4dd8add12e62b6402a845d18961e3c096855104c6097c12b861b03ce111432485350abe03fc4ff80a3014a271c39e810f16ee10f4219843912862a244f185cb0fd61eaa0a4c94102921fbc77541498d220bc45e98d390f1e2edc69a81ff0f2a1e4c4dd8c4b1bde2b7473b84471386251c71f87ab05a610f436e8d3f013e2b646368c5516ca0154764861b029231fc40e8127038205521b9cae5091a122c4ff8ad904ab25cc16989c283831114569412d95c605ac73b86f10d220bc44148eb7190204b456c8c6d017603340648c5516d61cfc50285371c7e2b947648f151dd62f4c2908d391a7e219c0e088971bde0524414812d15b202ec5b58e3f0de21a44178800b18da320462a8bd31a721b3c433816b0382225c6f786d315c6033406485370e7e2b943018e030dbe131c69f85211dd6281478a8ec91cee154475b8add19e2038c58183bf110a383c712881b17fe391c2018df70de2320405d8c5517a62b7467880e31606123c02a882915c6)) (q (ReplayFast.packedGroup 6 0x2b5c0ce848f15c618a431787a700ae0bf40f78519018217d422280ed0bea23ac47481db0a260b6c01e821281db1c5c4a388db12820d0414088af0ce610fc0768a8314fe25a2076c51915ae123c57180ed12aa198c09a803d0dd903b62c18ad7091e25a40768a39188d03b6076838301e624a4247859905d21664076848f15c603dc00088ab11022b74148815085d32b8c07b88ab11d20ba456f874915c6142c5768add08ee1d1444c81d90a8e22dc51789cb0c751d2642d8adc8e5b28ec5ac4721817e030c0c5848f15c6095c16d836b0de628b428a82d10bcd1bce2a386970bce028c07c82a48ddb0b6423746b7833a2b8c131825f0ac229445298a6b13b608ac35b8ad70da218a404f82328da3203c304875b062e2ad42478a790b060b443f446b7833a1ad456c8ae10d6e203c40386090eb60c5c0028c3f0a5d1ade0ce8629013e08ca1b3c26304be00e42d1844f03da0c1c304875b01820c5c2ad82df06cd1ad61e0861f013e22fa345c59103150d9e4df836686470c8c630468994da236a0c5c18b15b9196e4ab894685b722bc1848bc0857f34ac33082da8317062c32d82bf06ad17962e984c286af00e41338941070e2b8c131825f0c4a18cc4c6850d11d2175c2a788cf144e28a42b085470bc20bd423b8b9f1256018c04a82a9112a12041ab85e50e850afe56f865b00722b8c133826304be095c45788ab115a18cc54282bf15c618944c685d7115a22bc3c9878f1426125459983830b6a17842de85b9068e2ddc16c82d1075214ac49588b7012a2eaa15fc2bf00ba06742f08c1f0eb61824222873d05be0b440af884116ee1164224843915110afe133803915c618944c68adf15f2098c31985d704be095c153849516660e0c2da85bd0b722b8c3198a850c4a17841a38b7705b20b441d4898312562b6404f80950d3e1eac1548ad700061d8c15f468784c630e44ff46778ac215542594663953a265451e878f0c1e12ec4118843103d196e0c58ae304ce098c31988ef0bae16fe133803904c618cc3ba85b50b7216f412f8ae30c4a263c423831b0c3a23ac45288970a9e2cec56b80c3017e178417a8bf1173e11dc2df8b4508920f642e58a471512025429c82c7107118ce22f8b5309851836571898d0ec60aac43a8afa8317099c18380d1018e00e412f837f0316184c41f863306fe2b64227865b05d62b942f08adf060e2b8c54287850bae2e8417a860d1649196e0ca8c2b07b918ce1bf845e8c270b943a5460d8ac21eb22f0c18f03e6307a102c0050046007456b837f08520b4456d85e115be020c3978829040a18cc29788b7155a0742304c0950bae08ca2a8c75b0e7a271c05982a90076074c2b3881103de015c3bd85d7046501d63ad87930ace075c2a8875b012a01d4044823305c615d44bb45cb832a1d0c0db81ec873b1e344a2404785b20cf201ccadf00722b5c0638ae30b962b9405d8ad912e60e744a088ab115a2be45f4804704ce098c2eb84c2873b011c133826311be0e72161c03d0a8e0b0a2e5c039005a2b5a2d8c04d03ee07c22d5c19b006a21b457e806f17d915461548511807607dc0e941d7816603040eb41298336015c115847f178100e60948ad912e62b74288819b0072098c12f85db0ab208cc11d80df013e01bc18b8057000a2582094cadd0a22066c131825f0ab2015456085db046623b40488129018211141af82e10e7914461318267008e14442eb84c28a23098c13380470a222b8c572898d1546142c56f451191be0e72273c54f15c6263451e8761110228b43a7863b1496273c57c8ab886c7380c50e8e0f0daa2134263881b1cba1bb44fe86fb1cde29044c28ed31dc6161c26683c9125e15b476f8ecf1d7a27ac73583631cb111be30489150c72151c0e8446d9052313a1c7c5470a6628b215fcae30c7219bc45b869681bf037c56e417593c22b3a087c19d03f6307a07ecae513ee263433340df8ab20bf201ccae30aa22b5c06380bb15b200e432d802d15c900e612f826304ce011c2a88ad7017e043c0618ae30072151c06f8551005a2b5a06fcae513ee263406f8add032a1d0c0f681b681bf0a9406f863b0e5e0e3a06fc75f15bd00e612b826304ce011c2a88ad7018e02ec05f810f15b225cc2368941115e221c21e8b6f018605f40bc8ae301be22bc5718a11147a1a5c01e8175177622dc19c82d90c1a0db401c866f0e5e16c45fe82bf0b962a2456e40df81be2b8c13382630e5e16c42ea8ae5131a03f416c8337007903f657189f70c7a1d7c56f40df81be2b8c4fb898d0c761d7c56f40df95ca11bc2ea84e705b2037c07e853889cf2b5c21e8337007903f64b5868b10f900e60bc89f700722b944b384e701fa11ba236c17d02f22b8c46f88e30b5611bc3978ae515be27dc4c6875f0f46184c31d82d90a8e00f421d82c3968e05d2087c5610aa22b5c05d8ad9018e2b8c288810f114a2dbc4708698821f2b8c288855115ae031c2b080bb15b225cc023826704c6097c12b810f0ab22b72087cae5131a0b0c3438ae315ca26342b089f7085a067460f8add03c20b0c2888ad90cc625cc56b817d02f222bc4568a4b13761afc443843d08da2044409810f142618a452d824706821ad435b867688db157c2b08ae30a2628b434b8175007a0b6419c860906da1cbc2d882bf08d91a1e4a08a270f2a26ea331c65b15ca) (ReplayFast.packedGroup 6 0x244ea89cb0bbe062c56e803904c6097c2f0807701a20324555845b112e2504052838716321eb4174407795c62dcc4fa89f715ba123c01c826304be095c56c852f00ee02941a1851f0a2a14640ea803910221e4c0ba41d5946228ec4db81d500ae07742a0861f03a6203c04f8a7315ee2e6c53a41d584be2b742f084ad073a025439e844505be075444a439d80722e6c4a0889500321cf21a1c03915c62f044ee881102e901de11986b5013e015c317898100ed0ba65928b9e83ab113c1b441758f2a18bc53a80f7813e2e6a03bc811178101d6571800913ea27dc56e818b04c6097c0ea8075005a134c26c8ad705fa015456c852f05d101d607b818b001201d41a18ae30316002403a8377033a03dc0ea89f513ee2b74247803904c6097c03b80f70316002403a825f01a2250428688e90a9e05d428b407795b214bc35a805705fa07bc28c81f703e62f0451789dd1022204c3ca89b30c5e29d453c809f072a0fdc2c1844f022601da1a1cad70186031c05f89410a1a23a42a785370a2d03de0ea818b001201d456e848f04c61e840ea8ae3001227d44fb818b04c6097c56c80f7005a0e7417440f795c600241a180ef0316075403a89f90072097c1bb819d0766067460f8add17ee30ac2c185a312ee24ac03480f70e790ece56b8add183e30ac2c185a30bd50e762978ad686cf28f4259434395c6062c247893f0a162b7a174c4d309b20bf402b86b485031cf460f41d58b22062a07bc2df05d101d62c8856104be0bd403a89cf14a62b8c56e848f007203dc56b81d5070e23ac474854f031e2e7c56f8ba108b61f2c50b89a515b2292c421839c80ef11dc154807712ed0756247850b15bd05261688b8881ef2b8c06380ef00ea2b74052853901f2042c0c784770b0624a2077ca8311a60a0203ac56115c627d44fb8add04c6097c11582fd14d62b642c886b50a5e2b5c3688b11013e08ca004c18b091e097c004807501ee2a8454e85df00ea034456c80c715ae002456e818b00722b8c131825f089e0c1c03880ef15ba134c26c881509ca213c01a8b2081df12d42b08a5110060bd45328ba100ae03ba07bc66713de134c26a84d9074e0d9a077c18f0d6901d6004818b04c6097c1a1818b00ea002424781490072097c07781db0ac20bd407b8a6f166503de3448ae300e2294424780f701060ecc47588e90a9e2b7c4148a17134a0bdc525822503aa25121d9c68900e229444a3894112a2286c25d8825103e089417b40f78bbe123c5718adf150a03dc56e83870bc211dc0d38ada81ef25042c18a0b188e0eca077c56115c6123c12f825715ae02fc079803f01de2b8c54182c911a6282c4a388f50c7103be077825f0ac202fc079843b15ba098c1da80a5031e077429c8477135203dc00b43b58ac218243ad80c1062e11141688b7681df2b7401c843b04be307c28180a5031e14e423b810b01f203fc00b83dd069a03ba0a4c1490ccd0d0e25a84d309ae136426781ed006a18243ad80c1062e0cc623b82e985a22eba140c8db1019076e469865a83ab254425d41a7812a24aa0a8c445185d03de0408444807f123c4578b190a3e250428682b30146029460788e90a9e00fc24a40f395ba00d41e5876e80eb00240c5848f15c603cc0c5848f00122b7401c80d301ee029426c883f163212d433380ff0ac2177c227818f00e903de0c5800904be03dc2b083a70b220d9a07bc03904c6097c25a84d309aa07b401a875b01822e82079c897094a187445288ef15ae253c4ad88eb017600b4354854f15b2199c5288a6d0976210c40f882115bd01d60218ba08013062c571826304be1a2c35b800901e601d444b80d101ee2a1456f40f795b22b8c51d819d091e18ec31c81e103aa21d4437852f0d6a015c17e85190686185451783b51022069c458407581e600240c5868b0d6e067456e848f0072394c133826304be01d40a8807503161a2c35b803904c6097c0ce8add091e307c22783070c121d6c2b280c101ee28b428c803517410546304875b03b619dc259831708ae00140a841db99e20d6c62a83cf17a634e44338d3f033a2aac6358ad918862c0c1df885d1bde002c36786d3183e1d6c060856515c6182473b8add0a423adc66e87db03ee1cf411f8979000a054402b845701be3bac5168a2f1d921e54457836301ee38fc3c9849514bd069e0d3862e82a306745558ad90d6a1c7c38e852f03c226bc56f413585b20cea07bc81116222e4c39e40758d16067456e803904be01d43c98795142629d460f81f303ee2e8203ac13515c600240c5868b0d6e067456e803904c6097c12b8c1f03e601d4304844480eb07dc0fc81f503e60b6c2a3819d0426054451e819d087a0cc44a38945070e23ac47488ad1496129c21c843303aa01d431f82df02be03dc5cf4151867e0b4430482a8826b067456e826304be307c22781f30c121cf416f8c5e81ef116457740f38012062c34586b7033a2b8c131825f04ae030c06380bb017e03d407d88970c121d6c2b28c1f0182111407988110f261e5431784950dba251a079c2db0de603b624782db145a145419c400983161a2c35b819d091e2b8c131825f04ae2b5c06180c7017602fc016866b0c121d6c2b28009102203b424785190a2617d45e08a2d115e28f401e86971132028c22282a501f2179a076c3170e5a1c82004cad90012))))) (q (q (q (ReplayFast.packedGroup 6 0x31ac56b885d0d222f4c1788d3910ce34fc15d8b03077e33746788add0fb608fc50e800b0d9e102c06a80090316034c29b8eeb04c600e41ca85df14121cbc39f8f15091e394c133825715be1e146f78df7157a384436a86e502f638fc1f5881b0dce3974201879682f72b5c414878515c6255c12d86b116d61e7459680410ec611bc51282d90a8e1dc203bcdf7157a384436a86e51dd61484201815880b3002478a8ae3031600e4729826704c6097c73b86f100ee2b5c62a885d112e37bc1368d3f00ee2b5c44b8def0de21a44178800b1cee00245718521031600e428f85150a321214249849113fe2f4c69c86cf10ce1b4c02c88ad02f6295c17182d680b300240c58493092227fc28c85150a3e01dc56b88970bbe123c01c8ae304ce098c12f8257128a0b241c1843d12be254428e872f15be01644e58a0f15ba311c31d8917067e2fac1b684e080b3121428a851f091e1d5415c8ad7105227dc4fa852f0ef22b5c317809f00b20ea449542b98972067403282330a6e0254553426d84da2b5c57182c914ae22b417182d684db38fc15c8a3d00720fac77588971bde21743788e771ca6099c131825f0c063adc34882f1001634ac69b86cf04da219c3698e030dbe131c37389fd19ba2b746788bb70fb619841df88851c1e389440d84ff1cba0afc20142b98d220bc40058d2b1a6e1b3c1f58eeb1e2a123c75b82b915ba33c45e98cdd176e219c3ed86610da60efc4428e030c06383c36d8e25098e206c27f86e71cba100c4fe82bf9cde37dc52089890d1a31ac26c85c2834f1a44178800b1a5634dc36784c91e2a2b8c290848f1d6e151c5e988670da60ae45db853b15ba2b7c41485bd07060fac7758d3f0bbe394c0d385e1003a0b7c16883e5173e2ebc22c8449099e093c76482be834f2b742a385bd0706177c29d85e1068e0e742ef85611706069a1cec9a3125a22dc61a89c6868f14ec56e83830bbe123c0558513115e1dbc0d342b995c600fc4e58074834f1bd40d382a882f7380c30186df1d9237bc56b8f151ca63adc71f83eb098e2b7c69586e7105227f422386fb0cc21a5456e83bf110a383c4048e2502f61c7c40d8e5d1cde29044c28ed3111627ac16684031bee02bc5ab8b5d184a07861688b4e80ef00240c585df008e15844e5807681db0ae427040779c06030c05f8537007200b4378848f04ce098c12f825701e601c44528945070622f42d7803d0e5e11ba038ceeb15c601c451e807595c6132456f872f16e101c63018bd30d220bc469c886700161b3c6f786d30dbe34fc73b8f151ca63adc5db8a69160625e41df88851c1e389437286e713fa1a345208e6f1cba206c71f843b09920b242de85b9076222bc1a38b76808f030c004818b017e14dc0168f1515c6148424781d515ba01dc6408c7f15261cc43b184b918fe039c40e8ae3091e030c05f8537007e1bc45db8add007a09b401c826304be095c03885e1088a06cc03a81e1145e18f4457804680ef2b8c0618009031602fc29b81d50de2123c01f826d007200b478a852104ce098c12b807700e20adc4fb84b9176e078403a839d0c7501de571818b091e00240168f1504c6097c03b800513ea12e40ce823301da307a1cec72f099107564528b8081db025439e4071807a123c1c7889900e101de6f7860315c6123c06180bf0a6e00fc3ed8cdd1a7e3bac01c802d1d9202ec63586f10d220bc40058e770a42394c75b826304be095c6788bd31a721b3c43386d3176e178458183bf110a1b6c038881100ea28bc4578e031c1e38943728159080637dc11f8c570a5e18bc04f839c80eb37bc378869105e2002c69c86cf10ce1b4c01e8d3f018602fc29b8eeb007200b47648e771ca63adc571826704ae151c50986971776251416480a303ee10f471f8b1912f21e045ab82be80e314dc24782db145a1bcc34b8445014602541cc8bb50f0d00fe51e84a08013062c571800900ea177c4e58071018e00fc45288ef0a1a1aa201fcadd04be178401e825704be2b8c06380bf007e030c131843b073a025422286f301da0cf43c780f905a214e4052855080e301d400486bb13962a842ef8ae313ea27dc56e8521031600e4131825f15ae31542b58077115e075473b889700e212dc0ed83430766178422d8b4500ae009c02686b50c3e11dc052809f07b2019c1c082a48767097c30d803915ae062c571800913ee27d403a85df139601dc0ea81db07d6225c73b88af18aa0f3c5e9856b0d7633c456e85211ca6099c3ed834308b62d1456c8c6b088e0ecc7758be7096211dc04a85a307b10ece1ad8d3910ce34fc58183bf1cee3adc00586cf112e37bc36981db1c7e1a2457189f713ea15ac35d8aa10a420d8c537823f128e33743c6878f10862dfa1cec43b0072097c0538539021603e4495885f08ed06c60d88ad886870f3c247803915c6097c1a185a318610d0e7758367176e2b743ed8039079e2f4c6788def091e2b8c12f834319ba168c618836686870d6c69c886700161b3c3698d3f16060efc01c8e531d6e099c1318e3f07d60d8c11f8c6b019a02742c18c39133a1a1a0eac8af15ae2b742478ae304be03442278ad90a5e03dc02b8a650a320d9c30d8039089e098c12f8257172605d405180a5138e182439e4175889e20fc5cd80ff012a317a07bc0d10072098c35a861f014a03da03bcad700ea) (q (ReplayFast.packedGroup 6 0xc245ae852703c102be0578a1d1c1e1b5442680f48257255c093c6b10ddd03d67648ae30a423adc71f84c710361b9c72e89fd1cde1bec52089851da61e144458def13d637dc20182cc81c70e0c0bd8e3f00720fac129856115c609444c68eeb02ae3b2478a852119e20d6c0058add00120bb47298eb704ce049c07a885d02f638fc01c83eb04a615845718251131a3bac0ab8f1519e20d6c0058add1ca6099c06380d118aa31ac1e780e317a634e469a86cf03fe04ac571898d147a1e3c516412b99ba1f6c33083bf0816380c30186df108e131c6f786e7110a383c712881b1cba1e5c2018df71a56262207ac00905da00e407a812b025e175c1ea40f5912e37bc678835b00161bc45e98d390d9e2b8c128898d04a6158401f8bb71a6a07fc3698add0fb6337473b885d02f638fc191803907d63bac0ab8ec91e2a148400482ed1ca63adc133826304be31ac26485731a560aec1df88850a0e262462a832d01d203d40788add161e178413682be824f2b6463680bb01a20b0462a8e7717a6225c01f8d391bde33745db86cf0fb634d40ff86d31a5619841df88850a0e262404e85d718fe049c1ea426d83ee2d020bdcae304a2099c131826d056e2b640bd872f099105ee0638ae3131a095c0bd8ade867f0fec1fa855d0e7a00ec4e381d3116e2e9a15bcae301a20b8c07b425386460024176825f04a60324023425399e20d6c00582b70de22f4c69c86cf112e37bc73b803904a60fac71f8eeb02ae3b2478a8ae304a214840048e531d6e099c1318ad918d6217426485731a56219c36982bb077e22142838cf115ba0bb401c826704c6097c03a8cdd0fb629a44c48c55065a02fc07880f3057d0c8e133845e857f11dc5688ada80eb2b8c4c6807485772f4c571898d0cc22edc03aca3d007e273403a42b784ce098c2648add00120bb401c826704be15cc2de845108320f7c55f83e503fa20e2136c2e301ed094e133826304a62b8c136872f15c609444c680c701a22b6412b817b15bd09b617180f684a7175c2d7415784a22b74133826304be17940ab802718c90946128862515b909461288ae4831722bc362400980122b940c5825195ba098c12f87fd18c907b656f87cb12e1078e01c825f0645075e0eb8acb0eb5069e297846c82af134c58f40d989762bc453d8a7880e3001429786b48033025400c405983fa305a023cadd08b601541ae8413163100260c5803915c6099c131825f04ae00240ab818b00b22b8c02389f501b201c4002826304be1d6c2eb8233012a0c5a0abcad918da02ec06880cd01922b5c29b873f01ba06740528b1913fe0e6407c80ff02922b142d7867f15be067444b8e77091e2b8c0ab80f70f2628d20abcae3033a0ddc247803f1bde0b0471f83a3034e2b2c3be414988b62f8a07bc2c912ae22b416b894681bb175c55540d9891e1584269866a80e3123c0ce84d90ccd011e023826d01ee1bc402c80090316123c01c8ae304ce098c12f8add0292158453583a7045607b417e8e030572009c3ad846518ca175c06080cf0a6e199c119877b012a20440aa807115ae03641c1852f01ba16bc0f1825302ae09420a4cadd0316123c131825f0cd6134c17e802718c9011e1368149008e2b8c07b818b001209b40a489f7056e07546f786f10d220bc40058bd31a721b3c247803f176e34d40ff86d319ba2b743958e770072394c75b826704c6097c56b852f07062c2c62a8add0fb633c478a8c6b0cc20efc44282b900ae0bf426d80771a562622023c0f70bae011a15cc5d70d690ade131825f0a320bf401384650a6d052601c826304be2b8c2b081ed074e27e42eb814901821d6a0a4c38308ee24ac5cf8095168a0524154426d8bae2b8c02c818b09b206741bb848f0cce0adc5718059031613640ce80fd06ee123c33380a501ee14bc15c803907062b8c02c818b09b206741bb8add0ac2029412f805708ea0794136876f13520aec1a284450d021a0c5da809508ee02d215dcae30072062c052805909b206741bb8add0706158412f805708ea09b40f2838315ba15845d8876f0552025423b892a85730ae409789ff01fe2f8a15cca53033a2b8c2c583c10c3e1e34408880f128e25140d78a4b142e2b7a15bcad7017e030c052853901fe03e401c83990ac22b8c4fc825f01e60adc23b83d9012a2e2215bc18f15b909b658c80630e8a24aa102c23907062ed207bc05903162b8c12f80d501a6031c39f8ad7040a158422785d704da0adc0ce80a501fa2c642978a6500ae03da15bc26d04c600e41ca85d7040a113c12f818b018e2b5c56e822b074e03dc29782b70eb608cc2ad806f078e317a136c5d7040a158412f826315c6062c247805901a6035439f800513ea199c0ce826d117e1d6c04a831684db097c102826315c6062c247805901a2034c06a873f13ea199c0ce822b0bae18a404f8232840f2b8c51d8312840b175c0638ad715c601640c5848f01a6002406a873f0cd627dc4fa852f06ee067412f82630072034456e8537072a282435a805703de0bf4102809f089e0f6c2af82b8840b098c0638ad715c627dc4fa852f01a21ad4247825f04ae18bc3ad82331022203c403806f007e2f0428988af040e1cf4102867d0d5a09b215cc5bd03f909b60cf876280b3016406a818b01a614dc2478ae304da220c440426d80b2031c62a83cf01a2) (ReplayFast.packedGroup 6 0x2422e803904c6097c02180ff008e0a9458c802706c2079422280950b22168c2604047814a010c16f826304be182462e40438b22097c023800908ba00e4131825f0b46010c56c80090b462fd2021cabf15ba317441c80a503ba063c3258b1906d100a6014855915b900a656e85db005200e417582630012097c021845d05d615c4272819b1406025418b8075028e040c420404384c600e4004845d04be042c0838abf00860f7a03acabf00ea00d4416402995ba156401c82eb001211741618029054a174c5614029805202ba161c25f0072002456e819705d630ac1c1845d0bb60f7a15fcaf30809046e56e8ae50bd211f408d85aa8577263c28542b784f617c42a28ac884db1b547018e0e84a701542aa835c84170b1c1054251854a0e645c3401188b602741728010848b0f3c1fe42318336037a084c109027d08be04083ff086a0eea116cadd0336231a105c023003a1c6a103cae310ea27d40c241e199f22f0a0c2c18515c5076e16a8928805b22b429440218042008c01641cb91ae0e544a141b38046007419841af8432216a0d5caef090e27e427b8ae483532a8c4668a7882f72c6c56b416195ca199c5cb866c82b32b942ac886a82af2b8c3af820b0ff21fcc432863a82a314ec19a414d8ba60e0c2d94133847a251c4708a4a825f312c5c88896821f229411e40f587062f7a077c8af1649039e51d82c280df01bc04483da815f009c1ae404385d62b7442085590266010c154807595ba008c0c88c5c80c711241f183dc804b24ac2ba83b88013018c1288ae3004a263c56e800905da00e4131825f015e113c21080750352210409988810aaa248423b83e9031e0c5c3ad40e386fe1712057c025001202bc0bb80ee815f2b8c0048add04a2009403180e704ae097c1318039015e038a077c16d045a29d2071cae3131e28f40718ade81cf263c1a780ef13b20d9a071cae30ec21f04604887f08860d62057c98f15ba0bb4611861d108e0c241a7822f070e23ac3b780af01c62b5c21d857901ce07743ad860901822b6a073c30915ba07944d484b1065e0cac42440e38eee12bc60f8057033a137c32840af8c3a23ac3bb8add105e229c09684a70eae1374087865680c7018c00482ed0072175c1c1889c80c72b7400482ed0072099c12f85e10bae038c0738be7070611dc5f883d900c6025415480f50bae0024057822f112e16fc56b80c30a6d03d629988cf088a0b441cb853681cf0e0c56c8251004a0024071871915ba00e42eb825f0bc22b8c4c782ed04c6095c07383d9013e02540a6825700122b74128802504be1784071803905da175c13180e707b2025407a809f15c6263c1178a7714ce23ac2a78c3d02a22b740128ae300120944071822f11d6153c61e825704be178401c82ed0bae098c07383d9012a03d44c7843d126a289c2b082f506ae0aa42c1812e82a325144578a4b081e054417a87b1164905462228ad905da2b8c154800505a20d645c48b77112627e421d857f15ae21fc297846f0c5e2c244038856829b251c30e8941087a22bc2228b7705b20b4416582a90e7a0bd4026803b164a07bc4e385470a26065445b81a5102214e431e8a7f0c5e12dc56b40af928e187421e80ae825f0b441de40e787d2175c56e85e115c6263c17680e7029a11641e284770e8a0f9c17a804d108e152c1aa834b164a00ec2a2806b15de035c3c340e7923e039a07acae3131e2a0c46983f903b60b24077894715ae22bc4e9843d088a00f43768b7681cf2b742f08c2b032a1114240884081c72b7401c85d704be1784176844f072a2afc62f40af8a662efa03ac44f08360f72016c44f18bd009612f826700720024128802515ae031c05d8263018602fc0168ec9015e038c6f78ae3131a3bac6358ad918ae3c542908e531d6e175c03a83830b5e1cbc56f80e7110208b427340e79c06180c678835b00160f3c5e98d390d9e34ac43386d30dbe2b7c73b8add19ba2edc3ed85e10cc20efc4428e0f1c4a1b940ac84031bee26246408c7f103a06cc07380e102c21d4456d8a4b059101d601c825f04ce0024128802515ae031c05d8263018602fc0168ec9015e038c6f78c6b1cee315c72980f50072031c7758cf106b6002c1e78bd31a721b3c0168ec9017631ac73b8ae30a422b747298eb704ce098c12f838711aa38fc1f5843b00ea34ac15d8cdd10ce0efc3ed85e10da60d8c4c48c8118fe2074070816115b503d64a38941087a22bc3018def1dd6380c678835b00160f3c5e98d390d9e3c54571852115ba3adc03a8d2b0576337443383bf0fb600f42f086d3110a1b7c7078e250dca05642018df7131220740a887c481c72b8c4c68add02aa229430e88471022204c40587930f2a0e0c4a2822f05ea0a9c22081af03562b7c3d3862f05ee072c10340af8a6e18ca012c0e30012009456e82ed160d00960718383004a175c2754025801202bc118825115be0e0c0718add0072099c13182570bae2b8c4fa85a90b5e123c24984910e5e14cc3378b15116e2fac0f98024815f39dc3788bd319e20d6c69c8d2b10ce2b7c414803904be2b74071855517f6380c6358ad900161b3c1c181571e2a0944729826704c634fc22f85d7092612442d785390e5e310c3308695077e102c0578ae305c603da057c3eb0b7202bc3e98b57048a2c4c4cb8c250a5e000c5fc8b9f0892))) (q (ReplayFast.packedGroup 6 0x7dc0f98ba087831cf41f683f315110efe0418bdc876b142418043b386e6219a1d8c24517450c9602a832485830b043e68cf11219097e5d2825e81b31b3406c42ff86d20dcc367886705fd029e0538adc874728ec37943a184220e821cece2710350e5e713883c872b389441e426d943a09b21c7ca1d1c210e36442826c87032214708437d9aba0efa1bbcd5d17150d6e1ad8d3880170d6c00542f185e234da1b9c2f11a710da6178800a86cf0f3c2c94363879e1a42160c2c10b2504a60948adc86c3172c56e43598b562b7211fc5f9047d0d5e5f68adc828300340a040f381e62b7218ec5f91311088e111831c83bb077456e401991be00621aac46d15ad0c2e548897c80630c2c018434b8bae087c1cd80748303060456b42b788720ada0d9c2df036505b60b6877e828f05e40a3434792e626ec4a5434593762dba1a1c8a111ba264219fc73d0a050cb61798cf106b60cb2198c8a511c903a618380e881b31b3c06c42ff97960bfa06cc0d905fd0cbe4528a28865b34e4433421185821a42088c111111e0bc40058adf1a5634dc36786d310ce0bcc6788cf91786083c1088d5e85270204090420f96ae23dc5588c5082230444149820f06123374457832d0d220b04635822d15ca1efc603432d95ba1f6c5e18cf119f1083e1078cf106b50a4e6b384ab0526002c3678d2b1a6d0a4e678835a842334fc6a5420f9a72083c43386d2841f002c69c86ce8223044434882f1001634ac69b86cf0da62f4c43341c38702184a088c211022233c41ad411199ba1e3c10c820f001634ac69b8d3f0d9e352c3698d5f16ba09e41608c6b0b8e0a4c1e78c5718da00f466e8add045a01541968ae50222084c0e187b108e908465e88210865b012c61c83988423359c255800b0d9e34ac69b420f861600c456e420d8422083410783f0810f2b640498087026d04c6271813106690cae2d28bc90e7d0c8e0ca81ee863b067456e829108c90c5e640873518fd0c064ae823c8117022c15442a18542118c1be409795b2015404b42fb8ea20a9a173ca370c1d0b1e5718a3b0f810b0e40e86110c0215aa081c02302050a0656c80550601085e03e808d071a085c500413b95b202ec149813a84c70e0c38d425f8fb62b7212bc6a71c061a82116cadd00aa1564116421595ca0b9c5544205854a00cc5ec41e3862217ec29141dd80aa12b20c0c8050a7d051e0c08ab2828b16842c0897682830854473411192e6225a083ce030c061b7a081c01d05be30a2056c56105f6140c1ae8add06c2044439e404b81760a4c10c8be5013a175c22d82df015a042c154814500960502074c44f063903664338bca80ef178456e40758b5e2d842d64029915e0c1c4cf402791d61a7a00fcadf004e000c0818ae300522b944c68add04c6095c12f8075003e008c03b80f2804f2b8c0138a3d04ae2b742a3851104be03cc03ac03900121174033402795c600a4572898d04ce098c01c802701b22b74004845d04ae097c083810300522b94571898d04c601d441482570012097c15a86ab01d2263456e802300ee03ca074c445028e2b74026801d056a0bd439e803b0ac201ac51780e90e7624c4239414780722b74004845d04be029a083c7630c7622dc3b089c701e607dc033410384ce009c56e88ce81b31cbc54289de80eb01d456e855501b2002401c807508ba098c12f89210086019a06cc30900eb01d42b08add0012117401c825f05ea029a03acad7004e098c13385d70986097c12b8add15c600a4572898d007e03cc00480bb15b225bc4ba80bf004e098c0818075115e0b6c2408a2f151e27744098795032a185c3a18a39146612543ad8adf116e03643fb858e82072b74131825f05ca0b7c29c81950c120a02013c02715b903ce0548a06818b2b8c7328e6707f625e44898003067d02be1fc88d511a20dca053c5e100cd01de01f88810ac222bc021876f055101d622e8a63012a031411c40278072002422e825f0bc2019c12f8027091e2b8c12b82f517ce15841c7803f0a21019e2eb80ae804f33c40818c6b15b200e42eb8d3f04be00243ed85e10f1e337417986f1176e2c0c0138107028e14e405280a7183e025403a873c804f33c41ad800b0f1e0bcc69c86cf10ce34fc03386f1176e2c0c1df840b143a097c01c80271e2a2b8c0148ae51d923adc00482631cee17842eb848f1ca6077473b85e10bae123c04d809500ea0aa403b80f283bb077403b82f483bb01d42eb8205055105d62af8b26828f2b5c62a885d047d042e04a806f0471041e22e82e50216041c55f84450a69040e01c80110d0d02be1c18b9e80ef2f9c4238def00ed01d61c18bf480cf097c2f080390bae002422e81e3012a05d462f80a505be0a02013c25f004e011e2f08adc804f02bc03a8047004e1584571802915ca1484764800908ba095c12f8067000600741b88103004e15842478ae306ce155456e410380762b74587851103ee159c3d681ef0a9e22bc49e819d014a14d415885d71cee0bb407f89a7096a27fc56b8c550ec62b645cc85630685019e01c800908ba11dc03340af8f962b7a03ac02715c6158428c85f480cf168c35c404795c6123c01385610a320d9c0148ae50012117401c825704be268c2a38add0bc214442eb85a3173d009e004802700ce00e4131825f00860bd422e85d7173d010e4788adc804f) (q (ReplayFast.packedGroup 6 0x1cf2034c48103cd01762a7805c80c30a5c02b82fd00e607cc0fb8009033e20a4034872f01be1cf456d8005010619ec3ff819501e2018407440f18bae1e1c10f80e9888a12044d440df8e5e0a5c02b82fd056a2b8c0cf818703362b943b1898d0f460d0433985b706661ea45b8406980e61d141dc83bd05a21cf454b80690bae1e1c10c40178aaa037c00b872f0bae01d410c401780e603a4168873d056a00240cf874515c6005c572876305b2061c08083af01e21a8c3b58185122a231419986650b0a0d02078c29700ae0bf429988290cf60934078410181be175c03a821881e3175c0ca80950f0e15ec10f814508d2148a00bc057002d03a6039874500120ef41dd82ef0aaa20a422a87a5116e04340cf829700ae03a417e40ed8bae08d2074c72f0cf614cc2eb819501d2175c04a824d00fa1e1c234857b0b02148a074c73d000a03a43ff839f061e0c542348747013608e206fc00900e61d145718187150a015c06f8ae51186067c07682d10e7a0ad461b8759092a0aec2ef8095125503b62fe83bd0b06233a06fc29708fd01ce004819f030e0a5c02b807309e611d4572856115c607544c6803f066619942c28340811f1ea42594073852e015c256402595360cca004c0091021005e14b819b01bd002604781ed15c616e42de874503ea005c14b88290012009407883af00e6263457280ed131a2b9414b8a19025103b65e088af0ab20742039c5470a2628a445781d0804b015c1dd8327064204fc4c684f115c9002604781ed15c60094414805701da020c22a87610202068437b849b15b2001439e806900e6118400484ee81db023c0f68ae30e8a07ec0f981f7002e009414b882915b60eec12682d9041203b44c68999172a2b940d681010d46292c09440ed8e8a09341048ae30e5e089414b882900ae12ac08086a30fba14ac337828501da0a5c02b82f7052e282c09442f79782292c5eb80de81db2b9417b8ae30ac2294c5fd80ed10c90bde5e08a4b157208642eb80950ea5088e175845b169507465fd8b78827f144c4d4410188aa11ac45b803d04f20742047c811002e2b8c14b805703de06742798ae508ea1ec42b08829131a2f0404284ab14962eec00f86a308d61bdc194401782022b8c17b81ed0e8a07cc0fb882900ae00e42fe8c27027e020c56d80170b4e023c24988ce827f1cbc299829700ae088c0d086f7165e04fc002814f0e790bde14b80570959052e4ae829700ae120c37786f715b2052c05dc0bb027d0436086891c820304040f685b9052e015c2aa84ae8447115423588b70ec22182104c6f715d2024c56c41ed8e8a0a5c414805707720ef42f5808305a211ac39e86f7029e01a456c8461027e0022080c29700ae12b2074c1a1165d02164c98a1680db086426440258202009414b882900ae2b8c03681890f2626ec0428793105213cc3a2847d05b20bdc35189e30a922c3448389c3086a03a2042cae5131a02143a2847d05b20bdc35189e311e6153a042cae5131a11d40f78561033a10b425086a30c5a243c488865e80db2b8c0808025052e20a402b82b700da2b8c14b882900ae121c111872f041101b657281ed03ea1d1423e82d10e7a088c39785b90ad20bdc3ac86a314962f042b08bfb15120dbc224847106be021403683d104321e1a0f6c98d08ea07bc2b0819d144e2ae40f68a4a894326344f1854f145e26d447941ed8d460bda080cae303da17f446740f192ba0a5c02b808309061bbc07881010dee04fa012c81100ae0a5c0128ae5090e20a457182230e5e0822111cbc50771082614b882905ee15a43518759149604a2012c025091e0a5c02b8ae303da20a417b80830d46082435183e7185612bc0ce8561142e293a104c3b90e5e16e42b484af0eb2158452741ed9052015c249849105ee020c0f68c270b4e149415241ed801227fc0f6408f984e023c15241ed8e162b62012c4a500ae0824252829700ae2b8c25082b71342289c2b081e508ea0bd45fd81ed08ee07e40fa80830772009456d84e10b7201b4253420988420a5c4148ae305ee007c0aa86a3095e15841048bc105b6292c39482b31572088c15244af856e079423a82f517f61d1454484490d7112ae14b803f0ec228f42b087b70a5a11d2250c829094207b43ac86a31495129e2248862894b17f446744a18b1e226a243cadd0e8a13ca23ec829076e0bbc397867a88db359c00f420198da0b046958d331a8e2b7c56c82010eba18445b34463905e1934377445f91a629e222cc38b0852246a095c14b0255115e30188fc88a3351c1f843b7877a24a41db8ad7010610f4414865c888f021459844438f2628a221fc829155d1056457845d082a250221ac55915b901ae0fb804d00d510862e485b90b650e066fb8380824f20a409342a7854e26ec446876888372b6414c8ab6882711141fd836e84fb17c413e414d8e5e2a140a641a7834e2b5a207cdf90b2d100e21e84291291078e29981e2873b0e741ffce031c150ff601882a486770dbc19d43fb812a1734125823887f3056c23843f58ec22b8a1f9c56103ca18621b3c3670f9a33c412243f19a560ddc69f8ba287db1cbc54285ae87b70f6c56e43e595ba015414c81e487bb2b64635885d082d0076227801d05be038a1edc3e907ca20ea1eccba30fb50f3e56c829d1175070621d81c0879715842aa8a2c878f) (ReplayFast.packedGroup 6 0x148475b87db07d60e0c71f86031c063bac73b8def1d92086403b81130312004c78a810a8227263403b82b70432175c1c18bc1030615840ca847517f607d43a28413125604ac620410b911e0da41ad86cf1ca60ecc36986df098e1b9c4fe86fb02e23b8c7698985148239bc72e88fd15fe0094486824518d6012c62a4025974a0092009c5d7070612544a0845d17ea042c053873d088a2e0c01d81ef0f5a084c0ca800d89020034009839915ba22bc10f809b060e1e1c4a08bb508ba0f54089835106a60cfa095c09b090104a6140801e81fb04743b287c91496301c51e8ae2800f2b8c00387c90d46238414580390501001e572898d1052002408e829100ae292c11e812912e618d44e18941031219a44808903178215841158475033a07ec4f3816101fa14bc3c680070ec504a61408038800f1fd4003411d8f8e1e4c4d2410d95c6257415381870cd21bbc3ec86ab0f4504261438b48810f351c0434101854a065413581ee8013002440740fb977a0e5a078c1850e5e3072076c95d01d322941a340df9476152451440bb914a0c02012cd3f1a8e00941be40b192ca115a043caf5041e0fc2022cdf7008901ce5d28450802f068400b40618336156417e405f830e037a022c38f073900966958ba2801701e41fe4009801622940048957004a1bdc385862301d100960048957010e1ac40058025069219e44bf8ae310f228ec0228b63148a0a8c13288ff0d8d01165718a9511aa0b5c2a48962804b20a4327814a80170e0c0048957008a002c37b8701024e188c1868187085e2c045268ae2801701140048957010e1ac414b882900ae01840bd8187069219cc2db833300160d3c058400b905200243588057052e0114030817b030e255c04383490ce616dc199802515b2002c41480090d62015c14b804500c205ec0c38957010e0d2433985b7069e0cca005cc0715ca114c00540458012255c02286f70e161c04311830d01d2292c5268ae2808b01cc0588045060e2b64039800912ae021c14b80570a86017c2f18ae511a2153c515802504b6024c05d40458012255c56c8453052e015c02280ed08461f52076cad90e710116004895715b201cc22988290d620a5c02b854300be178c11e8ae511a2153c5158547008903a64ab8945040502c656c800912ae021c14b8057115e064c0c5834915ca19cc22d85b701620ccc571801f0836263409c83f3007d02c656c845b12ae132c12d4025830e1ea4012409392ae20a4095825a80e700244ab80730dee1c2c09386230406061c52b82d705c62b8a043c1a1033e049a039c087115e2b64299882900121ac4020829700ae01cc22d8ad880e7024c0f980730239024e14b8057095901ce0498b5b00e604da043cad9010e0c442fd8738810f00244ab8ad908a614cc41486b10082015c16480b103e6021c29840b1852e015c256408795b20a5c0498b5b08c201ce0a78b6a80bf255c56c845300162b62020c03d008205ea022cad90c362bac02283ce80170bac5a5400987060024214805f114a017c00581f303ee002421e8057112e08f422e870b15d501b64e2835480bf002c3a28009087a0a5c4148057086610ec036805f00e6064c4578009087610e459f843300161d140f9843d052e20a402b85d904622b9404380b101d20ca413340e98bb2064c457874503ea07cc14b8057043205d420984e113520edc2da8561091e01a2043c9a100ae260c4958ad9012a1bdc2228659188201a2036c06d010e1bdc239808312ee13840b28bfa810f0ca4133406d852e05d4270806c80e7002421c843300161d140fa81f9087a0a5c02b823d128a117438585cf07be021c16f873c80bf17f4004843d001610cc21c805f00e60a5c02b88af03ea07cc074855309c2132410c40e99352086418d841280e707d40fc85cf0e8a01ca06fc19f0049017e2fe805e811f00cc6014073847a251422e870b1249017e0058009086610e42ec829700ae07cc0fb843d00e6155423f8ae5115e268416e874503ea0bf44d4831b06d6017c1b78019012a092c571850b0b4a17744954073847a251422e8b9e80bb08f44a2845d173d002e14b80570016017423a84f30ac22b940ea8ae280c303ec084405d80ae0a5c256400b801210f43ed829700ae10a4219843908762b8c030847509e607bc2b08ae5033a002c02b829700c2146c23a400b9dd6263401f8cdd00ba152c78a8057052e13cc57285211d9211d40b28e7719e2093c75b8d3f1c7e380c6f7800b18aa0d8c67c8bc306b61b3c1228ba503fe1b4c30186df098e0a5c02b8d47158e2bfc47e8bff1c8e2dec57a875d13361a3c386832880c32b8c678800b0fb6002421d8c5506c633e45e1835b0d9e10a473b8439086637bc21e8e3f052e015c030829700ae12b2030ceeb08ea13cc0f7856115ca06744c6803f19ba09145d281ff0da6380c301854b0abe1b7c263805d1e2a180c7018def1c7e093c69584f9158e2bfc47e87b31c8e2dec3ae8d3f174501764c6882900c2064c45580690cba1a8c02e8a4a80d3067c047834116d20cca030c9a11286289c4ee81890929005e0cf846a801301cc03081df0ac2005c0f981f70012067c020829710522b8c06f872f00d2077c14b85d712160862034c73d15b60014041867b159a087410f855915ca075403440df80e61d1403081df052e0ee41de82d101da)))) (q (q (ReplayFast.packedGroup 6 0x1f2c053813908ba027c4a0879913c501763e5829103ee01340f7819500760dc403586750a96157c5c187930f2a175c24a838301962c942a287ad13c608643cc809f125601743c3406d889e1564175806c80c32b8c05a829100c2268456b82790bae10ec01e814f0af2007c08b414f95ae055401e843b04f204b602380bd023b04e404d8095029d02f633a85130a210186148862515ca0184029832a816f19d44238ae2816b2b5c10187930f2a125456b84bf016e02f44d085d7007a10ec1c18291008e047422e8c11082a25040f3821913c6284c5718a59150a02d422282a9067a000c3b18c46823b2b5c053804d0cea07dc1b881ef032a032c1b282e50015032e1a88164817b1e3c572855905d6176c065844f092e02f413c40cb8c4a2b9417587950f2612540ac89b1023a059402981690e7e117415889e3128102de10187950f260fdc06587cb150e268422f8aa1097e0064571812d016e117422d82c9128e284c4a688f502f502de3ca879307ee032c4d0803d0f1e05fc54387950f260fdc3e580cb13420e0c22f85d7007a1e3c147829f04f200bc0b88b9f016e05e444c417f814e00bc13c417b830a06c442184bc82f3027c29d8545112105d6222806b0551008616f802081972b94312819b0ab205d4572862502b2122c17588d302ca05a422e85590ede16942d1819b0bae190400c82970ef6032c495417585fa014c195416985d615641ae891f179d05962408415123d02f6572803d18be02f40c8864082c713f40d2401981d200620aec2910461006656b8019083d054e04f8250823300f461d40d78d720fbc1e040b787ee297200ccad70032007c21d8ae3024e15e401e8259022d006673b8eb70232234c56b80d715c630f40b48165087600f40938a85070e09e44d0871900ae0a442eb861b003211142be859f016e27cc23782d901ce0cf44578a28823305a406b89a102ca1c64093811915c63adc542850b153a16742be859f02a605940b48ad701ae049c4d0859d0522167c08c803d0b1a09e4023802f15ae10ec05a8079029d054e73b8057016d053e0ae82a88233268438c87cb029d035e0b489a102ca1c6473b8ad700ae1e4c3ca8495024e16345718eb7150a142c54e859d0afa167c0ba87930f2a12544d08ae30b3e16742858a850b1a2b5c02b8279007a05c452e809f12561e1c21d816304ce09842fb85f10232054c06b89e482eb02d405b861d108e2fd419f40b798ae0d8c66e836706e61f6c6788245174a07fc1b486cf004a102c0838e3f098e394c1f586e713fa14847018ad71dd637bc30180b708762bfc47e8c6b1cba39bc52089850dfa05e42ac819b0d8607ac33a817482f33b247698ee30b0e133417c892f0ada3b7c7678ebd13d60b345bd823f190231fc54983170e66099c130873110ca011c3b18c4704c609e43c1417588ee17aa0b8cae30a9e1c4443889d308dd00be0fb86750a2200bc2a382d9044d05a602b8ae5052201820b2c16504462b620b2c007097e2b5a0a3cd53028e35420a7c8a50c3a0cbc34e896f0e1628fc2088821103d04de09b873c829738fc1f5841c824f049c10c41459512138439e8081080e0ee209fc95b061504e61c18477125504de6248ad6825b20ac51c85c0816f0e0c18f8c390022120405b40b58102111c04a83e9176a02d2093cad7003e1cda08ec38305d615640308063053e140c2708bee821b015c2b082fc81d30a4400380570461038e00380570522018203ac29104f2007c10c827280db19d4071405d81ae0b52003c0e90f921f1c003805700ba155403685fb076a04b422e85030cea07cc033406d81d20e0c3cd848f000e017457287c90f96086c2eb807510522b8c39785550f8e015c51d820701fa01b4297810d0a0619d408e81f309522e7a02ec0e90f921f1c0038ae515c6228c5c0856100ae140c0f986750bae0e0c4ae8127023a0172036c5d715b212fc04e845b053a182c09b810300da111c48c860c81d303a409c85fc81170f940454139800e2b942eb83830432007c1488ae304e60a041f682790f0903a65728007114a2b8c5c0813f01d2113c02b8138823b175c1e3850281d3002400f800712ba269408e818901d20a0209fc00715ca015c05d889708ba2b8c0ea81398706175c1488b830c362e7a095c2571c8d04a60bf81a6824f26340aa8189054d044e10c80390e6d03f60bc817d0ed9024e56c829d0fa901ce69f8072811b1f6c5d2407d84220ecc01287da80d30bec155405f9026289a003c007003e0c1c2ff844f0f69004e3e58be8800f001c02b801f0bfa086414882730612155425681e50c42233c61381b90a6e112c601844500fa02343224007800e002408e806915b2007c009841b00be024a034c0f712ae1be438181270d0a061c5804013803e002408e80f712ae1ac402b87650f920a441948b010df2118a003c29100122b9400380fd19ba1f6c1f583831c7e180c701811d1dd639dc6f78ec900ae044c0b4801f043201dc67882f306522b8c75b852100262b94004800701fa044c3e4801f15c626342908eb700ae0ca44d282f319e21f6c66e85d707d60e0c71f86031c063bac73b8def1d92286c09487c90d4605a44148a850f3201a404f84d1125609e43f3874511f104a678a810a8027004c78a810a8227015c0048ae5000e03f408e8a4b15c604a466e82f319e2) (q (ReplayFast.packedGroup 6 0x119c0ba813a8057038c01b878f15b20a740238005063e00ac02a87930f2a01d457280131e2a26342908ec9087600f43ed89bb1dd6250411e845d16b603c404f80910dc611144f480490a9e0aa400082d1054a039c0ca8a6b145d01d621d803d000a26ec2ac822d13622b644b989c312821f2435f82d3115e079c074829704f22c4431781370a0500fe572873f042a0a9201bc07515b2038c01b88ab115a2be413c803d052222bc002843b03ce00fc2ac89b101d100fe572898d015600fc01c8219157201dc065819d055205ac14940ab84f200f400282910072227c03b80cb055101d60718037115e09e401e8005087601d40a180810072048203ac03d0876079c18f822d15ca26340158055053a1cf419180f7054a039c42f8b3d145a063c535403799e2038c0028eeb1bde044473b803701c62f04002819b0baa01d411e82190dba08b456c89730d6a0434148407581c62f042b08005047a10f401e8075131a28ac4eb80e705a209e401c829100ee227c05e4075807a02aa01bcae51d921484009898d14563c544eb8547007a380c66e82f3065a180c3ed86df006e038c5e08a2b000a0a745358195005608f421e80f701cd00de56c8c6b12e624341c182c9047a009471f843d15fe131c47e80e71d6e2ffc1688e4716f601cc10c846d04f20a4403a807704fa17dc5dd8037028a02040ad812081ef0c7c45c40ab8baa066c148821902360d64055813081eb17bc13c40f1902e180c6f781111c061b7c66e888f05e60dcc6788c57048a2e940ff8e771c7e131c6958eb7004a2bfc47e8bff1c8e2dec18e8a2118d903a6118835900a61d1a072cc570345038e2fe8074816f03c431d40b588522b4a046ccf10946180c352406d8ab219d201fc8ab093100362e882a0800b003404684850009007e0368200800b023400680b50b4a124424985fd000a14e439b4005803e2b9405a8ae315ae02dc5428785001a02d42fe8ae5007e045c60a8719000902de046800d0922124c56c89ff050102d6046800d0922124c2eb8219003e08141cd809b0a4a0d2c1d6892a8133070c1fe408d801a233c2fe800c809f013c613408781320c92025c11f1865010e209833880831ae41f78040807f038c093402f86c633e45aa8417011a021a006c00d0033056457286250522086424587fd17920a92006c019001a1e3c6118ae3147a263460383cb007a22bc3b78219005e175c21d811c80332b5c00f800d0f1e0864140838315c61d8451e898d180e0f2c173803f0e9e22bc455876f14a62be44d280e9108600bc2eb801b15c62e7c09c82a908ba116c04f81b31276187c31d8723003100be148804280332a2c5488af0801b0a442eb8077016a0a4400f828104320e0c2eb802f00ea09e413e85f715c62634025803d087604b4408800d0ab20bac1188afd07b620645e6400d805e012c14880190bae00341c1801b00ee2b8c6f785211d6e080c73b82cf05e633c41f58e3f0fb6337478a8eeb1d92380c08540b595ca18942ac87fd0e7e19d404d813880970e0c2eb829100ee00bc571898d009601d42fb8219003e09f41018281114a05540ea8a3b027e211c05b869d1022294c053813908ba112404f894516221e9c317844108ea0c4c5b68726805f006410c8291070600bc2ac82eb0ffa2f245fd80b4805f0064006801f005e02bc73b8ae30a423adc6f783830bae006c1488077059e0bcc67883eb1c7e1f6c66e8f151dd63b24701810a816b213c031c06309c203d2057c5ff022d00be00f8281005d01ae0be8128805f1dcc571806b02a9008672980b4801b0a4410c80e50706086414885d709d2175c0a78291043200345a2815700420acc0ca8a4b07861d343424021815e0084457845d15c601dc07b829100ee22b4457814f015e008401e827904062b8c4c6879313c60b5c1588947005e0ff421e8b3c81ef070405e40e595ca18945e487fd0e7d0036010814f00ea17dc057803d0522007c10c827d04f22b8c4c685d701ca151c03b804103b2307c45b8195048e00344fc81b30179039613c8291177614440eb815c808307dc0ae402187062b8c0a78ad710522dac3588725052201dc02082190bae2934072844f004201bc0ba40e581ee11740378bf502e902be5718a95015e080c3c240bd888a00f44c682a90e7a05d441c80bd0ac21ec408282db067100362eb87930f2a0b5c006803d088a210417682df0e220aa40ba8153005e039432141538562054c342406f812a01bc3c3415d8782156a0abc45d089e0b220a7c281003d01ae56b8ae3131a1e144528a3b1702257432a813f16fa1a745298763189a18f421f806a822f113c18387b4816b1c5472e83ff072d01b6640874118fd01ae437854e80c30c1c39c405d84f21a5a00dc09507d224aa00cc01b0522006422780a68037006400d805d019601b411b405d803600640368ae500c22e0c02e81d515c5006603087cb00d6007c14080b51342032c4d2884500320012077c3cd1081001641487cb0522007c140804708ee26842eb8383014e04e44c1845d013e02543cc861f05521c8c5718005150a14bc3a8875f02ae292c3f886d71289032e33a85610a26289c30a80ee816b0a4457286250ffa0caa035c06105221e4c3ca8331008e02d42eb805d00d502d657286250ab2176c0ae82f500a604e404d873e80d71e4c3ca8495008e) (ReplayFast.packedGroup 6 0x4644c58547145e158404c805984ba03cc17a897b00b10266012829117b502060128279035d003e011807b0016003c571843b007a0adc1c1898d010202fc05485fd167217dc12e85d70b661cbc04c81950e8622dc0b98079145e14ac2b0836117720b641b6833480f32b8c21d803d056e0e0c13c854701ce14445dd827f07520ebc270836f00f22b6a054c02504f206ba040c02505222f6a007c00f091e0e0c04085f70be215dc054825d15c6211c17a804707b6098c07c8539014a17ac60f40a9804a0a445ed408981660aba040c02504f206ba007c07b070612fc04085fd0bfe2ce4007857d13422b8c2fa8561011209744d582f5008e019c131845d05b202a41638539116e06543234089804a0a445ed400f804a02042ff8e770bfa3bac0078ec900f60e0c1f58e3f026e002c66e850f18d60b041b987db097e359c2eb85b315c63adc3978d2b0a42263451d80fd10ce34cc06c820719e21cac5e58e03020e243426384f907e202c437489fd0df6037c17c80cb0b0e3b8c5918a410f8622247298e4712e6212c44b80e48103009413c81ae801f01ec1c1800b04f212fc2e9855905d602240638ae3131a05340078539018217f42fb85f104ba2e0451d89d105ea15bc09f8185151a206416c88b7128a02a421e83bb0102038407582a903b2138422483748183009413c81ae801f2b8c4c68197001e153427640a988ee24cc10582a8811300941488bda80f7009403d8b3904f22b94312848d091614e4148827080ff0e0c13c81190a7600f415b827717b60a6c0ed82d505b217ac0d2407b804a09e40d7403f88760b5403f83bb07720b644f8400b815222bc10c85d70522002c01f88a515c626343b08a95147a091c4e089f905b201ec0ca8c1f12161d6c11980c1088a04ec154843b10bd01ee01280a900620e6408d85f10bee00fc0058ae3152a270416c8a3d131a1d8412389f90432229445785d70522033c0c7814100f60fec04a83fd0f0e0b94121808908260f842f3844915de14ea0a0c025007e08643f680a9115e2b8c08d85f70be2002c452898d147a1d8412389f9152a270416c80cf031e107c22281410152002c01f8ae3147a26343b0824713f222bc2b0876f03660aa20a0c501056223541fe83d710b2251a09dc2df02760c0a067c41f04321fb42eb829108ca242c3ad83fd05ca307c06780c108260f5c42083c317120e9c42f850112b223544a3413b878a210208dc02504320a444d640a9804a08643f6800b007e046c2ff8ae3131a1d8451e80a911aa21644a1411b804a086414889ac815326343b08a95147a1ee443889c914fa23444e6867080f311241fc400b804a02a41488219001616644d6400b870602a403c82190bae0a440a0813b0bee15dc0a18025027617fc05485770bee00fc1c182190fda12fc5718a3d0ec2123c14885d70282046c423801b07b624a416c863d007e27e407c82910432002c0d9819518b9050e21d8031028607f42f54143983e06540c782a5090203e442f82628277009410c8291135904762af813a815300fc012829104321fb403c8ae3131a1d840a18a85171a0b640a2814315c6009410c8761150a2e3416c8079052202640ca8743023a0e9c054857d04c505162fa8a7d135a22bc21d80990afa217c3a180a904c5050e5718a3d0ec200fc4c6802500f208643f685d705220e0c31985ad028217dc39789c10c760b644fc8143007e2b8c51e898d043218cc3b083830bae16b4397863b13f2270416c85f7028201e41488561087606cc04c81950e860f6c1d380a90fc9050e53e81d5115e10ec0d9809910be06543a18c1f015207f43f2403f95ca1894246829100f21ff401f41418be216f42d7413f83fa305c23b4059870624a402c826282770a6c48b41378422143c63541319dd6161a096cee30b35046e4b981550f16187408d8791137504a648582a8824f2dd415f887682433adc3eb411d844226b208dca43114a122208aca4b0f71044e4578a7c804b0094571410b8e7a2d4415441058fb60782080c0cb05f101463ed805081d33af407440f79cd6103207ac4c51da903c64c286fc81d3261476a40e386d21b3a06fcf150e11036e78a86c081973c54359408b8192022a05ec10115b902662408098816f156407440ab97ce032a048c247016d006600c8adc80eb0a7c1c440238706108200ec023003901b60648140804f1f44013405b860a070a028c3a1178501264c68a3314a228ba01bc4c70dd1009620f8025000a00dc56c8b6f11ba238402880050091014651d88a50a9e1a64514815501be15842478ae5055a17a460082150336175403687470522242c02d823a809317f40894037804a001403a829d004a001418f8be7008e01445d681dd06322ecc29b844b04820aa42338081114a0c0411e855512a610f401b85230be617b4024814480eb08b457281550f261e541a284be8093113411780db04a500de0df81bb022900ae01181c0804b001401b87930f2a009425f89731062270a012c60301c600dc3c78cdd111e0bcc1b98867007a1f6c3ca80050f2626ec6788eeb1bde044473b8e3f08763adc03a8ae51d9214840098f15005625cc4e189411c061f2414582d3115e1b7c0418c5703ce131c07a824518d6009457f88fd17fe391c5bd823f0f8a0a4403b402b95b20a74023802b15b210ec01e88af03ce))) (q (q (ReplayFast.packedGroup 6 0x8b40ca8a6b0cbd012e025845b0a7a015449b879f01ba0a042eb809d079e12040ce8251088e02b43648a22801b003402a81af04f60a2414c86eb15ae24dc06e8413022212040ce8c4102331b24018411180222c5a05cca390171043e543801913422b5c34d81a90f9e1f82082c5570209041e204805100e608fc6b3800519dd041614a8bfa820308641488afc81ff0c1c134883f033221f40c688691216071c0e2882681ef29040408b2301db1f5c76f80ec81e708a407c807f01ed03b637f80f301fd039e07d822901f201fc07640d195220342043ca3b010d03960728edf01ce0be207fc0e701ca0be200bc0170c3d03e61f5803681ef27f437d80f681db27f452080f8810f021c452844301d903f659a86ff01be0be4065812101e503e659180f101b603bc08040f781be29041e48b2301de032a07ac363020a2b72079cee50261036e77180da81df3b8c09840eb9d7a1c4a073ceeb1739037e77580de81cb3bac35740e1943e1b9a06cc2571c9102de5de8e4880fb02dc56e406d80a201f201fc5ff007d005600a806c81af051c16140d192be28e431b40cf833615642d840cd8bfe292c4648854818f09d414640c592ba043a061c37907d603da01acadd0ab200d2060c05d0c6102d618380b4817f0b845a540b596ba02d4124405180a22b72027c0cd009d02ce56b8b5d04922d9c168871f169d029656e8cf1014902c656e87db19e22b5c56c885d18d633746b38c551a56068a054ce5307d61f0a052c7db0761028e729814a803f31b469f8c55048a34ac5d18ad7003e0c72050cc7f103a18440928bf28133116c5c28b9e8047008c56b407995ba31541b18cf1020a00f412f8d470eba34ac03c40238d56008a04ac73f0c5502260ca8a6a810f1e544548a2881031c3c46c407f87d6222203dc55515b901e601e83d880cf066c14885d512150176183805301aa1ca202dc371108101664b9889680972b6414c80c9010d010e17880e280831c3c215403f81a2116201ecc5507ba2b5a018c8c912ae251a015cebf01e9009607886ff0a423b2a011c71d0c0d008610b82a8801f0b645718761150a13ea005c00b19ba00942878c6b05821f6c6b3800f00e633c4486400f807e009400588a5004609e41488479017e01042c48b39115e00ac01f8025001622943018e031bde044436f8d6719ba143c63582c1026e0ecc5e58aff143e008c571803104f20a4423c80bf0e7e2b942908ec9008217f477585950b3215dc2c485f10bee2ce420f803d001e2a5475b88af091e12fc07c80ff009607d40fc81f303ee083402c84130086059c1fd83a300420aa41e0818502be06aa025cae30a423adc4e3816310a20314010853506e2010a015c3fd014a028c48589c700561cf2021c7050a69008673b86031bde2dec6fb83950dd227f437d80df05f2032c2c38ee31646290401088c911ea251a020c02504f206ba01fc023091e003c012800b04f212fc01e82910432175c3f68203035e11e42fb85f10b2a02fc164845d12e6019c0e981d90a8e028c5178b8307fa2c6402380ff0e0a0f5a011c00f004a002c13c8023167217dc2f88041115e2294456803d00622b8c54a8625131a0a442eb8479009601744ac803f00b607cc0fa88a5115e1d0c0db804280b70e6429c81f703e607e40fa82e50d962cf408f809507c211241fd8a88807f003c012800b004617dc2f88041115e22b44528ae3152a18944c68279052211e4025805d12b200c401e816305b2016c4598b77069a00fc0f881950731012e2eb803d04f2232446b82d7056614e436582c505b2058c0fa81f903e607dc025873c80bb008c2ff800b04f20a442eb8041115e2b8c018803d0be217dc59c84bf128e11744b980790a8e017444c827f1776019c1cc80a1082603bc1194079852201044578023114a2b8c312898d001e2a54018803d0be217dc59c805b03ea07cc03383990e8622dc0db852b082604d2033c1f703e607e40fa80d680b7175c148800b008222bc0118ae30c4a26340078a95006200f459c827903b2058c16c88b30ede2ec401f839902e60284094403f801600945718625131a003c54a8279052200fc23c4059807a0dbc19d8b770a7610da020c025004617fc25f800f001609e41488479059225cc2fb85f116722b8c54a8625131a175c0208b8f00b207cc22e81f700cd01660618291007a09e40e9816305b222cc01f836107310106164897308ba0a440e58047007e07d40fc81f7008100fe148803d04f2058c60f82d9032a1b2c29c4023804a09e40d7400f804a002c13c8383001e22bc011848f00b217dc2f88577114a00f421d811903ce262c2a3853b0e7a076445b80a3007e097429c80f91842076c0448174807f10ec1c1827705aa00fc0f48bd880b3009413c81ae80470e0c012800f115e01ec005827900b2229401e843b15c6016c0f3898d00462a142be81191316151c39e807f03b2069429c817305b230840ba40238706003c4578059114a01ec0058ae3131a016c21d85f71672008c04c853901021cbc3a188b702e601e429582d916ee217c22284770fc502061c185d70b6501660128279035d003e03d802500162b8c0078a8501022b8c4c7843b056e0e0c13c85fd0bee15f408c898b0a8e127c03f856100b102060128279035d003e007848f0876002c15b838304f202042fe85f70aee) (ReplayFast.packedGroup 6 0x342ff8add05222b5c55188df0b3a15f45f487cf0fa2292c066894108ba25cc56c8055002a28f4007811514fa29c409e8001111a158453589cf07ca06540568445012e120432440158006006400685ff1cee2b5c5718be90f9e1f440668e3f11be292c4a0845d15ba25cc56c80550b1a31b404986031c0637bc6b38c5506c633741b383b317962bfc47e82ff0dbe1f6c52588df00322b8c2908eb7052234fc00a8ec919e2091403987df045203e403f89fd01ee1a942518c7f0142048c081400d95ba127401380c9001a2b8c00c898d15ba0a440188add0006003400f802715c6380c0128eb7005500c64578481011229f2015c0551ace31541b18cf101ea0bfc6f783b317960e3400c85210c060a4469f8ad7035e06f40e781cd1a5611d410987af0ac22d7457a80dc80532d1c00e402795ba000c00c800d15c62b5c301801f1d6e14846b38c5506c633c407a82ff1bde0ecc5e5838d004a3b2456c8d3f10ba31ac01783811c061f7c0138219052209bc1838429037a007460f82cb032a25b2013c0fb1cee1b84015402584320a442ea819b0ffa019404a401f801a003c00180191546268456e8ae3147a2fa453887cf0fa204545258501000222344e7849d015a2b644b98a6101d60c1c00e400d9ace31541b18cdd06ce0bfc6f783b317960e3456e8019035e0a0c148821904d21f6c3018ae31d6e14847018aff004e0094764802915b200fc73b8cf100ee007c3ef80fb01e6003471f402995ba000c00c81af052208641348ad70506009c0128ec91ace31541b18cdd06ce0ecc5e58def1c062bfc57185211d6e0bfc1c68d3f1a561ebc3018973005200fc01887df014a0dda014c00312e62b5c56e8019035e0a4410c82690506009c0128ec91ace31541b18cdd06ce0ecc5e58def1c062bfc57185211d6e0bfc1c687db0c0626f403987df00620c1c20c8028806303ec73b8031005738fc079402980ea0a2415b82190bae13242dc836f10820f4c17289270181009e6b38c5506c633741b383b3179637bc7018aff00322b8c2908eb705fe0e346958add0fb6180c00182911a7e2b5c46f8be90f9e1f4452580151d9200ac001801915c62fa43e887cf14962a1446f8d6718aa0d8c66e836707662f2c6f78aff131a3adc17f838d15ba1f6c30182911a7e2b5c42e897314c2043c2018707060e38fc63589bd016223f40398cf100ee0234207812b0e1e03e403f8401004e151c5848a81145e079c2828b83049210ac01440279ace31541b1836707662f2c6f78aff0c0623f403f8ad710ba34fc56e87db00321c1c635808d0e1e33c41838eb705222c9401380b5005100ae56c8c6d007e39dc4cf8e3f11fa33c403b80a5003e1f7c07c822913fa01fc07b8bd5011a035c1c240299646030c015401584320a442ac85d50336019c067806500520a4402e8014805329844a08c0d15b2117405f810a804f2b5c42e8def18aa2c940598d6700ee06d42028040804b086414885590baa066c03389b10c56019424680951632301401981f30376209a00ec1af039a073c19b40158bfe08642ea89b10e7e03fa001cadd00060a44037801515c5006e56b895d00322fe41c940158bae006456b81d5170601dc0538ba1095100465718219052215640cd87fd1792139439f803506ae280c0a6893b0c75000e6b38c5506c62b5c56e801d00de21740088c6b00a20ecc5e58def1a7e380c57f80030bae0e0c10c86031bde0a446b38c5519e201dc01787df01f602a45208e77060e17fc43481170832073c17440038006359c62a836315ae2b7400e806f10ba0044635805105fe37bc1d98bcb071a180c72983eb0032380c57f80e1070608641488d3f19e200bc3ef80fb015210c40268ec90ab2041400a4003803a00644d08add0706175c00d806f05222b8c51e8a8500ee30245388a8113f206cc154873d1072000c2b082ab004e140200ecad715ba180c00e8e771ace31541b18cdd06ce0ecc5e587db1bde34fc037885d002231ac0838381004a290405480fb081e33c425140259ace31541b18cdd06ce0bfc6f783b317960e343018e5307d62b743ed8ad700de21740088c6b020e0e0407083830432007473b82911a7e00943028cf1094602dc20785f717aa036472c89ed01fa3b242ac801585d61ff45e48063109d004615b85d70706086400889370a7a02644c189ff02220a9401d837107c60f9c06385f7002a2bbc1d583a502a1009656e801d00de00a471f8e771ace31541b18cdd06ce0bfc6f783b317960e343018e5307d6380c57f80e10c0a2b5c42e87db1a7e006463581070fbe08a472c89ed19e2128c5ea80a3004900a600c89a100de0e0c2eb801b15ae0a443588a8711a6255c5fb802914be25bc4ba8bf50e7a2b8c05c883500ee20e421382e9141a151c623406f95b20a04008893713fd01365718eb70a4203c459180df01de032c17c402b95c63adc29080ec804b00ac5718eb70a420094072401d86fe2b7414882190bae17fc24e80d501a61064037801d00ee029c62f804d05ca02f2075c42901d5026610c83830bae0262075c43d026503767648aff0e0e39dc10c87df01f603cc06e8e3f033a0462072c0ef01d6039205bce7700322b8c2908eb70c060fac7298def081e03ec0548a4101e2037c1e480cb01de03a44f68e5917aa02da08dc40f025502b656e829913fe)) (q (ReplayFast.packedGroup 6 0x31ac01e885d12e601b42058007000a2b644b98ad715be2b74007829100ee00045f380150a32145410c8d3f0926121424783091d6e2b8c38f8bf9016601e400b801b002633741fa8a3d0022194c001861f005a020c04f801d0f6e1ef42568c1f00a6067429b844b0c8a00e400689c30fb211ea009ce77000a00045f38add052201dc2028cf1007a2b5c56c885d15be3154635806d06c634ac17880f510ce010c2058bf91bde0e340048e3f008a00dc4b987db1a7e3b2400c85210d26046c03f84010df6004c6958ad715b2217462a8c6b19e234fc56e87db0d2600140008be7052201dc0048e3f00322a8c00f8019000a2a8c2ef821900020c24214838b00ba2efc010887a803f39dc5208b2301b60be4065812d1dbe1f5c5ea808080272904591801301b60be4065812d1dbe1f5c5ea8080800f2d9c03c826d003e0054000851509261244242848f15c62b7c002801915ae030402e801b000e14dc0358a3b068605b4158820700d1007e73b80231bde011401b89fd0df6007c66e8011004e175c012401f9a562b5c56c885d18aa31ac6788add0fb61a4c73b800512e63b2400c8521001238fc56f8def023601fc5208b23003e34ac62a8cf115ba1f6c3498e77003214840048e3f000a2a8c06d82f9019604b40938bd50e1d009e002801915ae2c744fb86bc804b2b8c51e8adf00020fd400a85150432124c248848f000a061431d82d907da0e1c1c8844b128e0814019843d007200a2011c005018a2b5a00fc01301b60be4065812d024e2f54387401d800a1e2c4e14013800a00645f487cf0025006e0008309085201745df80210a6d005e56c8ad70e3e001435186bf002d00560008add119d004e54288df0e2e20343e889c280232b7402b80070a0606f40d74009800217f400483090001002657180110a7a00fc0008533000a232456b800900f60002004c5230a6e0ac400482e31496178a004c00915b9004656b800515b21b84057800101aa034c29b8b4303c5003e1418829035d003656b8ae30ec220dc00085fd003228f45af89c1003618ec16c89f7003a14bc21e81810f3a2922002c5d7000900260008493092217f402787ba800b000456e8adf000a17f410c8291035e0a24141827b15c60c24467811d00de2f9c0238413070604e41f6809b0036023c29b400395ae194c001400180022b7a001c71f08d500065718add00120a7402a8019131a0004006821b0f8e1f24525853d1026017c0558183032a112c001400d95ae0034000800f0f261e54008825515ba00e41404011801200fa007cadd0012006410c800f010a0674585400f80022b7400680390502003400c8ad700020adc004803f1052207c56e822d053a0154068898d0c6a25cc16988430266292c4a8878d0092060c5e0810915e206742b08503057a05840fc81f505da2f8c2dd84f48013003456b8ad9001e1b8471f8e770c06380c62a8cf101ea0d8c1d9837301c62b7401e8c6b10ba01b420586df000200644c680871bde2bfc4b98eb70a42004c3ed800904361f1c3e48a4b0266270c440879519ba0a445e0823f0fbe039c764819b0baa043463786b48013003c0068ad912e6000456b82d30392000456b8add0522011c56c800d05a61f6c00a8add15ae00040068ad912e603ac3e387931576002400c8085033a0a4410c875102de003c21e89b90c0626340438def1c0633c401e8c6b18aa21740368aff0dc238fc73b80f506c60ecc1b980e308161b7c31a8eb71052034429080130fb6004476480e70fbe08fc66e84e705ce0dec15c40158c0600644c680871bde380c678803d18d6315442e806d15fe003c3708e3f1cee03d41b183b306e6038c20586df12e63adc290801304322aec01c80ab001200540bb82b30ea202140ce80111d92039c3ef823f19ba139c23b84650e5e07a41024015801a2b5c56c800f0dc238fc73b86031c06315467880f506c60ecc1b980e315ba00f4635885d00da102c36f8001003226340438def15fe25cc75b85210026292c09989c31102311466e86d9047e187c3ef809f01ce0404764401195b22b5c4d885d500e201f2007c001001a10a41c583070bfe00e4212400d8002001456e40038ac2052417282df01160a92000cad700060004006812f08520e2c2ff8060801b2b5c56c800100062b7402c8ad717f208644ae8291003210a41c588690506008c571801b131a28ec3b18b7d030a024446083be800300342f885f715ba003c00a800d00322b8c4c6800f147a380c6f78d6718aa0d8c67880f507662f2c57f860305fe1b7c3b080010a423adc00185ff1cee086456e8d3f15ae2b64635885d0dc200bc71f87df01ce3b240338010802b0064571898d052201dc02a82190bae027449b801508f2031c0e681bd039e104c23a82130ac2044a00ac45b019227fc24082e500b630a2007ce0315ba000c0068ae3001e08b476485ff04322b5c00a8e3f0dc2012a00acd6718aa0d8c66e836707662f2c6f78aff0c060bfc1c68add0fb6000400c8ae30a423adc00685ff1cee039c3ef807319e20912007ce031bde359c62a836319ba0d9c1d98bcb00062b5c00c800d0bfe2b643708e3f15ba1f6c4de8073008a217463582ff071a000457185211d6e39dc3018d3f0fbe08a407c807f13fa290407880df05f2032c07780e901021a9467884a280030064571898d0006) (ReplayFast.packedGroup 2 0xadf0002002c56e4001800217f456e8291002a000428c821909261244184800515ae2f9c001803f13fe189c29e81dd040a02ec22581b901160dac6014003800a00045f38add052201dc2028ad715be31541b18d2b05e233c407a8867002a146469f84851d92006457185211d6e002471f804315b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008000800400000404000040000000008001000a0a0000890240000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008000800400000404000040000000008001000a0a0000890240000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 j17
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008000800400000404000040000000008001000a0a0000890240000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [42, 45, 52, 55, 59, 77, 79, 85, 87, 100, 115, 154, 174, 182, 206, 219, 235, 250] 0x40008000800400000404000040000000008001000a0a0000890240000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ false
    have hv : Q7.OrbitH7.ext p d 39 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j16.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j4.mp hpred)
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
    exact (j7.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j8.mp hpred)

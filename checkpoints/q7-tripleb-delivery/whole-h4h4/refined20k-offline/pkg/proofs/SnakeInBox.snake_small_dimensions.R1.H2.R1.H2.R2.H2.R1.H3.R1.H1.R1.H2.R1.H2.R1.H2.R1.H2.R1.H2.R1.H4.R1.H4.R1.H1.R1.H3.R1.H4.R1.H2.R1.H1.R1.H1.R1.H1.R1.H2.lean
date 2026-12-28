import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1548f8)) (leaf 0x1ee2fc5b8a7)) (.fork (leaf 0xc21642b855) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x15623c45883) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b43584d) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13ee76282))))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1021842f821) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1d239c72869)) (.fork (leaf 0x13225c4a889) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1e636c698c3)) (.fork (leaf 0xfe1dc39837) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x87)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x17a2ec4d83b)) (.fork (leaf 0xc21742d855) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x102125) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61d439863) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x149e8c516))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x10f1c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x17a2844e88d) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc3583b) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1101b1) (leaf 0x1696cb29a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 48 [47, 64, 16] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 93 [94, 77, 29] (by decide))⟩,⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 0 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x18ff1862e)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1b61742d84b) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1be36c6789f)) (.fork (leaf 0x11218d) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1de344678c7)) (.fork (leaf 0xde19c2782f) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1822844e899) (leaf 0x145683286))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1a631c61883)) (.fork (leaf 0x10c163) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d632c5586b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ba3544a855)) (.fork (leaf 0x1021e43a859) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xb215429845) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1626bd296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc217c2d857) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1aa2744c895) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xf21d439855) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1111a7) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1101c7)) (.fork (leaf 0x1d61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1101ef)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1b634c4d85b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1e62ec59893) (leaf 0x173ee02a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(bitC h 48 0 5 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15687c)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0xf21642b819) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x10e1dd)) (.fork (leaf 0x19a2b44688b) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d636c6584b)) (.fork (leaf 0xe21bc2782f) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1822844f899) (leaf 0x14267d284))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x2023045f8b1)) (.fork (leaf 0xe619c31823) (leaf 0x11d88a))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1d239454869)) (.fork (leaf 0x13e2744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ea35469855)) (.fork (leaf 0xee19c2b837) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x79072)) (.fork (leaf 0x15a2ac5288d) (leaf 0x15eeb656a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xc21742a81d) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1de3a4738a7)) (.fork (leaf 0x13a2644a893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e61ec39853) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1111f7)) (.fork (leaf 0x1ca2b452825) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d812) (leaf 0x1ae33c638c3)) (.fork (leaf 0xf21a433849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ba2744a81d) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1be3746d85b)) (.fork (leaf 0x1021f43d86d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x14f8ee)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(pinD h 61 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 29, 45, 77] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x63e)) (leaf 0x1f22e45a8a9)) (.fork (leaf 0x1b616c2984b) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x2023846f8dd)) (.fork (leaf 0x11018f) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c6384f)) (.fork (leaf 0x1021c437831) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14e29451883) (leaf 0x147e88288))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ca31461845)) (.fork (leaf 0xce18c23827) (leaf 0xc658523e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x13a2340e80d)) (.fork (leaf 0x1622b454831) (leaf 0x1656c3584)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1822f45689d)) (.fork (leaf 0xfe17c2d81f) (leaf 0xb5d64234))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e6354698c3)) (.fork (leaf 0xf21dc39867) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x2023f470881)) (.fork (leaf 0x1d22e454889) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x19e334658c3)) (.fork (leaf 0x1d61bc3582b) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x15224444809) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xee19c2b847)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1528f4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(finish h)⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨(up h 45 [41, 37, 109] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 43 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 47 [45, 63, 15] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1558fa)) (leaf 0x16e29c4b837)) (.fork (leaf 0x1b21642b855) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1c23746689d)) (.fork (leaf 0x13a2444688b) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1b633c6588b)) (.fork (leaf 0x10716d) (leaf 0x12589a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x14227c4e891) (leaf 0x14167b284))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1e23a472869)) (.fork (leaf 0x1722844c889) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x5b036)) (.fork (leaf 0x17a2c4568ab) (leaf 0x15deb4566)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1762cc5583b)) (.fork (leaf 0xba16c2a81d) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16625449883) (leaf 0x118629450)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xee1cc31853) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0x1f23646a899)) (.fork (leaf 0x102a03) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x4207c0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16bed029c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 60 1 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x2b9)) (leaf 0x1722dc54839)) (.fork (leaf 0x1b617c2d84b) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1be35c6789f)) (.fork (leaf 0x13e23c4580f) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be33c6584f)) (.fork (leaf 0x1de1bc2782f) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1c22844e891) (leaf 0x146685286))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ca324628c3)) (.fork (leaf 0xd219c31827) (leaf 0xc4581300))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x17627c4d88b) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ee35c63857)) (.fork (leaf 0xfa1ec3985b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1322240c809)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1646c1298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xbe16c2b84f) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x1ee39c63867)) (.fork (leaf 0x16e2644b893) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1b6354698c3)) (.fork (leaf 0xea1cc2a835) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xc214426849) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22a453889) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1a232462889)) (.fork (leaf 0x1d61bc35863) (leaf 0x123816))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023c4768e9)) (.fork (leaf 0x1be2844f88f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x14624c41803) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x20230440841)) (.fork (leaf 0x1ea2e45a835) (leaf 0x176ee65ca)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x15787e)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xf21642a849) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x15a2744680d) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844f891) (leaf 0x1438d6))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0x2c43883906a0cc19031842) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1762744d893) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1ba35462895)) (.fork (leaf 0x106a0b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x640a813024043084)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1616bb296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ba1742a84d) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ee3a473867)) (.fork (leaf 0x1aa2744a893) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e234467851)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1d21a433829) (leaf 0x122814))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1be36c698cb)) (.fork (leaf 0x1021fc3d83f) (leaf 0x105603262))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x150870)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(low h 49 [50, 51, 53, 57, 33, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1f22e45a839)) (.fork (leaf 0x1b61ec2d84b) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1a224447889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1de37c6784f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1662ac51883) (leaf 0x148e8a512))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ca33462845)) (.fork (leaf 0x1ce1dc33827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ba2744d895) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f23646b8c9)) (.fork (leaf 0xfe1ec3585b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x7a0d40e815)) (.fork (leaf 0x1622b448831) (leaf 0x1686c929a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x17a2b44e83d)) (.fork (leaf 0xfe17c2b81f) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1b635c69893)) (.fork (leaf 0xf21dc33837) (leaf 0x12b826))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x20238460881)) (.fork (leaf 0x1762b45588b) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1b6334658c3)) (.fork (leaf 0xf61ac2582b) (leaf 0x124818))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1922a444809) (leaf 0x133836))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xde1ac2784b)) (.fork (leaf 0x17e2dc59837) (leaf 0x1538f6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 92 [90, 124, 28] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x181efc2a8)) (leaf 0x1ee2fc5b897)) (.fork (leaf 0xf21642b855) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15626c45883) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1d633c658c3)) (.fork (leaf 0x1da1b43584d) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1428d4))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x10218428821) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d239c54869)) (.fork (leaf 0x1722644b889) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e636c69853)) (.fork (leaf 0xee1cc33837) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x5602c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x17e2ec5983b)) (.fork (leaf 0xc21742d81d) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1a22c448889) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1e61d439863) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14be9028a))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x19e324638c3)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1422744681d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x1621c418811) (leaf 0x1f23646a8c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x130830))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e86c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 59 7 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [8, 56, 88] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2b5)) (leaf 0x1822e45b899)) (.fork (leaf 0x1b61742d81b) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1be36c4f85f)) (.fork (leaf 0x19e27c4888f) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x19e32c6388f)) (.fork (leaf 0x1de1bc3382f) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1422744c821) (leaf 0x145e84286))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xee1a433863) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xa611421803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x17627c4d893) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1be35c698c7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x18620c21803)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x14c868)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xc217c2b84f) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1de39c63867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfa1d439855) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xe214427811) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1622a453889) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x19231c62889)) (.fork (leaf 0x1d61ec3686b) (leaf 0xd259d338))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023c4778e9)) (.fork (leaf 0x17e2844f897) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x14622c41803) (leaf 0x1328b4))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1722d41c835)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1518f2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1887092ac)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0xc21642a849) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x19a2744888d) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1ac3384f) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14227c4c821) (leaf 0x142e7e284))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1101e9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2542a83503a0580ac1100a) (leaf 0x1b235462895)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14b8e6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1742a84d) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1aa2644a893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x19e31c61847)) (.fork (leaf 0x1d21e434867) (leaf 0xced96242))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1ba2744681d) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ba36c6985b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc598a3) (leaf 0x16fed829e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 61 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 17, 29, 5, 53, 85] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 99 [97, 103, 35] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1f22e45a899)) (.fork (leaf 0x1b61ec2d853) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x14224447889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1de33c6384f)) (.fork (leaf 0x1021c434831) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x15629c51883) (leaf 0x148689510))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1ce19c31827) (leaf 0xc758723e))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3985b) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822c456831) (leaf 0x165ec4586)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xbe15c2781f) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b635c698c3)) (.fork (leaf 0xf21dc39837) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x2023e470881)) (.fork (leaf 0x1762b4558a3) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d633c668cb)) (.fork (leaf 0x1d61ac3184b) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x17e27c4781f) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1c23746d8cd)) (.fork (leaf 0x15226444809) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ee2e45b897) (leaf 0x17aeee2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 92 [90, 76, 124] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1857032aa)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xc21642b819) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3746689d)) (.fork (leaf 0x15a2744688b) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1d636c658c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1c22844f89d) (leaf 0x141e7c284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x37c3f8600bf1742d85703e)) (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x10813f) (leaf 0x1f23a472869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1aa34c62855)) (.fork (leaf 0xfe1dc33837) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xe615429813) (leaf 0x6704e)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15e6b5568)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xba16c2681d) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x16626c49883) (leaf 0x118e2a452)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1a233c66891)) (.fork (leaf 0x1e61dc39853) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1ce33c648c7)) (.fork (leaf 0xe21a433829) (leaf 0x121892))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1da3945686d)) (.fork (leaf 0x13a2544681d) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x1be3746d8d3)) (.fork (leaf 0x10817b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 95 [96, 93, 91, 87, 127, 31] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x2bd)) (leaf 0x1722dc4c839)) (.fork (leaf 0x1b617c2d81b) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe37c6789f)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1de33c6584f)) (.fork (leaf 0x1021c43786d) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f23dc738d7)) (.fork (leaf 0x340380600a113826048020) (leaf 0x144858))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ca334628c3)) (.fork (leaf 0x1ce1bc33863) (leaf 0x11f80e))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3585b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x19222424809)) (.fork (leaf 0x1822c4568a9) (leaf 0x164ec2582)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fa2f45d89d)) (.fork (leaf 0xbe16c2b81f) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4c897) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b635469893)) (.fork (leaf 0xf21d42a835) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22a452889) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1d232462889)) (.fork (leaf 0xf61bc3582b) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x18628c41803) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0xbe15c27847)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1776e75cc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(start h 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x18bf102ae)) (leaf 0x1722dc5a899)) (.fork (leaf 0xf21642a819) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1be36c6b89f)) (.fork (leaf 0x10e18d) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da3746684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x12681c))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1822844f821) (leaf 0x144e82286))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1a631461883)) (.fork (leaf 0x103163) (leaf 0x11e80c))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1762744d88b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1ea3746a895)) (.fork (leaf 0x1021e43b859) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1da2f45688d) (leaf 0x161ebc296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ba1742a81d) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x1aa25449815) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1a233464851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129822))) (.fork (.fork (leaf 0xc214427849) (leaf 0x110a1f)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61bc3686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x1be36c6585b)) (.fork (leaf 0x1021fc3b83f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xee19c1b827)) (.fork (leaf 0x1e62dc59893) (leaf 0x172ede2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1b61ec2d81b) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ea394628a5)) (.fork (leaf 0x16224446889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1d439863) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14968b514))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x388350660c818a30842044)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x120810))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x17a2744d81d) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1f23646b899)) (.fork (leaf 0xfe1ec2d83b) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x13a2540e815)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x168eca29a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1822fc5d89f)) (.fork (leaf 0x10aa13) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1d239c728c9)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1e635c698c3)) (.fork (leaf 0xfe1dc39867) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x85)) (.fork (leaf 0x1762b45582b) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1d636c668cb)) (.fork (leaf 0x1d61ec3582b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e634c59873)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x13623445883) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1a233c2884f)) (.fork (leaf 0x16e2cc53837) (leaf 0x17e6f52a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(conC h 4 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1816fb2a8)) (leaf 0x17e2dc53837)) (.fork (leaf 0xb215c2a849) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1ba36c6689d)) (.fork (leaf 0x19623c45883) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1b633c658c3)) (.fork (leaf 0xfa1b43584d) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x13f677282))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1021842c821) (leaf 0xba56d236))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1d239c64869)) (.fork (leaf 0x1422644b889) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1e636c69893)) (.fork (leaf 0xee1cc33857) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb615429843) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x17e2ec598ab)) (.fork (leaf 0xc21742d84d) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a228448889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1e61ec3a873) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14585a))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1111c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xca58d240))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1ba2844e88d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1c23646a899)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb594)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 59 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 93 [95, 89, 85] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(bitC h 33 1 2 (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x2b3)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2444788b) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1de3446788f)) (.fork (leaf 0x1de1bc3384f) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1c22844e899) (leaf 0x145683504))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1a632c61883)) (.fork (leaf 0xde1a433863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1b62744d81b) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ea3544a855)) (.fork (leaf 0x1021e42c839) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14620c11803)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1626bd578)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xc217c2d81f) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1de39c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ae354698c3)) (.fork (leaf 0xf21d439835) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xc214427811) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x15229c52889) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1111c7)) (.fork (leaf 0xf61b43582b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1121ef)) (.fork (leaf 0x14227c4d897) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1b632c4d85b)) (.fork (leaf 0x12622c41803) (leaf 0x107607262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ea2d459835) (leaf 0x151872)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 47 [48, 45, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1568fc)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x1b21642b819) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x15a2744888d) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc35867) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1c22844f899) (leaf 0x14267d4f8))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x2023045f8a1)) (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x17627c4e89b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1ee1dc33857) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2b45588d) (leaf 0x14b866)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xc21742681d) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1de3a473867)) (.fork (leaf 0x16a2644a893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1a233c64851)) (.fork (leaf 0x1e61cc31853) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x112a23)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d693524))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1ce33c638c3)) (.fork (leaf 0xf21a433829) (leaf 0xce595242))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1e23bc738cf)) (.fork (leaf 0x17a2744681d) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0x1ba36c698cb)) (.fork (leaf 0x1021f43a86d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xf616c1d81b)) (.fork (leaf 0x1e62d459893) (leaf 0x16f6d729e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 61 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1722d454839)) (.fork (leaf 0xf616c2981b) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0x104139) (leaf 0x2023846e8a1)) (.fork (leaf 0x12223c46889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1de33c6388f)) (.fork (leaf 0x1021c436869) (leaf 0x12781e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x16629451883) (leaf 0x148689288))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ce19c31847) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d893) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3986b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xea1742a815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822c456891) (leaf 0x165ec4298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x17a2d45689d)) (.fork (leaf 0xfe17c2b84f) (leaf 0xb6565234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e635469893)) (.fork (leaf 0xf21dc39857) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xe214426811) (leaf 0x2023f460881)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b633c668cb)) (.fork (leaf 0x1d61ec35863) (leaf 0xd5da4246))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1c23746d8d5)) (.fork (leaf 0x19224444809) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xa213c2684b)) (.fork (leaf 0x1722dc53897) (leaf 0x17a6ed2a4)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 92 [90, 84, 28] (by decide))⟩,⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 27 0 1 (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x184f022aa)) (leaf 0x1ee2dc53837)) (.fork (leaf 0xc21642b849) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3746a89d)) (.fork (leaf 0x15a2444688b) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1d633c6588b)) (.fork (leaf 0xe21bc3584f) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1822844f89d) (leaf 0x14167b4f4))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b01e) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1b22844c889) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1dc33857) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xe615429843) (leaf 0x5d03a)) (.fork (leaf 0x1622b45588d) (leaf 0x15e6b5294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1762cc4d83b)) (.fork (leaf 0xfa1742d84d) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x16625c49883) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1a233c668c9)) (.fork (leaf 0x1e61dc39863) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c691520))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21a433849) (leaf 0x121812))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1da394668ad)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1b23544c859)) (.fork (leaf 0x104a07) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 60 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 15, 63, 95] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x2bb)) (leaf 0x1f22e45b899)) (.fork (leaf 0x1b61ec2f85b) (leaf 0x17e2ec4f89b))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19e27c4780f) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1de33c6588f)) (.fork (leaf 0x108a0f) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x1f23dc798b7)) (.fork (leaf 0x14227448821) (leaf 0x146685508))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1aa334628c3)) (.fork (leaf 0x1ce1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1b627c4d88b) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee35c4b857)) (.fork (leaf 0xfa1ec3983b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x15222414809)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x164ec2298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x17a2ec5683d)) (.fork (leaf 0xfe17c2d857) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2644b893) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1ea1d439835) (leaf 0x12a824))) (.fork (.fork (leaf 0xe214426849) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1622a452889) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1b232462889)) (.fork (leaf 0xf61bc3584b) (leaf 0x123896))) (.fork (.fork (leaf 0xd214424809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1be2fc5089f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x18624c41803) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xba15426845)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e72a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(start h 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 47 [45, 43, 63] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1578fe)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1b21642a849) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3346284d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c48821) (leaf 0x144681286))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x19631461883)) (.fork (leaf 0x101163) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1b62744d893) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x1ba35462855)) (.fork (leaf 0x1021e43b875) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2b45288d) (leaf 0x1616bb574)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1822f45d8b5)) (.fork (leaf 0xfa1742a81d) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1d239c63867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1a233c48851)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x10ea1b)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61bc3686b) (leaf 0x122894))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1be36c6985b)) (.fork (leaf 0x1021fc3b85f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xde19c17827)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1508f0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1b616c2581b) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x14224446889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de33c4784f)) (.fork (leaf 0xf61dc3a873) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xbe1442784b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14968b288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ca35462845)) (.fork (leaf 0x1ce19c23827) (leaf 0xc8589310))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1ec3583b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xba1540e815)) (.fork (leaf 0x1e22c456831) (leaf 0x1686c9590)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xb8569236))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23a4738e5)) (.fork (leaf 0x16e27c4b817) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc2b837) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xae15429843) (leaf 0x5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1d6334658c3)) (.fork (leaf 0x1d61ec3584b) (leaf 0x124898))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1ee3cc69873)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x11e23445883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2cc53897) (leaf 0x17def42a6)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 47] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15587a)) (leaf 0x1ee2dc53897)) (.fork (leaf 0xb215c2a819) (leaf 0x20238440861))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1c23746a89d)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1d636c678cb)) (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x12581a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14227c4e899) (leaf 0x140e7a284))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1722644a889) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1b2354698c5)) (.fork (leaf 0xee1cc2b837) (leaf 0x12c828))) (.fork (.fork (leaf 0xb615429813) (leaf 0x5702e)) (.fork (leaf 0x1622b4558a5) (leaf 0x15deb4294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x17e2ec5583b)) (.fork (leaf 0xba16c2a84d) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x340580a012223846010) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e61ec3b873) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14be9051e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1ae324638c3)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ba2f45089d) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x1b235464859)) (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x1308b0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xee15c1b817)) (.fork (leaf 0x16e2d459893) (leaf 0x14e8ec)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 60 0 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 44 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x2b7)) (leaf 0x1822e45b839)) (.fork (leaf 0xbe16c2981b) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x19e27c4788b) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19e32c6384f)) (.fork (leaf 0xfe1bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1822844e891) (leaf 0x145e84506))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a324628c3)) (.fork (leaf 0xd219c31847) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xc611421803) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1b627c4d893) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3986b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x12222408809)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14c8e8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc217c2b81f) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1de39c53867)) (.fork (leaf 0x13e2644b893) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1d439835) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722a453889) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d232463889)) (.fork (leaf 0x1d61b43582b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd212422809) (leaf 0x2023c4778b1)) (.fork (leaf 0x17e2844f88f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x18622c41803) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1722dc1c837)) (.fork (leaf 0x17a2e45a895) (leaf 0x176ee62a2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x188f0a2ac)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xc21642a819) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1c237c6d89f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da374688cd)) (.fork (leaf 0xde1ac3382f) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1822844f891) (leaf 0x142e7e4fa))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x202304588a1)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1de3b4758cb)) (.fork (leaf 0x13e2744d81b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0x1ea3646a895)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2402803004003004)) (.fork (leaf 0x1622b45288d) (leaf 0x160eba296)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xba1542681d) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2744a893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1c234467851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d21a433849) (leaf 0xcf597242))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x14227c1081f)) (.fork (leaf 0x1762dc59893) (leaf 0x1706d929e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 61 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1722d44c839)) (.fork (leaf 0x1b616c2981b) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x16224447889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x19e31c4784f)) (.fork (leaf 0x1021c428831) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16629c51883) (leaf 0x148e8a288))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ce1dc33847) (leaf 0xc758730c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1422744d895) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1ec3983b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xde13c1780f)) (.fork (leaf 0x1e22c456891) (leaf 0x14d86a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1be17c2b84f) (leaf 0x11b806))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xf21dc33857) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023c470881)) (.fork (leaf 0x1d62b4558a3) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x19e3346588b)) (.fork (leaf 0x1d61ac3182b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1be27c4781f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1c23746d89d)) (.fork (leaf 0x19226444809) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xbe16c2784b)) (.fork (leaf 0x17e2dc598a7) (leaf 0x153876)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 92 [90, 76, 28] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x185703604)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x1b21642b849) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x19a2744688b) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1d636c6588b)) (.fork (leaf 0xe21bc3382f) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1f23d4798d5)) (.fork (leaf 0x14227c4e821) (leaf 0x141e7c4f6))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1101bf)) (.fork (leaf 0xe619c31843) (leaf 0x11d80a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1d239464869)) (.fork (leaf 0x13e2744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1dc2b837) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x73066)) (.fork (leaf 0x17a2b4558a5) (leaf 0x15eeb6294)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xc21742a84d) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1a233c66851)) (.fork (leaf 0x1e61ec39863) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1101f7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14ce92522))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d21c434867) (leaf 0xcd593242))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x1021f43d875) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x2bf)) (leaf 0x1f22e45b839)) (.fork (leaf 0xb614c2581b) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1be33c4f85f)) (.fork (leaf 0x10d18f) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1021c437851) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1f23dc738b7)) (.fork (leaf 0x10e1a1) (leaf 0x1448d8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1ce1dc33863) (leaf 0x11f88e))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x17627c4d81b) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xb215422815) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1656c3298)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1822f45a8ad)) (.fork (leaf 0xbe16c2781f) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1b635469853)) (.fork (leaf 0xfa1d42a835) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xc214426811) (leaf 0x2023fc60881)) (.fork (leaf 0x1d22c454889) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1d61ec3786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x17e27c4b88f) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x13224444809) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0xde19c27847)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x152874)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(start h 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 45 [41, 37, 13] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18c7112ae)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xba16c2981b) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x10f18d) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xfe1bc3384f) (leaf 0x12689c))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x144e82502))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x19631c61883)) (.fork (leaf 0x107163) (leaf 0x11e88c))) (.fork (.fork (leaf 0x10210418821) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1b62744d88b) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3746a855)) (.fork (leaf 0x1021e43b839) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11620c05803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x161ebc576)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16a2744c895) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1a233448851)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x1298a2))) (.fork (.fork (leaf 0xe214427849) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1101a7) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0xf61b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb212423809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021fc3783f) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1736df2a0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(bitC h 48 0 3 (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a224446889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1e61dc3a873) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x149e8c288))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10e1c5)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x120890))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ba2844e895) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc3585b) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xea1541a815)) (.fork (leaf 0x10e1b1) (leaf 0x168eca592)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1021842f859) (leaf 0xb956b236))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10d197) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1e635c69893)) (.fork (leaf 0xfe1dc39857) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xae15429813) (leaf 0x7)) (.fork (leaf 0x1d62b45588b) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1b63346588b)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x19623445883) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xb215c2a853)) (.fork (leaf 0x17e2dc53897) (leaf 0x154878)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 93 [94, 85, 29] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(bitC h 33 1 0 (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a178c74b02c10bb62b4855a85d715a42ad42e9970e147415541719ffe05c480042e794060b82172c7e10fbe0522171c97f05c5046e08d87a085c725f40a441b183622e1a170c69505bf28844f442dd91b62e3a16dcb2916662e7216bc8b716262902128c25117150b564bb8a1913dd0b3e4c08148858f096c5c542c38ab22e42160cb8314061a8436c42bf970e057428b81c6856f057425e42b196322c02157c1670e861ddc39d42ad880e100c0a642ab83562e1a154c86f10ea2e72153c941188e2512152cb0717210a8e5c1807f04c603ca150cb3717210a7e36e8b82853b16142aa429b8b122e2214cc9fb13e62e72089c6e117050446088811302990a5e5c485870122081214ac5870aa90a4e2aa829187320e5c0a3428f971208345ee8208851b0e1c1c1814685170e341c5814685130d4c1ac814c850f408481841c9839239da140c1c91ce909e60e48e7284df07247384267839239ba0bbc1771b2509860bb8d9084ab05dc6c7424d82ee3632124c1771b1505fe0bf8d84847b05fc6c1423b82fe360211cc17f1afd08de0bf8d7c832b06546b44235832a359a119c1951ac908c60ca8d62845f06546b0422b80163562111c1a11a0508860d08d00843f068467f4203834233f2100c18119c106660cc8cd083ff0664667419b8336330a0d1c19b198105f665981a302fa32920fec1a3194104fe5bd813e83f7279c62889ea83f32e3c59b81f591b229b20f9c977143227920f3c6ad10b107861c9814683bb1c5c38c8b9c83af3a2c74688da839339ac0008e6c838f069c5c341b3865e010419b419d970a1e9c60a87a4832f33640408cda812b02545c441959aba059c6af417f9af235ec0afcb8702be2e220bdcd951b2e05e60c58b8682ef361c0b58d8881f735246a38d1d17aa347a07bc0fb1a65002e0058d431a6605d4005819f0342350c07b8cf31a06345400581a10302350c07b8d451a5634b468e8d1f1a2234040d98cf082eb341c5e88d0881ef34cc6748bc519d5002e0e380f7034234140cf8cf7033a339c0cc8cd702f205dc0bd817f032a05d4005902f205a319a005c00b18e905d60ba8c82832b0654646417f82fe326a0bdc17b195505de0bb8cba82f3065c66440f78342067c0c081990336346468d8d091a0633cc67a8ceb19c6334466181c902fa05e46518ca5193e324c07b8c90839332cc3768cae838f06840cf81811a5e34c468e8d1f034a34546818cf50367338466c8bbd19b5069668f8d1d1a0e2f3468441a38346323c0b18c90834705e464941a199f205a467d419f830206746724181833e06840c0817d02f232d465b8caf1946329464f8c9301ea32420d0c19b1989067e0cc8cd2833b06740cd8197198d06760cc8cd4833732f40018cbe8333332c0b28ccc832f05dc0c08cb882ef05ec0bb8ca882f705fc0bd8c9882ff06540bf8c8a832b06540cb902d205631920cbc00b18e506560ba8c80830305dc0be8ca682ef05ec0bb8c9682f705fc0bd8c8882ff05fc0c0902b2052318a0c0c00b18e105fe0ba8c7e82fb05dc0bc8c9482ef05ec0bb8c8682f705ec0be9029204e31820bec00b18dd05ee0ba8c7c82f305dc642817902f640948118c5c82f7002c635417982ea31e20bbc17702f2409c8128c5e82f3002c636417798f605d65bf8c7680172dec63440098012304c00541738012304400541718012303c005416f80123034005416d8012301c005400780122fa40054005800a2eb4003416b800a2eac0034169800a2ea40034003800a2e9c003400180022e94001416780022e8c001416580022e84001416380022e7c001416197022df45cc414d96fe2dec5cb414996fa2e045ca414796f62dfc5c9414596ce002a0a1cae5001504e64768006826f227400141359136000a099c76f000d04c63b68006825f1da400341218ec6001a08fc7370005047639a800282371cc4001410f8d06001a086c645000d042e3218006821318fc00341078c7a001a082c63b000d040e31c8006820318d400340ff8c66001a07ec601000503de2fe800281eb17ec00140f1800e17dc00240eb800e17d400240e9800e17cc00240e7800e17c400240e5800e17bc00240e3800617b400040e1800617ac00040df800617a400040db8006179c00040d78006179400040d58006178c00040d38bb60022068c59d001103262988008818b11fc00440b385da0012057c2eb000902b6174800481530b9c00240a785ca0012052c2e10009028e16f800481430b74002409f85b6001204ec2b10001026e153800081330a44004409782fe0012047c17d000902360bd8004811305e4002408782ee0012041c175000901c60b8800480d705bc002406982660002033c13100010196097800080c702a40024061814e001202fc0a500090176051800480b702840024059813e001202bc09d0009015604d800480a7025c002405180d20002027c065000101360308004808f017c002404580ba0012020c05b000900fe02c8004807b015c002403980aa0012016c053000900ae02880048053013c002402780520002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x39920ffc26f03fe10cc72a41ff800e398a0fec1fd04aa02d46b9823a83fb05ec6ce41a38346093411c82311ae1068e0bd8d9a832f080c1f8819703fe068c0fe841689bb186401b8b8289a71d1c3e8849885272e442c182928277059c0c2815702751346000890311a622921f4c00107d110ae5c28abb0ea21e9a1eec42b17150e960b183dc8653059c194439b82ca01b21bac3a517210da65c4815106e90d9e53c8a7b06d20d9a004c00916d90c2e004830a852b2e441cd829484b72e2c131825a899f2e4458a8b00899b0ff45e183f689972e0c36d8c1d0225095e4f38c2d13dd094e5c5825317be095a0b9c44b02e6140c2d685d4898f15645c8411b82362e12262c851171502ae0b480aa898715745c844c18aaa2e4225ec4bd171d12ee00088a4897329d45c744b794de2e3a25aca6d171d12ce0b985d481e703cc5c144ad8db22e0a255c6db170512a64298b8a894f213c5c542b380020aca243c167027505b60b684868947059403640ed81da2e0a077c0ef170500be0b1802e835b06b45c342ef800a0bba250c4bf171d127e2628b8e835306a45c3449d82be2e043ae449982ce1cea103c207171108261048b888417082c5c444858f3e2e12241c7a7170912063d08b8488ff05cc5b1447d960e2e4223dc00916d911e657f8b9088ef21545c5447596122e42238cb01172111be2ab8b9088cf095c5c5425984b22e2a231c25b171511060b2864e846721445c5421f909a2e2a0cdc0090bc102d611980b51aa2354c6a48d4701f6066c05a8d511a8e1c3c6a4419b970604646998d371a46066c0bacd070d62342205ac441043e34cc0ba821f1a66118c22080b503363494685820307e2065c0ff81a3082e07f464e8bb1193d118e10f8d3308822e0c68f8d23016a066a0bacd1d1a4605d40cd40b59a0e02d468443499e5a0d24797435f9716219c1af445593fa1a840fd419f971e16445c7815d033d113e5c3818502ae071a20bc4171961087e10f8d3a881310247fa444588123fca220c21f1a79065e0cb8cdc87e30fc4676443d9712024c1418204886b3f3c56c8fd086b73b7c1ad8ee0886739441008e4e885f387c7018dfa885b3b7c4a78ee088571ab4426442990c2213a213c15d0989108619b8baf0665107e0338065038d10765c485910116081220ccabb07c50ed61bc8447078106be0d78b86853b0a745c8427b8b220812115cb890422082a110c7770efe0522100c887171609ec5c441a58aaa2e420d0c7810f0605220cfc521076906560b1860683031d445c2417f92da25a40a44177880a10045cd40f793d231544f2400b883210740bb817f033235dc0ca82210402002c0c0819f034235646a38d5b1a0e069407b8d091a0e35246a38cd919b6036435b8b8281ef338467a80f71a1235243718cea81ef340c6788d011a2e34ac07b8d3e84030804688822b01f6349a110c22b01f608846958d410016356a20ec17b1b4110666d18db2846b05ec6cf4199846a106410f8d410332088469644199aae087c69d8d331aaa35245eb8d46843f06646948d27034a066e0be8d0c833305f41008d1282fb087c20c841d0332066c20b817c883b065c66f441987e233ba20bccad0c5632ba003ce5d000e397a20ace99000a3a6a208cea712223aa2207cf61145e3d8a206cb851f8a2b347e344099fe20ec47f743f5a02205cc8094223a032002480d42218402345c11183f1033e33ca100c22107ea065c10043f587e233c20bdcd9502f62e2c3c28d9683af3a340eb8b8f05b23a2a102c20517110fce1678149120627921f8cce9012a33aa0d5cd471a921cac3928160834f0dec15c83c080d72e1c0d3806b03550fbe0b0816902990fa6165830705650f9e5c8896b07490f9648482e087bf25441ef43e39556314c55243e18cbe1fb21efc95502c10f76348860d0c0d0f5e7d284cf1f4d0f565228c45148d08761bb836d0299086e5c4820b040a022c0a6821d04362e6a1e8cb890b220f2c1b8cb8906e20f3e045814c87972e240aa837483c30e3c0f0420d841a2e221e3c55b17210f165c88b3715fd0ed616984bc87671e8c5c2417982f21df45c543b1962e15ac5c843a98dfe043c1d3c70902c10e965898b08874714042818b9a87431b7c5c141118222053401a80f8873b15b410b81ec8733056c1024397842604f40f84395920a242c0a4438b816e02ec0a34389892a124c0a3410f8dfe043c37d438785120cc21bac21304150dc6102820900e20dae10a814c86d31c9c3948b9c86cf29fc53d8a7914fa0584390872317390d967d28a811f4d07be0f58bb903dd0d8e2c3855e86c3260c35989e4859f260c167435f97161dd43ef884e86bb23e40a4434f9fee165c7fc434d8d2a27c21a5c867109d0d264e089bb02c10d1e5ec81ac868b0b8c57f43419b96376a19fce0f0432384219ec70b0e1a0c4219dca2113e1094e1298b8a86732e1c0d88bdb055504765378c4714e5046e08e811a86571dd4194c7450e7505be7ec816f1fb50c6e501831a864f2e2c13a8250864b3cb42048f2e86470df42ac43219e063c5218fcf6d02da3dba18bcffb062d0c76600855c863723cc170431997161a84429417182e2401218bc17120050c5653d8a7917390c4e34a86da86232cc45938b9c861b29c45c7430b966222145b6413182622e12181c6b90d7e1c02098c1330262)) (q (ReplayFast.packedGroup 6 0x1816311860b0329180e5c382750c0305740d745ff8f9e2e242fec275058d17ee5c5823308ee1aa417245f99b8a1ed45c245ef82e2111418b85ee8bef02fc13185c304a517d654084d9171d17ce433807f170517b658985c7915e2902005c4351b4617b400544359ad606046b64287886a2e3c2e38b86832f2e140cb84dd050d17c67ab84591ea917be80782228bdb066405a445b95222a3c0b0445188a2116c5cd45eb8312062c55245258a4a145c55641199a9204646a345e9889210fa2f3c8ad1481030606080bf13cd1796169846907f9178e35386ab029117865c2814904421d0c08343a98e161c345ce403b82c218941d44031806200ec01745df971606242eec27d04a10b365c38049170e14840ae8187038d021616682b280df0214037408f897a127c164808f0299176e2c2855e8b932e2c13a85c880132ccc00445d99b8a07046e341a39e1a05f67908f3681f705f407d81a28baf3af476945d59b8a1ec46e340f39f4a2a447d3403d81e600f407744139e5a104c797400995b600222e9c8ab097517462928b86825335246a38123824604a40a645cf893205222e6cf251e7501be03784a28b9739e415e8e7a8b93062412841078902041c241441b883605322e3cfcf0a4a3f4213fc27f173516d66f68e02890b1ee424245ad8cae11022d4c70518421bfa2d2c7070cde1c022d1cb910b4315a423744ab8cea110221ecb890b22057421e410b82160424255459f92b2255c5ce459d97061c1c32f829e8ad70a9c2b540b9817202f40a3459b90c215dc42c459993ee281418a459595a22ac4556420991621342096c20717b20822095c12d02562e6a2c6cb1307620f1a2c5c21f186a12a22c4cb89042605442a4458197060d9c2ab8613099515fe04a80930df515f645488c50975047608e8b8e8af709d412e45798f3a1e6c1ea45778ef21dd40a445758c2206522b8c201012a1bea1c9c159090d01ce1c980b900e515ae5c7815d0b22067c4a2894105b2149425e45659712085404582068ac32e0c3308707053d15763568b8313fa19843838867053d04e652381391481156e45684ba836b06d40dd82ac8ab304ec0a3455794fa29fc0b045558912153658a84708a972efc1df45499712082c5e3820c868f2e1c1a382aa8a8b1dec55d8aae89db0bf405e84ec8a8322bc268453f84e60a145cd453d90fa2174262453b85720aca29cc2d1056513fe2b4807707710bb61768b9089ef055c243446d8922123c0a3439b819611b421f4073812201cc1cd44198ef61062278cb91162611c2276c033031a00ba26fc8d311aa2e3c28b848d09bd13a648789e489cf0c9479d44df971e16440ad84bc88673c2479144299e123c7220bcee51df510560038ece88233ae4767440d9d723b52133c2670821102670a8e2a87eb37a46ff43f19bd238120c7c18f1bb50fbe6d48dbe82f705ec6dc42499b5236e211cc23909fe3c7a11cc23909ee3c2a11cc1ff09e23bf20ffc1d708663b9a0ebc007082a3b42003c1d703fe08e40038e8083af075c75d41ff849207fc2768e42849308dc2748e2c846f08dc2738e16846f08dc26f8e00846f08dc20b8dea846f063c2068ddc831f063c1248dcc831f05ec11b8dba82f708bc0bd8daa80eb06245c5818f08522e12036c165016e01d4036436d86ee254c4ad836d07dd0cae0b387df065509865ae875e828317240a0417d82fa09820d1c17d1a6e068c1fa8d4e845f05f411783f11a7105be0b784088a0f141c20445379f423ed229acfa31f6514ce7d08fb28a633e047c8452f9f023e3a296cf5104f114ae7948f408a533cac79f45279e523cfa291cf031e2d147e76d8ef08a333b7477845159dba3bca289c2551d89072671b81c88a2338e40e4450f9c1a388a285cde31be9002e0058dd484c334dc117417d84c205f468742619a163492111d009044508f68038222846b402480641fda00e403205ac0b51b81002e05a800b1b8506660fe8dac816b142c11a8261047a02d40cc8d748a1707f46d8450983fa36ba111d00b044505c67fe817088133fac20444459fce11120b7cfc302dd141e7e0816e85033efc140440f9f7a0a0213ccf5f04f109be7ae826e863f3d6c18f840f1ecd0c7e18f8f7289ff3c1c27bcef909e33b8c219cecd082b075c75b42559d0e0952126ce85049908ee741823a882339fc11c41d7800e104420a8e7d03ae3a3a20ac4151d3910462088eaa8393392c0e442319c8e08c2101ce450405099e72081fe800f13b413380071c7e10cc7294007800e3982276ce2909d3384c273cdfd09bf379c20bcdd9081b3724124cdb7046f05ec6d3422f9a9a068a0bdc3f502f6092411b8d6f1a9608ba0bdc17b1b310fd669a83f19a1634820cbcc9f032d0a1e64e819684470a1c11183f5202d088e111901e850f0a1c1f883f520290fc6111901c82df05bc7eb840d1f9905be0b78fe085030a047ea840d1f950a060b78fde84f309e42078f6a84f30c7c7bb426f84de103c7b4426f863e3dd212ac25504de075c74b426f882a3a9212ac4111d650936126825503ae3a5212ac4151d4509362088eb0847708ec12681d71d25093620a8ea0847710447574239847208ec0eb8e908477105474f423988223ab20e4c1c9047210cc72d4239800e39a2118c281046210cc72c4231800e399a101c279040610cc72b4203800e) (ReplayFast.packedGroup 6 0x2e22001cb8b17061a840328651095208040018af5162606cc22c83bd03a6082a001cb8301fa11045c58b830d421944254820100ca19540018039171e080403285570416074c5c2855d07762fac1de4441827a05320d9c6a103f500e65c38517007218ba0a2cb8f0a2e12f207ecb8b0d4219442548201170e129c0328167000a0e4c20f8a7f01fa2e2c32886a1013e11040b381b3170903f626680fd059e192458583fd028a28bc32c89ea899b1a84331897707fa13342f983f68cc72c2c59b820507fa13342f9465990fa16622f9c095145e0e9c381441f971e145c24f439389ae2a045c74319830a0e4a033cb8700ca019c5c58b8f0a2e127c25e8089014a05345c2858b040200e420f403f8b822e2c356803e82971ad40b386b302921a845c182bd115e19b201fc0290b7e17042a185510be600fc09a803f005217042a1854f0a8e15440a58b8517162e0c32880650be22bdc2c584a704022c4c0c08a450f26198c1de81d3041504d65c58b830ca2059c16782bd026a0af40408659077504d609a8b83171627f445789eb06320a7a09ac3c108b2279c4f5829f026a0c6617283188cb31964457814886331bac18c444183f6115422c83c0807f19ac01f82bd0be22e1201fc54f007e2e14032866b02ce16fc2f982cf005217045c585430a8e154433385f1115e0b940a4858b0402081404a8441133207ea336c3c117760eea01fc03f090e06145c3466b8052150c2a88b130cd117ce01485c10a8615442f98af70cd62c4c2f9466b8cd22e0c06d80d50cba2e12334c45700fe0ef232ecb8b0aee0d2a2f9c0db01aa00a42e08b8b0aa2150c2f980290b7e17042a1855115fa19a403f865d170919a65c28b8301b603545c5857710ce1834119866913fa132c37589ea8cd3198c1e082bd0be117ce5c285770be6129a333c457078117ce4338b830be61972331c45917d612b404083ba8cbb115c1e183bd117617c232dc9090a1119560c28b868ca72c4c2f8465190ce2e12327c45b0006053201fc03f170d17c65218c2f14910e1e17a83868bcf04f410981ee89d3056425e40298052100420285a70b66153c2a3814b170e2e24032850d02ee14fc11543ab91ae12ea160cb15161507ae48483f281332e0c092826901d90136032854880530b0401481670b7e17045c585a70b66150c2a785470132244427c8b85009a0ab435681eb10ce06cc28441eb97161ab40b38b8308ae07ac0158045068e2e220f5c32d03661422038cb8904162f04103404d809a04f4243807103d501365c587cf009a121c04183ab0d5a162a215c2bd115e0ee20e2c9e509d2193a04cc099030a2e1a04cc5e70ca22e142438b8b038a219c430886b1706021c0c082ad157610ac57b8afd013229040bb837311fa0b5c45c89e708b217c2215c58b04020eac016841e838b2e2c3bd8403094e08cc04c8201075605dc0418371038a10aa328c065171204ec5c3464f921a0b922f3c6ad171513ae13681e886e70dcc22b803506610b0601485c1171616cc2a1854f0a8e138c26d8b850582179c04c84eb0d5a162a2f3c401080a0e8a275c3ab036a2e1a1d5c201035d0cde22b83b881331f3c5c4822b042202640f6432d90d6219c076803517050b06032814a83672e2c57e82cf0ef2129a0a5cb8902762e1a056c5e7029101360a58b86807f019409d8b88805313942e08b8b005200fc2f98b84807f2e2c040807f17060b0430b8b84807300b40d740298a9e02b427c84eb07560ebc2a781b3007200fc0148347171100e6196804d00720d1c5c441b38c9e0ab2056c3ab075e0cdc0d980ad029a193e5c4813d02762e1a326c3bd078201dc15c81468c971ad41674649966e0b8c58546479d923ba4775842d1d6a10422f4c6a70955152e1bc80bf08d217a20d3c37b0572152c0d343a78e0e0e9a322ca0313d1021e0f4808703d9045e15d8336822b045408b8b9a829f04f40a784868a770dec168853a8c872e143a78abb090119064838508823303ec11781191a6518fe35487790c4e15d231ec32d17ea0cd21dbc3b717fe0ee22f8c37d0a5b15a41dc450994421ab44f244358be214b218fc5f1063d099e21a8508832f172c1334007886a172c0cb80071da908ee2e5823a846f10d40cb82371c6109362e5824c8a27172c2894199886a066205ac4350169075e21a85cb032e075a20ac197086a172c20a4239832e172c21a823883ff065c21a85cb03fe3bea0bdc197086a05ea285c197086a08dc715418f886a065c0c7422f886a065c11740fb886a065c07d45078016142a143c2870a0d05be143816e85030a1c140440f850e103a298cf790a6114be7bc852e84df17c413742798be23d4c13c463b9ef23df231ccf791efd18de34c869d0291056e0ad8486830f1a9c4c189e48307060c0c381468c6b05741054633971609645e982c68bff1f3c5c58b8904ea17fc5e9825885bb0cfc70e42d985b20b722e9c8d30ba518c64b88973029118be28b8159038d18b6053814c835306a45f081b08c533b7c1b68ee08c470d6401a833485ff0be417f81468c432e2c13182528c3f35243878d4683473c1419281a2823b155c08e461d8aae291a30dc5c513d517b62f681488c332e2c0c4827504b118567d78fb106ca3e547cc4611916a0582307cb850c1a182e43984808c13065c21a8db5031d181e1aa83571735))) (q (q (ReplayFast.packedGroup 6 0x157a0fbc62b038d02ce1c0896b077d01865c2877b00c21c7c55d83e280c32e143bd87230e3a0184122824b17120ce41e981f7170e011405984c90ba2145c4838aa286732e24102815d170d02ce059809702990116015804506711c8e1228b870e4111ce239819a8e432e240ae85488e3f1234245838a8e3b16445c4471b9d92182a1a7c34f171110be704842e8cd329ac15241b5836a19a40bb4719853e305c08942dd971237ec70382dc8d871bfc36181948e2f074c7ce4715920624240a4432f88ae0cba389ca7d14911c4623282108e1f10240cb470d89ba2e12036c09106fe01b2385c36b029a01f40f8470594fa17c21fdc3fb178e0ff21e1c2ad06fa0f0a117cb8b0b8a08ba37dcb8b0b8a1b1237cc27517151bce35086f28acf05241cc84ba845f2e2c06585c8841b0dac106411982ea08bc08c42779bde380c2b34093812609da37bc58706fa15a41618c0b05d91bd63e587cd0291089e14482270c0d08be30f822e8de7219c11946f18bd211a43664115822a04ac37f46ef831215ea376c2e50da62e22274cb8f08da0b4c274444b83022902221c44308951bae76f821d1dc11ba61018e191c5d0dee1bd81468dcf02340a646638cc63e1a370c6e108f11b960d1866284071adc10141978d6e065a118c6b70461144635b851083931adc0e441d78d6e075a20ac6b7082907fe35b81fe8dc702fc34646e1987a11d22a7c6950a9d1b7e0a682ad05760efa36ec695140627c236dc459120e0b8422b8b828db32b5c55646d3971609d412846d19716170436246cf80a208122c9c5830b2611f2366c44706f210fa158cb9112d60ac2365cb9112ee11e2363c3b1162a07a21c9c3930bea0532362cb8b0c322f2c2e446c19b8a1ee46e3464f9dbe256c7704567867e3862241c5f50c9d04ce0838133090512ce2b384b28d7f060416b464f8726193a13bc277040905165c7815d0289084610b821117351af65c5818b064d01c65c4821302aa01c235dc7d10fa6052235ccb8704ea062415f45618a92084c1b843a197060e8460a85608d6f38f41368e3a816b02d46da8dbc8d6b3bdc1c08ef48d57174456b8b8e8d5312340ad40a3813e028c1df46a5816602a41df46a3961a11d215bcb8f0b0a0ada34fc6a50d52052234cc05900ba014c0554691955a30dc551468d8d620b3c4f2468b8d262162344c74b09051a1e03f81e8874b036c1d2444b88962e6a318c6310c910e865c186610e0e0e82308cb130aae1874329874b0c211a16245848d0bd119ce5c580cb0bbd19a60db81bf05590e9611083a487830efc5df83c08a1f143c7038dfa8c732c5452045fd93f225ac4f845cb921e2a92298c26304b914be5c581890bf909e613c8530847709e42974203840608ea05ac0b51ba514c631c8530863f18e47c64255863e3ccc7a5424d849a172c12a8ec68c770934761462f849a3b0218fc31f0c7509be7a7826e8bd30334339426d970a09b443c8b82811f023c5c745d381c60e5415e84ba823b04745c743f78b8a098c05f81890af50a3e5c4859101160a3c03183f683eb07d45c7458b876219a229ec8f10ba514ee0c2862e897f14f45c5442797222c4c5804307971e16142134085860e021217dc2fb091614ea1ebc9790bd1052e7d28fa707ae052a12cc25917150c662468318835306a45c34009944e0022057c58b171502865c780a1015e12fa2a0c9690a811a0e15e8b7d117917e62fc8dc687df099c1f74681921e24340a4467f966e11d233ec48b091a051a33dc7cf08e119e65c8838908dd021624580848cef3d34137402f809200ba12fc26504be2e6a339c0cf028d190e5c2860d0c8512663a384988ce32e442e183c68cd7170c2664435886a14ba029c05300aa07b2333cad70a89198e31d8f49063d070e6e281c31b8d04b60968b8880bb017403181ec80b3016402f81ec8cb72e0c14f8c15074119664cd899f148104ce09981608253008400f81290c3e2e0a30ac615081d19564838a2113c9194658f847e8c97241c2664649915e12ea305cedf17fa3b821aec8ff06b9130e5c8846f1806130a09acb87031204d22a7ca2113fa27c22a3c399029224344f241f595ae07d226dc74f1576290226acb850c2e182a08ccb831a3e046216ac1f318520b52266c9ef185227921b5c21306d512f62b4855e893f12f4052849e873325d44bc814886672c5430e432f80660cba12cc259179609420f5cb3706e906ce3068194829713545cd40fd92d627f44f3406788b2280c31e4065971216441cc404783d62792020c33317d60cc201fc4e309b60aaa014c041008e03b2001c003007e00a40b385bf0b822e2c2a1854f0a8e15440d9806501fa2bf4325806681fb15442a3854f0a8617042df8b8b005200fc00181b300ca1ab45c5865b02ce2e2c51083f30fc2019a032c4cd171601940b386b50d66052c2f940658cb607ec07e806505ca150433640fd81fa2c2c598845914f629e432882990c922e12328c07f077919265c5887d0b1517ce2688148899b25ac22b807f0779110622c89ea83a718e47c541b38a9e2e1c09d8b88826b14740e340fd962619a2001c03f005216fc2e085430a9e151c2a8800315ee06cc0c08b8515762e145c58b830ca21a8452080fd026906ce2a78b8902762e1a07ec7790c1a1202032c2090cb60b9201ccbeb0779000e0018b870276) (ReplayFast.packedGroup 6 0x25ac1f38471149a1f7c3f0876a813f2e0c43386930e261d945c7859105a60574250809f0bea0f2c3b6c0190cb51dae34085448ed3026c5c48b8f091a1d8a239c58f08e51d9e35b812c8ecb116c329407986d601e40a647619712067c15e80b91722194c3b28375149a1d843f087df0a8a0e523b2c0b912d62e4237ec70318561bf23b1c0730ea6051a3b0c0b9172225ac21341b990ce06e2345c8670d151d7e54383a8883f2e3c0ae841e8c6f04ec0a38049057d06e631b84a6815306e40a6409f8152027a3aec20104ea1d623adcabb148118163028160813f027c250453d8c7e14f417241eb972225940f5475990ce1a4c262466194421c5407b465b829a0a2402183508277063409d422d82be071a114c22d045205322c0c58106ce198432d40b981720e945c447579816067c5c446998d0227c203cc0790d311d5630281488e23241c33341dd94f229ec0ee46f58b0e163231acb890b0a057410245539712161431a450397120b4c390871106a1105e43086f5094d0ffe1ff8b88830b140c20b400f971e160c00740b9817225ac32040b98172061415e8489171e194c22dcb830d42219c2ae87130aad061605c8b830d42219c15e851d0aba1c4c5c48b1315762924308845b060d04ee0c281468173113418485bf0276026c2a98495017211a421f413b87220af45898abb14822e240c0844d061216fc09d8755057202e23aac469087d1d4e02484ec8ea31f3c43084768e9b1ab406c4477894e30ac23b47498d42129a3a1ce190461158e0ea82c28727158c1c94573834215ca3a0c05d0299112e776850a885b10b475a4305932226342254223860a0aca0b8c1710445080e6fd820286771ab419d426f9e6e09ba39fc37d0b450c9e5c585e9064d1cf61d386508c0f18ec76b429b966e0a6c30343638ad20df41b144c387622c4c261473b915e0eaa11ecb8f166e07fa0fec1fd04790bae1be82ea8e731684604860688df3024237473781f60922318ceed0ba1181e1c282ea83db15a403f81ec8a773c9c79d4227943a1ab44f54225844e089430344e99f4a120c7d3400f8026003c274451181b6038c318424d8a2209320e4c1c90499144e2888512846b0724289417182e208d20fec17103f9142e29d850a8e6b14ec78945d18a763c4205ac0b50ba108c671a82308ae337442b847198b2e2e22378c2f30de115862b08b8886470c8c5c847138e262e0a37bc96b0a9d07c60f88b8e874b1bdc5c840d581aa0e922e9c0e10ba5194638c8b828c7f23dc31f413f830204fa11bc2371711141e5058650832f141c0cb46b3920e2a8a327c20500aa082a13bc7e10d0108de6fd827683d306040f44203846e080a1ffc5870e3d0a4614883fe8c972864325434186820fc21a6c8fd143a0d320bec17d04dd191e359868082b7056c0a3460b93e628544f744a990fa12a2204c409032d17be5c78a7d119a12e22b9c9071545148e18f8f9c88131cb420444ad9dbe3b843278522820b041425643938ae60b0a139c5ef0c16191a0d2cb910b060692115cb8904e608aa17fce330461078606781e105fd05567d283931f4d01c603881548a73373c2b842ff819a17a417f8538864715a419147338116083a398cee90bdd07760ee855685df0d4c177472f868237ba396c34107e91cae15683ce8e530cf426543fd9dd217bc78643cf87fa0fe416283ce8e4f38bc10142b385960aca2eecb8b0196177234fc69f029212ce3138194888b11140a3445f9432241c4f7441784d6117c25944118822105a392c0bf0d621952391c907155d1c7e2c483708127024c5c447138c261c24265410b8c4a042c49f425f84be0972278c3a709950a7e5c5877b094d0416082829e85030a04278447b945611ea371c0e701d61d3430e46c7916a1c4a35bc5970b0e0dd235ac7df0fc20e5417288d30c6106961c881a48b432e441c285a08cf705a40b0454f920e153a20ac415082d18264a18c19128d148e4a98160888b0a441f44317888a0c5a0bacdd702ea182220bc6b5082d001e6eb81750d6e001a11bc1751bae08da285c6b50a450c8635a8320882b05d46eb841484731ad46eb81750d6e08e20bdc17502f5141e0ba8dd70a15063e0ba8dd7031d03ee0ba80fa8683375c1a0434f9bae141a005cdd70016378c6fb4171869e05c218bc34f062d17be35a8efe8ba3375c6f045719bae377a29dc6b51e0107fe46c84b880771a4c51485a50075075e6eb86b502ea075c20b871b03fd13c61a7816f0bdd0f2e1c9816908b5081e1d8807f076d05565c481551712084c1e58571040d132603f86c688bb2aec3bd8aa486730e4c2504159972225ac2784045808a1c7c20c8b84808b011455d8b84808b1abc05f824f048a0564320898313022e1c0d08a21120e27a4022823f154a0ce41c586af049e02fc0ac86411302260c0d0890705f62a9219cc45d02ce14ec0a4862b032a00dc36a807f01d907c62c8814482b32e442c184c10702195206ec5d10a2e2a8a06cca21120e27a2041c9070a11011605f86af008a0e0432a406197222c5433d4045817e0ce435784c906722e441258245170e018406e80d9047e0efc1de82bd07620ae41c5816702b201142e885171442241c37187831545011602281af0e4602340418b8509b607c2391c6df083913265c8896b0ca90ce605d80b7049e11b41be85830ad2)) (q (ReplayFast.packedGroup 6 0xef2106c20d1711086e589821a811b1a4c046860d07e50236046871513021a7a1a1c74f162a291a19ec9790c950cb656b89070d210c3622b842a85af098c2b4868685a715a404342d1857e06bc016808e8583089439342ab945e28641fc408d8e2a1422041c151035e02342a440498f9e0b02015c5c100562e2c2df8082805717045c58b8515fa26044c18577005609b423b402b92d60b442e08b8b170a2bf44c089830aee01245c1807f0a86115c1db82bd0aa200e457a85a70b6611dc5c381b50806101c5c1845700fe2e2c43084eb010e06040a68a410d5a00d4196809900521414057802b02ee0104100850d09f20aaa168c5c117162e1457e85bf1302260c2bb8049170625ac03f8af50a8623cc56586ad08ee28843a884eb13d2060422c8a41057a0eda08bc353144227a422c811685971d3c31c406382920b3c268405b80b6018a159c2bb07850a4647985fc81fb03f45c842719722160c23684c6805f060c017403980720eea031c063007209c2141c8fd0c8909fe50c890711b224f2138c06300b60eea11bc1490bc615d2116c3950d3d089608c82671b7a14e411b4223971e0b4424581f084372e444b5847082432aec552411d81ce29fc090811c83bb155c0ee86250dfd04860908a42832f37ec0cb421391a6156a108cb91059e11c20fdc00d051601dc25140a99b8a371c5c385d9015106ee5018977069906165c88b370d9505fe1108aae82572364514893c823f2e442e085a280070bd400140fd8b0a0b0a04fcb8902ba09ea025c157043501264338748807f0804116400382fe000c5c88b130d2603f40bf8867007e000c5c88b13013e047c23884750fc22e242cb812b009206143ae858903760b141b883590a7a07ec02541bb80062e44589811f08e22e240bf8867007e11d43f0812b009206143ae858908d2027c28e81bb042200141a9804a81fb03f44b584710fbe1f8434041fb916a1c120c2cb2716621a4c43387790ebe2b143c987288097012c26e84470c79012e349886709960f9c19e8ac504fd0126234800317222c4c025811f08ea2e242cb84710fc205fc28e8b8f05a61234245815d09421594024875d0aee22bc2f884d70bea196a024c56517121624102828901220d4402481468257000c5c88b130096047c5c484710fc211d40bf869310ce00fc04f844d030a2e3c59881fb04020a0c3ae8577115e194c1b38a55097604ac16282130a7a188a109c36b0ece02544ee87008257047c0018b9100962c4c23887e1171205fc0fd875d0aee22bc23a8185171e194c52a84bb1662219c01f836705060804349812b04261d9c04a89290e0107ee0018b911626047c5c484750b2e14742c4812b058a0b2c1b887630086113a095c04b00062e44589811f171206145c7844d08d211c43f087df0a3a06ec095821082e715bc0b9411f800625ac5c8404b82fe1a4c0018b9103f605fc3498867007e000c5c8804b0e26047c1ea8375084e1ad430684cb0e0e0cf4562861083f727f44b581fa84232e243b68210823f000c4b58b90809705fc349886700062e4404f844d0ea6088c08f8b8900e60fdc3b186b7084e012c2ac835f02ae15943f08181027a0a24210863d0a0a13742f687790901088e001896b172105fe001817f17222c4c4b584710fc21ab43ef866084230dac0a6808b0ecd05fe0bf8b83171206145c787108257027c1a9812a8377000c5c88b1308e214f20c2c48d09161d8a0bfc003172205fc356896b084e1f7c3f0866082ff000c5c18b91013e11343a98b8900e6067c025811f0ec615640ab813d02ce25ac21386b70fc21594144812b8c7a150438a84dd0aee09c208fc38f0445012e565804b05ae0e3c363404b95961afa001c0031706012c2df89fd181617043508867013e1d5c22d8b8906fa15041f2845505c20acc4b6817f124e24b432e857702ce047c119830d040218dc08ac0910c69012e001804b170627f43a6404b809612245c7800317061a844338713072215745c486f515760bc2025c00317061a8443387131576130c025855d05e1012e0cf8b88807f2b242834003813e06145c485870d5a1d942df85b31816288407b8927121224bc49688f306ae0454100800306ae302c2d985bf030a010c1ac862308421164229803f13d606ec4b7896b07262e6a001c3ff00420d4c21084e3044a012c02483430522025404886fd088a059c0ab84f7000605fc2a4856313d6085c10883c908b204aa148c049058a2e242c382050ed2055c2058290844b0d4c1ab8b890b0e061428e8503079904ae095816c822b2e242bf812d042e0894108811508ca114c311816d08160daa3b4cb89030a04b410888fd06ad1d963b28489171e1c421e6c2c506a62e3c5c48351038e11940af8211061a04b454083cd05dd1d961b18b8886af14041ab8420830b169c0c2422586a60d64112476182a2053235fc2b30d7e15621eac19f171109fe3a58a7f07a909c62a0869e845309c413f4225845208923afcb830d262c4c43387750aee17b4457874b0f2217c41f3875f099512d60af84b48d8f06042ac42f18aae291c36382f08c1f183c0a444f18266291a1f3cb8310ce13c204fc2f5013d02e65c887cf0561027e05c809f172225ac3568b1308e21f7c3f08660813f11a45c480b917220af428e8b130be2027c3b082bd01722e4458985f10ed2) (ReplayFast.packedGroup 6 0x92c032809b171e2e245c3809f00a2071420c8b84838b19f401382be836b0ab415d82ee83430ffc38f41858dfe1c0c04a82f880cb01945c341538b0612f209ac1811489037639f8b90811b216c29c407d8e32161c23e4065848a01f40668b85083202343888064811b01f45c28b89083217a4388822280fb093c357890713ca01f404d8b850d5e241c4f4845913ca0e0407b83ff171e0d844c081a101ba092c1228135008a2e0c0af832b011904d61b383d081371c445c2407d8702168a032cb89171e16440458064807701f412786af00762e0c05f809b026a2e240a983631721054e5c78a1d038a0d8c0c24135971201f412789770529026e01d8045170500ee5c4807d049e026c01d81dc80ab2e240ae83670aa618d402a8152819705743158509057e2a8a01dc0cb17122e1c04d815d026a092c12286af12ee287448389f1036a211442487e10fbe00ec2be829d029106d62c882050416025402a81f7143a25dc002857d07aa1aac28b80dd0ae6211c18181b483ef00ec1d388470dfa03740fb429d8c4e1b0a065cb89013601f412786af01960a7204dc24f00fa2e2404d8b910b0e0c7204dc09b0d5e093c03e82d1171e2e2450e81c506c60f12168cb8912ee0a5204dc07d049e16844bb824f00fa2e241b18b8f049e01f42d08b370196092c12286af08ea0f145868b11108a026a11fc45b172108f64bb897b0b4507fe43685068207040c4a34135971204d45c180bf0d5e07fc4bb865483ff01f412781ff00fa093c56b823c83ff077418e8b8f0e3229fc0ff423d83ba2e3a09ac07d049e08f41258245026a2e1211ecb8f14fe236456b823d09721c6418e41358832113409a823e853b241c32581f312f60a7211fcb8515761dec433868883bb2e442c2831c826b1ec45c240ab8c56057c09a409b971e2cdc51488d9061616940ee8557096e2b4c0af83a90a1216a203ec07d17221abc4bb8a1d01562e1404d89d708ba1a145c78710815727c4483409b813601f45c889770c9501f65c289070ef62aec5528489171e1c4202dc05d00fa016c055415995762e1204ec35305a1026e26a86af047e2e0c05d80bf016e056404d806905ad026e5c180bb016e08fc35780bf02b2051c04e809b084e258403f8569066d109e5c18724844f01fc2b4839282b328745c88977044e071422c8159084e0ec403f84c900d2051c04e839288ff2adc4368a05162211fa284c62b0d56071a26ac4d50f9e2e443e687cb107a21243578551092a124c2f4838b170628742844551970a13543e687cb0d021172284c6430a8d135626a8b83017602dc28484c108da2e3c2a8877b170914261c48b91030a25dc28444d5943a13042ad86af170a13543a78abb10fa2214483845d0a8a27a424489f7140a2e3c18a8acf148e2c745ce455b8ab60334067846d0981156e5c78185120e0334067838908ba2e122abcb8f1452077411e447b967e221456a847a898313045c8455195ae1aca29ec3d50a9113563bd868a89572b2c3a784d4836b25fc2554043836a010a1ebc65707ad0b7e47982de8a7321f40f34359920e0d621eec20104ea0f721a5cb8b0ef60d2a08ac115171114262aa8b8e8847108c22c82568a0b260c4c0857685a30aec19a408b970e2e3c0ae85170446022c09d82d0821f1ab4510810e80672b34520402f817600cc01741b1970e06bc5db81b08a07140c4868aac8a07088455544f98baa19ec05444f79302260c16782210b95138e4bb845a82f31dec0bc86d3170d13760bc877b170e1be416344d7971e2b5c2f7415387aa054c0a644d1970a1d3c55d8477044213c2265ca2111e61b72263c07f05a5130e1be847089832c5421342cb95960b2a251c50d0a362e6a23bc74f157604e2237cb8f15ae08f2220c447088111ae00f8628843b0da410e446586f20d3222dcb37082630f423c44558d62212c1634453972211bc1e3430b95ba0c2a148ca21052106965c884890b7e06920cdc5b903350c2e516830a889b2e1c28b8600888b1c3408943af859e2e420cdc46b03350d7619f8b88846f02d46d1819883d30ebc0f4411d823a2e3a021c043170d08b61ae8236844b0684116418f831e0892017c011005d0b060c782c0837306e45c543cd90ce0f3221dc75117150d5e17a835688731d645c544318e722e42175c2eb17210c765c8831d0981109e5c8847d18b611c210fc21f1715106e5848b9087870f0c796441780fa00e2209c67f17210d1606d80e317222cdc1a2440b803a0064054401f8046007c05442f984020812129c2fd04a616445c7832d1709094e17e8253065a2e12129c43105fa244421d8439170e0be45c7825308ba2e121ffc2bb08060f021fcc9830b59094e0ae8b8b0da6094c13a81830122128c0e6820e81df00dc077417384ca05ca1d6cac916220eb21a4cb8b0ef6105a0b5c16b06910f9e58d8b1f17390f962c08b8287ab06bc1b386e685e32aec17843ad90ee11fa0f4c2bd075a07a4520407980fe0ee41de8087014e01e2140cfab1fc60a021e6c26d0c3103c6078816087671ee41d943c984ea08042fd43c39e5e104c20d4161874e0584337870287771f3c58a847c82230174088439385720ee21a3c221170907060a681c10339010e1a381af00861d821c7cad70d210d9e0d7802d038d0d663568351944203da10fc2331876087a1a6c07d080e)))) (q (q (q (ReplayFast.packedGroup 6 0x58c2e786690146023203ec55f087600fc022848917222e145c4859102ba09d45c1869310c21f3c28b8555005a0e0403e869301b20dc42b0408d851e14f203ec98113062c544ea859d09a10186430848917221f3c0f385050aa901165c28b8f0e2100fe030843b00fa01142af803f03122e2413a853080c302345c28b8f00c22e2401f836280c30bdc0308983130215dc58a87cf15760d0c24c8a4d0ed5023601f80dc80fb023403e8b150f9e2e0c5c2874f10c210ec2c98b8904ea0574278821907c1023603e87cf171e2e245c28b15007e2e0c3a7836305ee01844c189810aee2aec24c810080fb037401fc43b0abe17041238b910f9e2c545c4807d041e157c21d85c117222c543e78b8900fa093c1238241017201841c081a10abe10ec2e08b9100c2260c5c289810aee02343e786ad0b360bdc5988b270e9e2c545c4807d007e0c441d68a21050a12641958ac502be0ea4049818483432e0c03f8457007a0682107cb8f03e2022c28b815d0592083c016836a850b260c38a86a10f9e260c4c082cf0b3600fc0d9c7790365066e142819a8877145421d8b848a2b157c1d28b88857f18ac15f45078d9e0712007c00f171e2e240cf8275091e0b3408a8146869324341a444e79e32139a179c46905e61b32273c4e71e4a06e628381b90a2914b676486070a59157e20c8b8489870e04261454d9d7e3b4c1394415885a1052046c7cf0119068e0d186628047008c01086ea895b039407384ac8037006400d86ea8a5b18c421683c689832e443e784c08a332e3c20c843b09120eea12ec25d1c0513c65c2877b15761d3c23b84f089a72e146d185d50abd06b6315815f035906a6315815f035112e65c788d915ae12e409781f484bb368c1b0403b84ea00ec12e421f8ef6087a264c03f09921f3c1d28b88899300fc42187cd0f961a040908b848963181c25843c79d7a01d2099c72f068104065c285770c1d03fe08080fe80eb13fc28c403f920e2e1422e86a1026618ac03a8b850ef62e44431864300c2151416786ab007e134a188ca0513ee16641888ac5148d04ce5c286a110c60a7c09985c108ba2e12099c52d10c62e14350829f0ef60df4315874f110a21f45c485870d722e3c55d83c708ee291c099859909921672296c45d170900be036802e87370bf4223839a81ff03fc089437193fa11641ff43698e320da41b8446b8d522e3a208c3ef0e1e3ad4208846b03ad10265c48dfb067e1022258c35b0c610c3619f86e884ff01fc296412995ae09fa071c1290151038675e84b081b72e240008b8701b600ac0708711170903865c58189064e12541b140db81c6036c16780e100c6240c510830d099a2e0a1bdc37f06f5119e2a68b90858f2e2c1638be308cd158e22581b90a1512a6349885f0951157e39b872c8a3318c428c81b98e363b4a017c02f028d00b65c381890c0600b435c40df81be03843f081b88673296419c4119823215c46da824881471a9405184a0878f0ec458a83c68abb1c642c284b88087010c5c3455b867e14e22a9cd330aa5155e17184128aa7187c0bd4043880e100c02145519b460fba2a5c37d08b50c8e5c885830645116e2c2845a8a7337e439640fb81f615c46da87368a43368c1b041c9869e072228cceef0ba1145677787348a173bbc28545079dda1cd2181c63b060513fe31d8ed889f318bc18144b18c5e3b62118ce1b0461109e70d8726846f08dc6f9400b846e002a05ac0b51be10fd605a8df287e302d4005417582ea0fc21f7c17507e90d860ba8dee823304641f742678232099a07dc0fb07dd032e0658b86814b02945c4405580aa2e1a045c09101150476075811c84070d845c5418f831e080a1ddc4b117110c2618484268437086c5c842f787762e42017c2f7005d138e2718b90887710ec5c542c58dc22e42161c2c317210076162801c89ab258c39d44cb80a228821d3c2cf0995072628783a70391035648580d48993062413185c10af6288402840d58c4e035214ecb891bf60cfc14e44bd8d022aba25bc15f170e2e2413a829683f7004c0fd41ef88ae2c541dc82bd09b5025e04b81ee861b15a41be807f0619126624c874714ae291a057c20104ea02ba25ac37907fd12c65c382750312105a21dc77b08750a46356829087a30f445c84103820624f2139c2730e61084e4798981042511f65c883910ce1116e2b4845a88bf258422f445b858600ac244855e889b115c1c944278b8a152a20bcb8717122e3c28b80a482a70df40a943fb88b2111c06c43d1891207721e7c9070db1089e22b8226878b17dc5c543c39716171433943a785ba0bfa10ccb890432082a1b0c1830da50d4e5c48b8f09120292161c3c718160b0a19bca21030d08361568b890e561c64106432f855a105c0a6420d97120f3c1fd8bc705b20b1425a820c81072e1c0418b8881271c64049431d80a22882149c01700222e442478292856f235c2b3416b82d60f0a052cb87171e0c1c15b80a500a90c4e1c684fe8607145428c871b1dad092608c8248860305dc33641b597220e1433841af86020cba047c367011e06ba00ec023003a06d2177cb83074e0c4a168cad70e45003e5c78521001d0a3e20e84b1051d0a767038e1c852b2e441be82708497014451042079626081a122c6c109f107de1c4836281370df42b4803880cb21f43804051848a) (ReplayFast.packedGroup 6 0x16440ae8275067e029410f82050e1e024475f81d909fe158c0bf81890b920714045417f9e3206e412784e717061a547db804b02fe08fe27486e513fa0e820f8cb8517222e0c37b8b8717162e3c22384b51576241c29285eb03b72e1c5c482a502ba09d405283d483b32e0c139831b03e104c63bf864281972e4406586f71705032e0658b89171e16445c38b8b04ea05741028091054a2e1c5c88b8b03b2076c0e881310bfe111c1bc8393030504c636d83b7047e2e12097c091170e2e2c13a8b8f0312022c27981c50b91023e5c38b8f0b220574052808e81970ac45c2813117062e4458a8abb08ce1d3c065847709b60d0c4c186831182098411080d50b9e04bc24e413197222ae45c18b85051a185c4398131068505fe33b82791f0605fa12ccf19064a173210fcb830c3e09620a5c32504dd04de33b82791f0601ee7c38285029604dc1b2821f1f2a01ea042c383010905567d28155094a193a146cb1517062e14146887308ee195c347873c821304245c142a584ea1c82146cb85059622b414641098cbe04220becf19064a05f2147c6970d261722146cb85044212ac5c241dd88da0772143c3250a750a0602886ee822f28742d240219b4637945c383ef078634ca00cc019171200842b28bd90e3d038e38780e3000a045a12ccd1d1a6615420cdc51b033508c65c482750b11064e5c58275032508661468447087d08563f0897f08f1038e6f28b891bf60cfc07141179b4634745c184d3022d038e071870e84171f7c3c084a683fb2e242c88564814b164413a815d042a1cca030cde51b460294374835c8037006c03041a38e62068a011cde50e6209cc01180a9081106ae6f283410355012e0dc804a83e33ad420641d79a3a154c5c141ab8e86156c118419f8a9a3c320c9cb8b0b8a064c067825082ff3e1c1428137043e07f430a821880db3ebc036417786f217141cd414b850e0ada0a1cec9082a075a09bc1d30a6e0d947ca411783560fba084c7070ca1040e4bb864a81972e444c084ce815b2e3c7ca814b05ed020e55d817e80fb3ebc7c38f9900d901ee7cc81711f620a3a036c1d30501012e78c832502ed00be03d8407077d00760178b8502122e4400e890f121a1aec025401d80fa2e1400e802f15ae1a4427986c51711012e3a78b151576291c081875a805f01f45c58b8904ea2e3c00e8b851576241c2f5802f09e61234245838b04a100be5c28abb00fa2e2c48385eb171e2e240ae827502122e4458a874f0eb6291c1f1802f0efe1ddc5c887d30d7610741ca81370a4a0b141b3853d0592016a017c1210efe2e4458a81210eee084200ecb8502122e4403e8b8b05521d3c58a8abb148e1d6c15e80cb171209d401781030fa61f4412c8681003a0e0409b82cf09ee0fa411085e302c60c2428e84fb09ca01b425e834f028e18740ab81690a7a14241168116805f04245c8807d17162aec58a874f0eb62e2413a86e3057a2b5c483832d155e1dfc3bb82110fa61aec12c80ad11a613ec27284ef0842020c1b68608803b04245c88b1515761d3c523875b02061f4c3e88681171201f45c5827515020af416284230e32293428184bd0b5e16ec27d84e50efe0884056800106ae188c210802f003a0d540254103972211c415281371306293452b8221055e12f2065c10917222c545c2874f0eb62aec52382a900fa2e2c5c7820b070204dc4c18221171209d40ae8591033e241c1f18525155e032c04781f1083e00b4045814302d2101c16c8a8d15220f2c1558102862308841f1420b971e04245c88b8515760aa403e8b8b058a119c38c87d30fa22e2413a815d0416193c3408525093e0f52154c07d1716062c0c48b8515760f8a11fc2bd0e9e2c543ad41ef972225dc11f41778a4e0c42084cb85021201f45c486d1065904264838a2100fa2e243688b8b04ea04243a78b25157617ac12c85c30b8e0d82084c07d02122e245c7890715762e2c2f58491091e0e2c13a825a821b05dc22883be821304241be810d00fe07ba086c153171d04261918b8e82072aec3a78103128a2b6c08683df02120aa43d543bb9b4604621d6cfb7081d0d3e340834e86c303dc353836083df150c0f740e38e5a038c2a8437182aa049c0a54361844204821a7c5e30ea90c4621a831085ef14cc17b42b7843e0ada19cc1e702e10c7e6d180fa8623173418843179d92147c21684f8862314cc33b82f7843e1c5c15bc1711f5e0a3e207821884ab3cdc12a4287863e14d2142c31f1f3d074e0e98534849f3c94295424787e2143a005c00b0a1d09061a7850e843f3f8c14342199fc60c5a107cfe5050d05be7f2816e83cf3f9418b4045808a2e3a0d9c2b70291016e38c833880b3155c5c8405380a6016402d408b978e022a0cdc58f0335003e0078b8683431a6c1fc41758de62e2a06fc0df171505ae34e81b2820312a45c540a5814a05d205cc4b10a59029608c836080df01bc0a34093864214a203ec07d0ef62e1203ec90700fa04845c2407d807e13045c4807d171e145c5c28b8f09121ab428c83bb07a2087c27e820106a501f63888b8480c312b40b540558baa1042027c2bd0b3e0cd2022cb890b0a057431a80a500aa11b402780a2807f157c21d8189007e011428b848917222c543e78b850e9e01f4158859300c2155410088470702260c4c0807f08ae2e240ae806d0cfa)) (q (ReplayFast.packedGroup 6 0xd8c24a8493074a2e140c48a21000a012c5c18abb0e22241c56b80d50b920c9c55787770d1902361788004810b2e0c30980848017002c045c3bb046d0216384811280cb04cc1868539084d012e0028b850659009678c8325004a0d6c09b404988660a1c0a540458b12083201fc0e501e1009e5c580c304a100967648131026e10b42eb40099d92067a002cb8f000a2e242a58008801f1dec3ae400997061a540028045170e009401f8b8b001e241c5108b8f171209d408a8009010a2e1c5c5827502ba0a4c07982030306009c0e386ab0d222e12022c02517061a540228b8b170a01b41a4845c808b2e0c00280450b86192c19e897500962e12022c00500122e3c5c4858502b100265c1800500122e1c02280250d2a00fc5c585c30caa2604483833700962e12022c005001200945c18977143a1a5408189070b2a170c4f88b8b140a27dc0464009804a2e0c34a8b87000a002401f8b8b0dee241c1be83fb009201145c24049971e2e240028b87004a002401f8b8b170609d431a8095015a1a5432a898100962e12004c977013e28740128b830d2a0014483859513e2110450289f7020225dc50e8695120e27c44fb8a050b2a1bdc0818b8717122e3c13a8635012a05bc3e780490012022c16d83a900c905be1be8907008a2e12080cb8b011b1f3c0048100808b2e245c38275171e2aec09085250bd61af40678044804b00945c5890708ba2e12030cb8b0ef605d2012c08d000a2e0c34a8061000a05bc2e1802480c3003c510890700c105be0468005171e2e242c282ea82b30df4176408d97061a540ac8005011a2e0c4838a210b8619ac19b898100962e120acc171170902360b78b830d2a02340b88b84811b00145c48b830d2a2e3c5c3815d04ea0a5c37b890706fa0fec1b183ff091e060c04681590a4905be5c1869502de05e40b88b8482df2e0c34a816f02e22e120bcc0051706170c0814101811604045ce4009910a00220b8cb8b06be0d2c13b845c82df25dc0028b89171e2e0c2b4837d0c96241c2ed8491091e17a45c281790195055618f825c81ff03fc381412f9f2a0c940978f8304f21c5c0e9816f02aa0ce2003c18f032e3afc003416f9f5e05ba0aacfaf075904de22585268263142c293412f889614a2077c0ef170501160228b8681e707745c840e3842a2e42065c489024102e61058b8a815b1f4c0d040a1849a0c5a042cd1d04ce027c6998b830c3e0c7c1fa8521085e091c5c3803f1c4e0bfc12683171f060c9478c8fb71d9200142e180a107f60a0c7a18f051d6a0c842938435010a2e24002837d1b6a2e1c5c1809f0c3e34cc5c78d1d07fe02940548da30581018600285691a3a099c04f8d331706187c18f83f51b6a05ec290842f1f6e3b241238b8f1e32160c1be832508fa0bac7c18f4301420fec1418f0507fe0d3475a80a90a2606ac18b83210a4e10d40428061170a117471340a18b8603da04fcb8f087a2e1a045cb0d16522c2a042cf191e0a3e545c780b91d7a096476986770e2e14dc107817103ce103c7d78fb11f4a3e9c0798f9909b218a40d14025970a00145c78b8306fa0cf4325890712ea08845c4845b02410016002802508322e1203dc239064a0952002c005171e2e1c21e40239a3a368c1248dfb1bca038a002c005170600943498b8517220d7c0118a2906961dec06a87e1087212fc1718395110a15145688b9108fe01ec34c4005970e2e0c011802517122e3c5148517031209d430182bf000a2e1443386930ef62aec04281610e961ec40ce4085970a184c1d94005800a076a02acec900a901ee4fb8b9d05b61a8a03ac4b5065d015602a814280c334746998060804b00940118b9112ca2e0c2a7406d970a21cc0984025970600945c881030045012e55d8310805b0ae4042402586f2111c5c58023171e2e1c5c48275054a027c1ed8091034e060c31981cf039a0ef2011cb87171e10f45c8802317061bda011cf83170a0c9478c8f051a3a2e1c5c1861f004600fc13383bb1bca34cc0128e2500c20fd40e482dd05fe0c0c190852717221a4c7ca8b8f0ef60d7c55d843901be2e246fd820102ba0cfc10f809f0e1e024475f807504b208ec016844706f212d420c8b89171e2e1c04f809102ba145c17d808b02760232016cf4303b21a0433b86e50242149438b8f8705f6022c7cc813b00da0d9c0aa4025970a008c20c8b89170e09d45c7815d0b22081404882a504622e0c3498517031200b435c808b03b60ab412584f509e6138433e82bb01421bbc01281cf0082019c1da82de80472e1c5c7843d170a3e0c7138d1d04ce2e1c1dd83f50196379416e82ff039234cc5c1861f00c20c0c5c58f191f2a2e3c5c48dfb0b22057413a833f014a087c102870f1d7e13fc2b1804b1c4e34741338b871b6a0eec1fa80cb1bca0b7417f8d3303ae2e0c30f80611f062e2419f8dfb043e1c3c75f84ff03920c0c2b18b8b171e05742c8822b014a2e440bf85c50b6216f47db8da300461bda025cf4303b21a540dc84e7049e01ec025823f026d01ee0978fb680472e2419f8b8f0b2237ec6f28f191a3a3c14192844706f201d429384b504b202a411d800700463c34790817d00f602b412a8401085217940a1417f970a07c47a18e271a3a099c5c383bb07ea032c6f282dd05fe07246998b830c3e01841818b8b1f2a2e3c7c18b891bf6) (ReplayFast.packedGroup 6 0x7c205838112d626044c18221055a023415e858b0eb61d143cb806a80bb2e0c16a800a80a31c6400c403d87160dec0374013807a288400985c1170e01445c440578d621ab4310405184c60a04362403d807a00345c18103001500f65c38569002606242e0803d04c601442e080bb06fa19e2028c57b171100f6006890714422e0c002800b099a0cf456b897501062e1201dc18900761862009c04b0026010c026800d120e00f422c8256809b007418282d6807b004c025801d04c6131c0068907144203dc34a804b012a0074131856903da01fc151805f007a0acc0a6404395762e12009c01315762e12009cb87009601fc2b4890708ae004c05d8725070200e413f8b85071e010c5c740138096098c03f856900260df4226818308c609d45c44043809600742b48263052a2bd40f4403f877a00f402e862c802710645c2400d970a004c006877b120e0482006c00d078a2e1a00ac00d078a2e1a009cb87001a0fdc5c4400d970e0224042839f019a004c00680510096062417e800b000a170c021804b03122e0c2e18089010a0e7c00a801313fa2e24193803f1709010e2b4844702e60a6c21881b503f608643268313009a015c15d850d008604a40d681f48113170c042801500261bc2042c05100960bf42e183850ad2111c0da8679019e10fc1f5800a80a3241c005800500a202144be84d507560af42238312810b014406681650b86012c4838b83171217245c28577010a035c306869e810b01440b285c3009603345c485c9170a15dc0c481490dda12dc194405180a22b5c0024051971202145c4804b0336161c2e1839100160bf400282750312241c095862b057e07e40af81a90a92071c11582050192085c1f6844300a210fa042c04b0b860bcc028c0cf03ed013606980c501a208a412f40479712098c02386b10d5a14bc5c3404781122e4402389830ca9011e044805108ae28840458085003a098c03f8b89072e2e440b38715008e0fcc1c089810c4e01ac0618243009a022c0b3822d17090136026801d171201440448a2102ce1c544f4808b1722011c4c0806b0daa098c03f8457006e03b42dd85af073a02640938b9b074613ec1b9404d87fe1c2c1b5804c81172e440448b89170e098c13a808b120e195419b8981068d022e35886ad058d01465c4819104c6022c5c48a2100a21b145c3408b8af62e1a044cb8907ee2e1a042cb89010a0fdc5c3408586b22e2413180ad0a5e2e1a040c01d004d01b622b82bb07fe081c261406b8292178c2594031861e06340184067817e0252030c089012d0116224827e808706fc045403f97062aec0ff8867000a2b5c00588d90d2628a423d810b07420f94178855d0b1900ce5c580050e222e12013c0270d2a2e0a013c0270066002c02580050b82138a019c00b000a07bc0198b8313fa19945c28873020a2c9400282f1170627f41d04033971200cc5c3804b0c32078c0e8800b0b0e026c1ed812c80672e143888004804f2e145c38b8b004e002c0028b8302521324030402797061a540258b8701be03945c585c103122e0c00580330bba09f42ef8027018e0e2411e864a8067012c5c3851d01be03945c585c103122e1455d874f170621cc17a800b143a010c0b4865f022e0424383859d007e0804089844508b218ac07a8251013a01ac17481c105120e1c03382bd057200cc3f183d71712113c2f480448087002c50e80df0ad2012c5c28abb0e9e2e0c439800500da03ac07380e9020e010c30980850bc20bbc55087770366020422c837d085503ae5c4804b170a2aec002874f06660e92072cb85000a1c4201fc00b170603ac01f40df801607bc002401d803a2e1a024cf0507fa0122061c0ef0daa0b82048c09104f502b64838094814300745c3409f972215a422940958d620d42046c07f060215b4086408b836e053202acb89009600140ae84af0a0d011600587770a8d010e5c187090016195c33a80fe804b2e143098484801700140058b8b0e222e12011cb8b000a2e0c56b877b0a8a037c1ca400b800a002c3888b848017012c5c18005012a2e4434a8b8500161714072400b97122e1c04a8b9114422e14011804b0312002c5c482750a3a11cc30c826500862e0c34a80951722001456b80e507f611a40568379034e0114378815706cd008e5c1869500962c4c4fe896b0742186c04683cd0e25002e0058025009605dc5c186a100462e12012cb89170e002c025822f17061a545c28023800a02540728b908017002c00287111709002e5c180050d2a02545c8804b170a002c2e280e480172e0c5c280050d2a02545c880e500962e1c5c48619031209d41288d1d1b6a002c045829d067e2e0c30f8d331bf605543a180a11d92389c3748607004a3e0c5c280c31e0a14b412c823b046202b42128437120e3e4c6d18325000a02545c88b830c3e2e2419f8dfb1d923c6468e8ad7157603545578777074e3ad42eb8055000a00241fe80230c522c5437140559e4205f403e8255085201546f28b1509b6027c0f181e5085503965108ad7120e19540c389810105030e5c180950dee2e42056c04b170e06242e28b8904ea0944066863303261c8428b80a502ba19f41ea81cb090e078415a8558813f2e4435d821080fb148c7c1836500f90256025809500560e945c44095812a2e2c0028b850e2102565c4804b170e))) (q (q (ReplayFast.packedGroup 6 0x40c5c8407980060b0a03ac337172101ce27b8b9080d711bc5c8406383762e42030c00301f90176001827080b70cac5c8405193022e42027c1f3172101164c18b90807b25ac5c840298fbe2e42001c03d170a000c014804b00fe15a40c0874505ae2e2c22e890f121a191c27582e5053d00f60148b85009e00f40148b85009625ac1318045120d013e5c58418808b2aec32c804b0242030426e8b888083021c3a0403f80fe15a413182d30162044201ec0290096115c014804b000615a41be803d04c601fc1698031000600a4025803d06fa003413f82bd05ae06045c2875b15ea1952018c0030d621a54018403d971600a4483845d170900c603f803c805f01741de4029971200a2015c087007d00a60158b8b170a00a45c787108057004c0148b8f0056002c25b8ad703f100ae015802f04c61bbc5c3402f863a1b445c34029805612240a94003803a009a000c02917120fdc5c5808901161f7c3f0871512d60cec4fd89f308b20a445c28003144201140398253010a000409d803102c61de431381950082051c25f8037027a00bc2354031970a02140448b8907ee094c5c5804501161f7c3f08715144200a44b58291067611644f989fb0002013c1d8807305ca1504457806b08ea12ec5c785f105b2137c28b815d00b600c40a3404f811200a44b58b8907ee2e2c04587df0fc21c540228b85162601440b1803105ca1504457806b08ea12ec5c785f105b2145c0274051970a02140448b8901020fdc1298b8b008a022c3ef87e10e2a2884014896b05220cec22c89f313f6000403981470bce010417284df0c91013e0ae805a80832e240398b85010a02241fb82531716011404587df0fc21c54510802912d60a4419d845913e627ec000814702ae04ec58980030ef2189c0ca84bf006e00bc5c785170e3a19f435481fd093e15ac0c0814d06ee0cd415e875a805f0c2c1ba82a7062a2c9c01740019716000c3f0800104460b942bb830b06ea189c0ca84bf062a2c9c1538037005f013c329402986f211245c483f71716022404587df0fc21c540428b85005205a4232802f003201441d882bd0b222e3c0318705023a1de4302402986f2020403f844914422e241fb8b8b0112022c3ef87e10e2a066c0398253010a2e14030804100c20de403f844917120fdc5c5808901161f7c3f08715033601cc129856d00522e241fb8b8b0e222e12014cb8f0446145c38e815d0cfa04ec0a3822b014605142ac814f05b2077c0ea814d025a0f4c1e08029057a0b9416784ba80830ef41dc84050806100415e807500c61de431f862702d6065401b8393028e179c0a6809907460e1c0208377054d01d615e87df17122e145c78223087a1c740ae867d083e051455d855905b20f4c09a82f90906043c31382e5059e174a014c449010a2e143bc863f0c4e05ac0ca8029006e0cc403a83a280c30de42248a2117120fdc5c5808901161f7c3f08715008a02140b1803105ca0b3c03083b10ada15bc20d871900f2084c10483c1035e12d420085010a7e0da203cc03100fe11245c48b8f0a2e0574051814d00e218ac2764061810201fc1de83b900f2101420082ad057a08241358269094601840a884bb171e0b6438e84a0811701145c48073010a2e14057808b17120fdc5c587111709022e5c782230a2e05742c8813b06ce086c224807f06f2028c38f4045970a2e241fb8b8b010a01cc0228711171202bc5c78223091204ec20b40459712161c04483f7171601cc0428b8515fa1f843ef87150892288419d8045052227cc4fd808b1716000c3ef87e11712161c00c80db06160b942bb869f02c6189c25f8037071215ac18a86530af20af41e4821d0c79022e5c782230912145c3bd813b060e051425f854506a60b645688adb0402144414c84c50d3e2a342bc4045872216fc039804503ee152c15e81630be62e3a044cb91078a2e140d28711171d02165c486ad0df62e1a041c2e5172100c605e803080eb11242308401024e0dbc0b64033801a00ca037c90715ae020a036c189031604845c2405f8516089a00fc01f170d0176053827e807b00fc13f401f807a2e1400f8b8f0659007e01e8b85003e2aec1f1401f803e017c01e804b170a098c02e80ac803f01d403780a900be00f40258263003e102c03f82ad08ae0aec1ff81a7016601b41bf8183171209d422a865480eb00f4025801f08162e4403a807f055a026a03acb8500be00f46e28dc70f7617e455d890714420d84090869112d21e1c56d860b07ce171a037c0a51711017e01e8b851576012c05f826307c6017626e8b8880af02dc009403d80ba017c037803d18aa2584005805701b100f602f838100ba06245c2803d1722047c04f8493092a2e3c55d8075001625e44ba822105a101d6131838b0af62e2201ec05f12ee002c03f840b003e0ab41c08b8508ae069c2c586df07fe0f0455d8245057a04e438281810e8a2e3c1678163063200f2037c06f000a0fdc5c4406f801a2e4402f8b8513be26044c18ad70105017e00f840b00be00140058075001a104c0f583b1088e01ba03ac05f00162e0c325406f86f201d202fc05d0312098c5c48619099615ea02ec5c50b822e44483805d00be1c9413184ef09e62e144838189171209d404786670a5d01ae028847480bf17142e08b91120e01742dd85af170a371c6e281bd0386) (ReplayFast.packedGroup 5 0x12400d826e801b2e1c5c48b83001a09d45c5800f17090036025800b001a00b40028b89057e04a2016cb871712012c5c18189170a2e2c1e680230d2600d2006c00d00022e2a006c00100162e245c1804b170e00ec2e48031170e012c0c48b8904ea015416680cd005a056c0e5872080030034000403f801a0a8201ec00d00d500e60068046804700340114037801a01f201ac00d010900ce00680e280630034040402f801a0162015c00d00e900a6006834480430034031401d801a07aa00cc00d00a1005e0068028802b37ec5c1861f004e012c68e80208027009c6f28d1d1b4604642da8dfa801b00540068b8b00260e3403b8569002e01e4005802b07b200e2006c90700862e2c025808b0302000c0068659009a095a00bcb871716170402b8620801b00345c5801597121ab400c40018d5a0002008cf05064a024a001cb850006106455d8b8900962e2c13183e30eee1374039872480072e1420c804b1716000c05b80128007012c00a809500fe2e2c131856906fa00dc22b802f0072010401a80f9024a005c7138de51b46066405a82411d6a08d401f8d3301f60b7417f84f9003a00c402986eb006600442d585b7011606047a1801f170a2aec78280d90caa03546da86d50dae1cdc24080650eee0f1c070839904b219dc001403786fa00cc5c7856900962e2c01b80b70176017201bc01511fa0df404a8569009601fc5c58263006e115c025403785ce005a019cb8515760f3a008c04b1716022c00e837d011a023c034813f0282126c008849680072e3c0438003025d0066019890700320002019cb8f0e222e1200cc56906fa018401980cb170900065c38019009e00f40058641000210645c24019970a013c04b8b8f001602645c380010c820bec3bd89070a8a1aac22b838107fe006401b83af00b6057c022804f012e2e3c0058099170a2e1c000864100a20bec3bd89070a8a1aac22b838107fe006401b808307ba2e22022c1fd05f601145c34019970e09b413182330e3a00645c4820102ba011629e8091027500de04b8b8f170e10f406b804f0016115c04b8b8f01322e1c000864107020ffc028804500fe2884313874d044a00dc5c4859102ba01c402f8184813310645c240978e222e12027cb85120e013c04b841900022e1a04bc0050e222e1202fc1230d9203b2019c77b170900ae0058033170627f422f401780560ee2008c011002e017a00ec263003a131a04ac0a1004d008e0118b9080ab01545c3408786e2021a048c0911711023e001809e811b000c06e408b803a0b5a00ac0151715007600e80268113009c6f28d1d04ce02d2043c3650009021605c8b908103)) (q (ReplayFast.packedGroup 3 0xc42e28b8b000a005c0114005800a002c01f8b8b00662e0c3498b8500521972003c001000e00345c38b8900962e0c30c826d051e2e1455d8b89170e2e2c13a804b03120014005803f170628a401880d503ea12e401e84d70786057c05581b102c2184c012811b147600ba003c00d1f26002c002801d1e0a36d45c380271bca0224120829d00262e2419f8743049a37ec5c1861f007e012c68e8317006212e40008b8b1c4e0f0c00a801f0dd234cc6d1870f0a5a050c0038009002210cc1438f830476003c7828dfb004e37945c4833f1b6a2e0c30f801f1a3a050c219800b1d922e1c0108eb5046218a403d400f806e) (q (ReplayFast.packedGroup 1 0x1c1c58019044601bc5c2400397120014001800117162e1c13a890700da096c0334007800a241c0008b8b0d6202fc4f24005970a001c025800b1706) (ReplayFast.packedGroup 0 0xa2e2448380011716098c5c380030a5e1bec0158a210072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008240800800000404000800000000000001000a020000024100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008240800800000404000800000000000001000a020000024100000000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008240800800000404000800000000000001000a020000024100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 50, 53, 77, 85, 87, 100, 159, 174, 182, 207, 219, 226, 229, 235, 250] 0x40008240800800000404000800000000000001000a020000024100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 25 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j7.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x17e2ec5989b)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0x120890))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x14624c41803) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x9611421803) (leaf 0xba1540e815)) (.fork (leaf 0x1622a452889) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae31c61847)) (.fork (leaf 0x1ca1d432845) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x13225c4a889) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439855) (leaf 0x115623444))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x17a2ec5a8b3)) (leaf 0x1762dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021842e859) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x14224446889) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee3646b897)) (.fork (leaf 0x1021c436851) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xda1ac2684b)) (.fork (leaf 0x15e2ac5388f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3746684d)) (.fork (leaf 0xf21a433865) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x5)) (.fork (leaf 0x14227c48821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021e43b839) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xb956b236)) (leaf 0x1ee2e45b8a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 93 [95, 89, 77] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 50 [58, 34, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xc21742681d) (leaf 0xd159b244))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1e23a472869)) (.fork (leaf 0x19a2b44688b) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xe21bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xda1ac1682b)) (.fork (leaf 0x17a2c45682d) (leaf 0x1518f2))))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x19e3346588b)) (.fork (leaf 0x1ce1a433827) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ea1d432835) (leaf 0x138840))) (.fork (.fork (leaf 0xde17c27847) (leaf 0xb155b2b4)) (leaf 0x1e62ec59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ca334628c3)) (.fork (leaf 0xd619c31823) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1aa2644a815) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f23646b899)) (.fork (leaf 0xf61cc31853) (leaf 0x110619430))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622bc568a9) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1161a5) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x11e88c)) (leaf 0x1822e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 51 [52, 19, 115] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xf21642a849) (leaf 0xcd593242))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728a9)) (.fork (leaf 0x1922a444809) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e234466891)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x7a0d416825)) (.fork (leaf 0x15e2b45588b) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1b232462889)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17627c4d893) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xea1cc2a835) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1c631461883)) (.fork (leaf 0xe61ac32863) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ee3d479873)) (.fork (leaf 0x16625c49883) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd216424809) (leaf 0xde1ac33863)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1de33c658c7)) (.fork (leaf 0x1d21a433849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x6a054)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca38c62865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe615429843) (leaf 0x11d80a)) (leaf 0x1ee2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1be17c2781f) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x19e27c4788b) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1de1bc35867) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2c4578a7) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3346584d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1dc33837) (leaf 0x1398c2))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb5563234)) (leaf 0x1722d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1ae324638c3)) (.fork (leaf 0xea1a432845) (leaf 0x12789e))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394568a5)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x10813f) (leaf 0x15222414809)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ce38c63867)) (.fork (leaf 0x2022043e871) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11f88e)) (leaf 0x1f22e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 64 [62, 56, 128] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1762cc5583b)) (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15224444809) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3284d) (leaf 0x130830))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22e454889) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x19231c62889)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1722644a889) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xfa1d439835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ba354668c5)) (leaf 0x1762d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x2023045e8b1)) (.fork (leaf 0xd619c32863) (leaf 0x12581a))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1de33c5786f)) (.fork (leaf 0x1a22c448889) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xb212422809) (leaf 0x20238440861)) (.fork (leaf 0x17e2bc5382f) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1a233c6588f)) (.fork (leaf 0xe21a433849) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc51883) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d2394718c5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xbc5712e0)) (leaf 0x1ee2fc5b897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ba1742a81d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4888f) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ba3544a855)) (.fork (leaf 0xe21bc3382f) (leaf 0x106605262))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1622bc1882f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1776e75cc))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b633c6588b)) (.fork (leaf 0xee1bc33847) (leaf 0x12a824))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e25c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1be35c6785f)) (.fork (leaf 0xfe1dc39867) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb355f2bc)) (leaf 0x17a2e45a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ca334648c5)) (.fork (leaf 0xe61ac31823) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x13e2644b893) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1be35c4f897)) (.fork (leaf 0x1622bc56831) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x14620c11803)) (.fork (leaf 0x16e2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea39452865)) (.fork (leaf 0x1021fc3b86f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc3d802fe)) (leaf 0x1722dc5a839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x1b21642a819) (leaf 0xcf597242))) (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1d239c64869)) (.fork (leaf 0x1962ac45883) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1b43284d) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762bc558a3) (leaf 0x172ede2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d236464889)) (.fork (leaf 0xee1a433847) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d432855) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x1d239c728e3)) (leaf 0x1762dc59833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe619431843) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1aa2644a893) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x134838))) (.fork (.fork (leaf 0xd613425843) (leaf 0x2023e440879)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x19e32c4784f)) (.fork (leaf 0xf21a432849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2102202402803004)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1da3a472865)) (.fork (leaf 0x10317b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x109153) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 12, 108] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x10aa13) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1e23bc738cf)) (.fork (leaf 0x12223c46889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xde19c2782f) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x107147) (leaf 0xda19426845)) (.fork (leaf 0x17e2c45782f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da374688cd)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12b826))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x10a177) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x11b806)) (leaf 0x1ea2d452835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1ca1a432845) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x114621440))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc568ab)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xda1341680d)) (.fork (leaf 0x1ce2bc53827) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c638a7)) (.fork (leaf 0x20220438861) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc758730c)) (leaf 0x17e2f45d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 50 [52, 34, 114] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xca58d240))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x18628c41803) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43582d) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1722c454889) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae33c63847)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x128820))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1722644b889) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439865) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17e2ec5b8b3)) (leaf 0x16e2d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x10218428821) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1de39c6786f)) (.fork (leaf 0x16228448889) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2ac4782f) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1da3344684d)) (.fork (leaf 0xd219c32829) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7)) (.fork (leaf 0x16629c51883) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e434839) (leaf 0x125643484))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xba56d236)) (leaf 0x1ee2dc59837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 93 [95, 77, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 48 [40, 64, 16] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ba1742a84d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1f23a472869)) (.fork (leaf 0x15e2444788b) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3746a895)) (.fork (leaf 0xe21bc3582f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x176ee65ca))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b63346588b)) (.fork (leaf 0x1ce1bc33863) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0xf21dc39837) (leaf 0x11de34270))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xb255d2b8)) (leaf 0x10d1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ca31461845)) (.fork (leaf 0xe619c31823) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1b235c4c859)) (.fork (leaf 0xf61cc29833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xba13425845) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc56891) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xda1ac3182b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11620c05803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da39462865)) (.fork (leaf 0x1021fc3d85f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xc357f23c)) (leaf 0x1722dc5a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 18] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(prev h 0 5 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xf21642a819) (leaf 0xce595242))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1e23a473869)) (.fork (leaf 0x13623445883) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xca13422843) (leaf 0x15a29416825)) (.fork (leaf 0x1762b45588b) (leaf 0x150870))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1b234464889)) (.fork (leaf 0xde1a433827) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17627c4d88b) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d432835) (leaf 0x1378be))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x1ba36c668cb)) (leaf 0x1762dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c631c61883)) (.fork (leaf 0xd619431823) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1ea3cc71873)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10e615266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19e32c6384f)) (.fork (leaf 0xe21a432829) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x7506a)) (.fork (leaf 0x15a29451825) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1ea3b4748e5)) (.fork (leaf 0xf61cc3583b) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 97 [99, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0x10615f) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1bc3582f) (leaf 0x10960b414))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x20230440841)) (.fork (leaf 0x1622bc5382f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x19a32c4684d)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023846e8d1)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb6565234)) (leaf 0x1ea2f45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ca1d434865) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x16e27c4b893) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x1de39c578a7)) (leaf 0x1622bc48831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x10ca17) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x2022043c871) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xea15422815) (leaf 0xc6d8623e)) (leaf 0x1f22e45a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(bitC h 46 0 2 (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1762ac4d83b)) (.fork (leaf 0xc21642a819) (leaf 0x121812))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1f23a4738e5)) (.fork (leaf 0x15226444809) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1a233464851)) (.fork (leaf 0x1da1b435865) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x13e26c0f81b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b232463889)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1b22e44c889) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xea1cc32835) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1be35c678c7)) (leaf 0x1e62ec5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x18e31461883)) (.fork (leaf 0xce19431843) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x12e25449883) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb214424809) (leaf 0xda1ac32863)) (.fork (leaf 0x17e2bc4782f) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x5602c)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xbd5732e4)) (leaf 0x1ee2fc5b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0xc217c2781f) (leaf 0x123896))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1e23b4728ad)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ea3544a855)) (.fork (leaf 0xde1ac3384f) (leaf 0x107607262))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xea1cc1a833)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da334658c5)) (.fork (leaf 0x1ce1bc33827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x116a2b)) (.fork (leaf 0xee1cc33837) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb4561234)) (leaf 0x17a2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ca354668c5)) (.fork (leaf 0xca18c22825) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ae2644b893) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c4578a9) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x12222408809)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c71867)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xc4d82302)) (leaf 0x1722dc54839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1822f45d8b5)) (.fork (leaf 0x109159) (leaf 0x122894))) (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15a2444688b) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ea3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xca15424845) (leaf 0xee19c1b827)) (.fork (leaf 0x1762bc5582b) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x19e334658c3)) (.fork (leaf 0xd219c23827) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1b62ec4d893) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1942a835) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1ee3cc738e3)) (leaf 0x1e62dc59893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ca324628c3)) (.fork (leaf 0xe61ac33863) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e638c59873)) (.fork (leaf 0x1aa25449815) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x2023fc4087f)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1de37c6784f)) (.fork (leaf 0x1d21e434865) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2402803004003004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1021f43d83d) (leaf 0x13c848))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc157b2f4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(bitC h 43 0 4 (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 51 [52, 35, 19] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 4 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1021842f859) (leaf 0x124898))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1e23bc678af)) (.fork (leaf 0x16224447889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1021c437869) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x10c147) (leaf 0xde19c27847)) (.fork (leaf 0x1622bc4782f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ba3446684d)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1822844f891) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021e43b869) (leaf 0x13a844))) (.fork (.fork (leaf 0xc214426849) (leaf 0xb8569236)) (leaf 0x17e2e45b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1ce33c638c3)) (.fork (leaf 0x1ca1d436865) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x17e2ec578ab)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1722a453889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x14622c41803) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc8589310)) (leaf 0x17a2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 50 [54, 58, 114] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x18624c41803) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1e234467891)) (.fork (leaf 0xe21b43584d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1541a815)) (.fork (leaf 0x1d22a452889) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ca19422825) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1422644b889) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1c23746d8d5)) (.fork (leaf 0xf21d439835) (leaf 0x13683c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1ea3cc5a8b3)) (leaf 0x16e2d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1021842c851) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de39c678af)) (.fork (leaf 0x16224446889) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1021c434851) (leaf 0x133836))) (.fork (.fork (leaf 0xb212423809) (leaf 0xde1ac2784b)) (.fork (leaf 0x1de2bc558a7) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ba3344684d)) (.fork (leaf 0xd219c32849) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x85)) (.fork (leaf 0x15629c51883) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1021e434859) (leaf 0x125643274))) (.fork (.fork (leaf 0xc214426811) (leaf 0xb9d6c236)) (leaf 0x16e2cc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 50 [34, 18, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0xba1542681d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x720d419815) (leaf 0x1f23a4728c9)) (.fork (leaf 0x19a2b44888d) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba35462855)) (.fork (leaf 0xe21bc3584f) (leaf 0x105603262))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xde1ac1782b)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1b6334658c3)) (.fork (leaf 0xee1bc33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x14227c4d897) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1be36c6789f)) (.fork (leaf 0xf21dc39867) (leaf 0x1388c0))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xb1d5c2b6)) (leaf 0x3643c85b0b416628849032))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ca354628c3)) (.fork (leaf 0xe619c31843) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1aa2d44a815) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1f23646b859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xa213425845) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1822c4578ad) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2a4538a3) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3b472865)) (.fork (leaf 0x1021fc3d877) (leaf 0x12c651278))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 10] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 0 4 (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0x1b21642a849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c72869)) (.fork (leaf 0x11e23445883) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1a233448851)) (.fork (leaf 0xda1ac2682d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xda19416825)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1d232462889)) (.fork (leaf 0xee1bc34867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1b627c4d893) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x10e1dd)) (.fork (leaf 0xf21d432855) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1a233c668cb)) (leaf 0x1762dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x19631c61883)) (.fork (leaf 0xd619431843) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x16626c49883) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xee1cc33863)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10a13d) (leaf 0x73066)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1ca38c52865)) (.fork (leaf 0xfe1ec3583b) (leaf 0x128649276))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d88a)) (leaf 0x3d85f0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 36, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 59] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1822fc5d89f)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1da394668ad)) (.fork (leaf 0x19e2bc4788b) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xfe1bc3584f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622bc5388f) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1da3346584d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x10ea1b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ee1dc33837) (leaf 0x12163b272))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb5d64234)) (leaf 0x1ea2e45a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ce324638c3)) (.fork (leaf 0xea1a432825) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x17e2dc578a7)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1e2344678cd)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10a13f) (leaf 0x19222424809)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ce38c53867)) (.fork (leaf 0x2022043e861) (leaf 0x13065927a))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc658523e)) (leaf 0x1722d454839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 50 [52, 58, 18] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1762cc4d83b)) (.fork (leaf 0xc21642a849) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19224444809) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0x1308b0))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1a232463889)) (.fork (leaf 0x390360680ca18822024) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3545a875)) (.fork (leaf 0x1b22844c889) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xea1cc32855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3946a8c5)) (leaf 0x1762d459893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x2023045e8a1)) (.fork (leaf 0xe619c32863) (leaf 0x12589a))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x2023c4768b1)) (.fork (leaf 0x340580a012223846010) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xf61d439833) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd219c32863)) (.fork (leaf 0x15e29c4782f) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1a233c6584f)) (.fork (leaf 0xe21a433829) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3986b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xbcd722e2)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1822f45a8ad)) (.fork (leaf 0xfa1742681d) (leaf 0x123816))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1e23b4728cd)) (.fork (leaf 0x19e27c4888f) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea35462855)) (.fork (leaf 0xfe1bc35867) (leaf 0x106e06262))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x720dc1a833)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1b633c6584b)) (.fork (leaf 0xde19c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1be2fc4f897) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x11a804)) (leaf 0x1ea2f45c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ca354648c5)) (.fork (leaf 0xea19431845) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2644b893) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c4578a9) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x18620c21803)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1021fc3b85f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xc4581300)) (leaf 0x1822e45b839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 94 [96, 90, 86] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x122814))) (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239c54869)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ba3646a855)) (.fork (leaf 0xda1942682d) (leaf 0x103e00260))) (.fork (.fork (leaf 0xca13424845) (leaf 0xde19c17827)) (.fork (leaf 0x1762bc5588b) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1ce1dc34867) (leaf 0x129822))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xfa1d432835) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x1ea3cc728e3)) (leaf 0x1e62dc598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1aa324628c3)) (.fork (leaf 0xe619431823) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1aa2d44a893) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x1348b8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x2023f44087d)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1de33c6384f)) (.fork (leaf 0xf21a432829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x610a212422843084)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x104a07) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc0d7a2f2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1021842f85d) (leaf 0x124818))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1e23bc738af)) (.fork (leaf 0x14224447889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be3646b897)) (.fork (leaf 0x108a0f) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x109147) (leaf 0xea1942a845)) (.fork (leaf 0x1de2c45788f) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14227c4c821) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021e43b875) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb7d68236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x17a2ec568ab)) (leaf 0x1622b454831)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1622a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x12622c41803) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc7d8830e)) (leaf 0x17a2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 48 [47, 46, 64] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 60 [59, 58, 64] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1762cc5589b)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x13224444809) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1a233c48851)) (.fork (leaf 0xfa1b435865) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x13e25c0f817)) (.fork (leaf 0x1d22c454889) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ce35c63847)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b22644b889) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xfa1d439855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x2023045f8bd)) (.fork (leaf 0x3803085e0b816028020) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1a228448889) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xee1d439853) (leaf 0x10c611266))) (.fork (.fork (leaf 0xa212422809) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2bc5388f) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de344678cb)) (.fork (leaf 0x1d21a433865) (leaf 0x12c828))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x87)) (.fork (leaf 0x1c629c51883) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e42c839) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe214426811) (leaf 0xbbd702de)) (leaf 0x17e2dc53897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 93 [89, 85, 77] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 96 [95, 94, 128] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xfa1742a81d) (leaf 0xd259d338))) (.fork (.fork (leaf 0xea0f41a833) (leaf 0x1d239464869)) (.fork (leaf 0x19e2444788b) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3746a855)) (.fork (leaf 0xe21bc3384f) (leaf 0x105e04406))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1622b41882d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ce19c31827) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1be35c6789f)) (.fork (leaf 0xf21dc33837) (leaf 0x11e635270))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xb2d5e2ba)) (leaf 0x16a2cc52835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1aa334648c5)) (.fork (leaf 0xe61ac31843) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x115195) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x11161b268))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1e22c4578ad) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf61b43584b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x12620c09803)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea39462865)) (.fork (leaf 0x1021fc3d83f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc357f2fc)) (leaf 0x1f22e45b8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 58] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 51 [49, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 9 1 4 (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x1b21e42c855) (leaf 0xced96242))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23a473869)) (.fork (leaf 0x19623c45883) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3746c8d5)) (.fork (leaf 0xe21b43284d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xca15422843) (leaf 0xea1941a825)) (.fork (leaf 0x1762b45582b) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1d234464889)) (.fork (leaf 0x1ce1bc34867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xf21d42a835) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1be36c678cb)) (leaf 0x1e62ec5b8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1c632c61883)) (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x720dc19827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x16a2644a893) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x2023c440871)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21c434865) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x79072)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x12964b276))) (.fork (.fork (leaf 0x105153) (leaf 0xbfd782ee)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 44 [42, 60, 108] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 25, 19] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 2 (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x10815f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1418d2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xde1ac2782f) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x104147) (leaf 0xba15426845)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba344668c5)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2023f47a8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x2023846e8a1)) (.fork (leaf 0x106a0b) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb6d66234)) (leaf 0x17a2d44a835))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ce33c648c7)) (.fork (leaf 0xd219422825) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11462126a))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1ee39c5b8a7)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xba1340e80d)) (.fork (leaf 0x16e2bc53827) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x2022043c861) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc758723e)) (leaf 0x1722d44c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 50 [52, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x1b21842c855) (leaf 0x121892))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1d239c728c9)) (.fork (leaf 0x19226444809) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43584d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x14227c1081f)) (.fork (leaf 0x1762bc568ab) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d232463889)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ea1d439865) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1de39c678c7)) (leaf 0x1e62d4598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x19631461883)) (.fork (leaf 0xce19431823) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x13625c49883) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10d613424))) (.fork (.fork (leaf 0xd214424809) (leaf 0xea1cc32863)) (.fork (leaf 0x1de2fc5782f) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x5b036)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1ea39471865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x13b846))) (.fork (.fork (leaf 0x109151) (leaf 0xbdd742e6)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 49 [50, 51, 17] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xfe17c2781f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x15e27c4788b) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac3382f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xee1cc1b833)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x19a32c6288d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023846f8dd)) (.fork (leaf 0x1ee1dc39837) (leaf 0x139842))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb4d62234)) (leaf 0x1ea2e45a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x19e324638c3)) (.fork (leaf 0xda1a432845) (leaf 0x12781e))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16e27c4c897) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x13583a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1be36c4f89b)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1a233c668c9)) (.fork (leaf 0xde1ac2582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0x1322240c809)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x2022043f871) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11f80e)) (leaf 0x1722dc4c839))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1822f45d8ad)) (.fork (leaf 0xc21742a81d) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19a2444688b) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3646a895)) (.fork (leaf 0x1da1b42682d) (leaf 0x131832))) (.fork (.fork (leaf 0xca15426845) (leaf 0x620bc1682b)) (.fork (leaf 0x17a2c4568a5) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1b633c668cb)) (.fork (leaf 0x1ce1a433847) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ea1d432855) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xb0d5a2b2)) (leaf 0x1e62ec598a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa334628c3)) (.fork (leaf 0xd619c31843) (leaf 0x12689c))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x110619268))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3345688d)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a432849) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x640a813024043084)) (.fork (leaf 0x3483905a0a814a28842024) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1ea3a472865)) (.fork (leaf 0x1021f42e83d) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x11e80c)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 51 [52, 35, 115] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 82 [81, 84, 90, 66, 114, 18] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x17e2ec5783f)) (.fork (leaf 0x1021842f851) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1a224447889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1b235c63897)) (.fork (leaf 0x1021c437851) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xa213c2684b)) (.fork (leaf 0x1de2c45782f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba3346284d)) (.fork (leaf 0xe21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c22844f891) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021e43b859) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe214426849) (leaf 0xb8d6a236)) (leaf 0x1722dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ca1b432825) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439865) (leaf 0x11562326a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1722dc5a8b3)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c234467891)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x7a0d40e815)) (.fork (leaf 0x1d22a453889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x18622c41803) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x120810)) (leaf 0x17a2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 50 [54, 18, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10f2252c15d0961127656b878f090729f45304481959e0544136447f8de21d4a23eca77146e2aea23cc009147e2a5455f44779592024415c80dc88e727144e382ae88e323d447782c4888f2a6456b444588ba110e2d68570888316bc56743ab92a20eaa21fc98913062b8a1dbc3b712660eae4aa82c487530ea41d5843d86b20ab221dcacf0b5a10c604e826288531bc44e386ca883b198c56480e10837042408582b287df2b3c1368b1d04d10fb604e8ace87b3057c04e85b304c50ede568892f050e24ca1d5cac90752108c156831306fd0ea65648423010e03621d3c3d307a20ab21d2c3ad07660aca1d0cf5d1ed90bfe17f8dba873f0bfc6dc439b85fe36da1cbc2ff1b690e5617f8db281ef03dc669439381ee33421c7c0f7199d0e3607b8ccc86f703dc66542ef85de33121bbc2ef19850d8e1778cc086bb0bbc65f435185de32f2178c2f1194d0d3e1788ca4869b0bc4651434b85e232821a4c2f1193d0d1e1848c44868b0c246214343861231021a0c309187d0cfe0f98c2286070c0c609433d86063042182c30518090c8e1828c0285ef2fd419182f717cd0cee1918be2866b2b0c36f433395861992198cac50669015e5628056865f0d5427e432d8eba2d943ad430b8dd61d6a183c7610db21caa180c10115950bfe6d780011b610be6043807e85eb2b34396872b118a0df40228ac8836f06dc39642f386fe017c1c342f199360b4464e42ef997232ec0afcacf02bd07de6548b15195503de66382d51991039e63780e718e1002e0058c8118de31c40fb800b05f60c2464080f7186a311462b800b1906317c63441f798922c3207bcc7118de30ac5838c2c80170cb407b8309188e0bec61c830718520c0c60c81f705e20bcc17a82f905de002c7b58f691751002e0058bb685df0bbc5e242f985fe2f3a17ac2f917b90bce17a8bec85e30bc45fe41f78602302a07bc30905f607cc181830518b631746248c45186a30dc6158c2d184a304c60280f705ee0bcc5f28be717c22f540fb8bd281ef2fd45f78bf101ee0c2a196cc5f18d90c8e1918bd1058e2f4a191c2f317a90c2e3528aca861330ec1698c3c85f707cc1838c2683e70c2418582fb05ee0bcc5fb8bf917e22f945f38be117aa07cc5e9430b860a301a184c30318290c1e183830506023022183c303182d0c165ff800318010c0e60682cf181d0c0617882fb17f50bc617a82f117d50bd617c82f517b50be617f82f917990bfe17f83011ed23d9c5d3430180162ed217fc2ef17850bee17882f717d10bc617a82f117b10bd617c82f517950be617c82fb1ece3d945d242fb80162eca17cc2ef17810bde17882f317ad0bc617a82f117910bd617a82f71eca3d8c5d142f780162ec217ac2ef177d0bce1788bc705e60bd47b08f5f173d0bd60058bac85e70bbc5dd42f185e20bcc7b18f6117410bce0058bae85e32ef4177cac51771002e5608baa801300245ae800a85d700245ad800a85cf00245ac800a85c700245ab800a85af00245a4800a800f002459a800a800b0014579800685ab0014578800685a70014577800680070014576800680030004575800285a300045748002859f00045738002858f00045728002858b2b1c5618ade85672b145608adc855f2b0c5638ada855b2b045628ad885572af400542a7955a002a152c9b500150a8e44c80068537225400342879122001a141c889000d098642b800284bf2154001425d90a6000a12dc85100050966427800284af213400142438e06001a120c701000d088e363800284431a34003421f8d12001a106c687000d082e340800683ff190c00341fd8c82001a0fcc63f000d07de30a800283e7184c00141f1800e184400241e3800e183c00241df800e183400241d9800e182400241d7800e181c00241d58006181400041d38006180c00041cd8006180400041c9800617fc00041c7800617f400041c3800617ec00041b3801217cc00541b18bd600220d4c5e7001106862f28008833f177c00441918b8e00220c6c5c5001106162e18008830316fc00441778a8600220bac53f001105ce29e800882e31114004416f888600220b6c441001105ae21e800882d310ec004416786a200120b2c34f0009058e1a6800482c30d2c002413186920012097c347000904b61a2800482570d0c002412986820012093c33f0009048e1858000822b0c240004113860e000207dc305000103e6181800081eb0bfc00040f185f60022075c2f90011032e17b8008818f05dc00240b782ea001205ac173000902ce0b88004816305bc00240af82da0012056c16b000902ae0b480048153059400240a7825a0002052c1290001028e0938000814302dc0024095816a0012044c0b3000901f6058800480f702bc0024079815a001203bc0ab000901d6054800480e70294002407180fa0002037c07b000101ae03b800080d301c4000406780de0002032c06b0009018e034800480c3019c002405f80ca001202ec0630009016e02f800480630174002402f80b60012016c031000100ae0168000805300ac000402780520002012c0270001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0xb4409943fd87fa2b42200c40115a1100e2018ad0880f101c56846b385aa1c2a358c2cf00fd035e06b8ac881c3038456440d981b22b2206dc0db1591037e06f8ac88a8b0b1c019417985aa05e2171c2e30a891abe0de8acc8d57000c03641b983722b320e0c1c1159913ee27d8ad489eb13d456a44f989f22b5227bc4f715a90bf616886ca84cf099c567426984d22b3a132c265159d001e00382fc84d709ac56744fd89fa2b52354c72915991a9e3918acc8d4b1cac56646a38e4a2b3234ac2eb157500260048abe8d13297c56b457394d22b5a266ca6515ad13265308ad681ff03fc56540fd81fa2b2a1a6c57315ad0d0e26484cd15c10c161a68343191e32446438c8518be2b240888acb18de31d4631830518921a6a1a1c34318de1a245648c5f18c60c1462480c08d1f080417082b08bcf39bc2f38e70837706ec566435f86be0d84156468d9a121da468545ed88aa0ab226ec0090ba617b2032c06500b61372081c10315950c2e3b0830a8cdb19b45f94343868631e22a5c54b1e611a2e2a58f2e8d130d0c63d465b8cb6307a32ac655185d1a1e02080650701185613a827305660c6c30a83868d0b093c58b8252876b38841da8e228d0739bc4ab8e708d030dfc09783808cff365441f8d928cfb35a46a68d448cf7388447b8e228cf32b2406c8b0901ad19de0ae84b88ceb0e1c57b83828ce70c7c5684671959e09ac13184b900ea0312337c52f0885198e0ad8ace89e729dc5388ae2888713ec5a084f287770c7c2ce8486868b254c4a78ae2867f110c56b43098636130c24542fb8cc60bc656480e115ee0372177c31f0b16121a0fbcacf04e209aa0f9c1490be903de209895715a1039e2288509090d039625c84b1025a221419840c99c420eec711400b83ee19bc07b82ef060632dc1788345067e002c0f982fb0612325c6428c991892317c0728c49190a306c0648ac881cb308c61b80e71892321c6428c2b185a03943518aca81cf31146198c4318b231a40738c7c867f0cfc6298c5f18cd0d1662f834518d231fc0058c988cdf062c67041f799ea33cc3378ce303ee3392337c30319660ddc1c9834f8316337a181c34f0cde0d0c63f8303068a31aa337cc95068631e46378c711926321c5878c8486870c0c62f8c66860b0bdc627430385ee0cfc62a42f7868619bc3388303060a19b417b46718cb63082337c655186119b65f7863717e119ae6d080071b4519a66ee80051bbd19966f588ab1bd91986750899f1d3d163e780850d1e05152e2a58f2d0b1e3caa2a5c54b15ad19767a682eb1e9d0d1e7aa80091ead0d1619f8c59068e195417d8c34867f0d1432e865b067d197632a8c328cb7306c56480931839062e66a818b19aa1c5c66b418b959a335c0c58ad48cb3373c4428dd084c7098c5674657889212b214ccd590532356a32acc2b013e30b2329ce1b1c5e38c47108e231c2a2d147064651858a193e16982b28c9b23e447f82c48c97057c04f82628c93112c26384b48c8f24d4568464587960f04159451f8a3e0bca321cacf02aa180a320ca5f15ad09b61368ace865f2b54296832e8aef15dc56b463f8e4e2b3230ac27104e609dc15983bd0c2a2b8231ec203040a0ab231cc38705e6123c24381650c7118ee53c89bb14d118e605982b28c6304a4159462f8a06143c570462b904220945648acd0c53010c06d462795c20b6c13882688c4b220c4a5462395aa144c0c184f48c3f09cc0a082528c3b010c566461b88360acc01f80e28b2f165c13b824e8c33056c13146178596037230ac503077e0e1a309c20500fd18462858453090d031626184c50565030e06180c50559183e23484670559183648689130589182e568886d130e29e4302460995a224cc5c589348c0f0e941c04605925e2b42151c94b0546250a301c27304d518061318269015617fe13a82b28bfb20a456484230bf7024406c45f99dca284c77345f792d225b416245f5849a2bfc128450d8a1a2b522f9c1430a0917c62628143091517be262814309190a266ac82891ab517ae29f82af0e26205a2f4c8a3055d152e7958f2d0a9629fc56845e792ca257c16245e59a1e34922f1cd5904f2356a082c1051595177e56a845d0a5a170a2eec93715a1135e22884d68b9b2b5422e852f0b85172643d89488b8f1c4c2e2c6d30d95170e2798ad48b833c541718f168547083415145bf9dca3b9c50c8a1b058916f656585bb85d2041a2dcc107159504065658b050201027e04f867d159516d67218e568b5f3aac16b8eac8b2b3cdc2ca45a395960b94080459b968e15e229dc4510ae50ce629d83388a8315047a045958a823cfa202c40515a115fe225856084832b3439382410e49150e54c85428aeb164410385768adb1e24365456195ae16b426b440588062cec202455f8ec61d9c571454f85c6153a2accee5098e3b9a2a7c501097e14842a2454b9e56167c796454791d62d9447445439106250a2a0cf3b05ce3cf229fc7a10f3e0aba29ec89f09a914d64cc89488a6723c44798ae28a4f2b343928b790e45148e5478a9715c5146643d88e08a0b122c59d848c89af2b5c10384d685470a8c162427f9ab209fc6ad44dd82ba14bc0ed43b7876e2b4226bc58d0af113564cc897e897b0b9c2e4409f813e2b3a257c57515ad0d5e1ab8353055912b6243848f0166130c159443d86b6) (ReplayFast.packedGroup 6 0x144c021837e8f8f099c58c82688f4f162c3d347c5959a144c0a387c5031206ea3e2cacd0a26051c18a87c103751c6e38d8719055d1f0e38e84f48f83060c15647bf85be0ac238ac7150e260aba3dec44f089a0ab23dcc13b02b21ad23dbc38116720e1228fc2f30a3e28d456647b38e2617123d8c9bd137e0aba3d7c8610d7d1eb642f86c68f4b26f43d2459f8b3e162c26647ab855a18f409947a9941e284416247a78b3e13223d2c8630d8d17b627a8b2309f9114e22985ec8bf72b2416185fa8aeb15d456b47a3843a086c156479d95920b0c04280d88f370c54156813d08b6086c3ccc1570d691e5e2328463055906e6566851b028e06e458f81ba83bb07740f082b28f2b02441ff4793863e146c1bf417d85be0aec0be82b08f0f2b34161813b03751e1601c81950a891e0e5648045084a261c06c878181222b423bec9c113860aba3bcc9c10eef21ec35f44259316109456847739316261c564851300860e023b8cad1130e18123b6c70f1042205a197c50915aa1124197447d931a0bac416847c8ed72b240708b0101b51d8e284875f86aa13e23aec15b09611d5604680dc8ea33b1476d439b9d763a5c1cd46fb9ce63a1237cc6271cc91bde7258e648deb392c72f46f39c4e38ea377c3411c211bb66fe8e108cd737f470b46658cd61992375cd5f1ae51ba66af8d788dcb163c6a4467f9a663522334cd331a9d0d5e1ab8d248317062c680466799d2340232ec18b19f519666748cfa8ca3194437d8e748ca3189c37c8e608c4f189c37b8e4c8c4f0e5437a8e3c872b0d8c33f8e2886c70d043348e128683189c1a08363072a3712313c6591bfd0d062ed83410de6362a2edc5c70dde35d22e3c5c10dda35822e0c58f0dd6352a2c7c58f0dd234d22c7c3570dca349a1bdcb2d0b122b3c2c1862686af0d441bd8d1080db006c00e80031596106c0258105071601b21a8c18b06a233f217cc2cf00260e9c17c418b8692062c6754033801e0034163805106ae00ca219c9a908650f061e588fd120e0f04328456d8e3226fc16886f10dae15b221cc2d113861e7c2e343cf935a199a19dc439079d016621c8058866f176c19b42f785ee31d419d865d19190d2617b83490b8231da2a5c58f0a9519b6336854a8dff163c37f474b8cda1bfa3a4cee31de51d167708ef28e873b8c77847419dc23bc239dcec11da11cd67608ece8e5f3a3c32a472d9cda3a02395ce6b1d011ca67368e7e8e4f39ac73f47259c863962391ce1d1c651c8670f8e328e3f387c71a4711872e382217fcd7f05fd1c2e6c082fe8e1335546b547079aae35b2382cd2d1a7d002e0058d1c8e07002c68d42f78e060bdc6284703989a31921a3cf45068d0e4e7a1834686ef3d147a4434f9e863d22181c3031a090cf61818d0280170c0c0058d06860b0cf467643038e060d3c1c98377060a0c0c65a4703867a33c2380c33d19dd0d1e7a383468a833ce42a0454b9e52152a37fcf270a951a2e792868a8dfb3c8c345458f9dfe163a336cefd0b1d198677c866c8cb73bdc32d46559d3a19521cfce9b073d16be74c85af0cc23a922d7c5af1d611bee72e86f99c921bde71c86f59c4a19fe70786698cb237ea1cbcdcb072d0e3e6e4838e871b371c1c646659b860d8a32cc3950cca19a46e086591ba519a63348de08ccb19946f742ff9b220bfa1aecd8f06b90d2e6c6834a8cd736241a043958de60e543358d870cfe365a335c66b1b491bce6b886ef9aba1bb66a386eb9a621ba669186e59a1a0dee67c83518316339a1a4cc8b0675062e32e818b06f60d446568c890691062e0c58cd88cbb31cc2e0cc4d18c10c8e5f0832287432f7c191434787420d1c32e8f52868f0d1c7ad43a18742170432e8f508b830d1c7ac458f8b823c4c2c78f088b83170478e466d8cda3c442c78f068cdb170478d465b8cb63c3c2c78f048cb7170478c46558caa198475446558b5e3ad21cfc39f0cc23a9a1cfc5af1d650e6e1cd86611d450e6e2d78eae872f0e5c1cd86591bb50e6e3348de8872f19946fb438f871e0e5c32c8dd8872f19a46f3438f8cca37d21c6c38d071e19646eb438f8cd237921c6c6651be50d8e1b1838d0cb237521c6c6691bc50d8e3328df085ff0bfc1b1867f1b3d0d8e3358dac86bb0e7c1ae867f1b390d763358daa86970e6c1a5867f1b350d2e3358da886830e5c1a0867f1b310d063358da6867b0cf41c7830519620d8a19ec18b19b90cee19d838d06ba0d2c657433b8316336a191c3410caa196c19e8323067619b236fc04515911b2e78585311e191b264e186d70f1e0bf2318ce951d2618c474984251d2918c64c58ad0861b00041c382f30c620c32300c601159d184e167809d0c2504ce168818f02ae04ca363c001114e21f442c407f859e021403f467394f62a0453e8673091d1b1616780bb013a01fa2e2c2d10b8917ce26285f28c7718ec56b4603959e054430146c380020c54226830c888b2a6454f84a5159d0c1e1838acc88872b5c53d89c114c110a61688428837f111456b410788862b52030cacb00c200c408341bd959a06f458881be8203040408240b985a602e22bcc57915ad15c62b88ad68af715ec56b46c18e5a2b321ffc3ff15a11afe00088588d7b001444d45e185d6178206ec0dd15911aee4988ad088f3268423c46b980020c3235bc93315a10b5e16b89b88d6b))) (q (ReplayFast.packedGroup 6 0xabc47d80a31226228c43087789227123424a48fb8d3e0b4434e82af11461ad4485813b159a244c05580b10f1a23ea489c2b3026204ac0b384b5091e21fc33648818846220431c88a70ef118e618f8638922321fc35f490f815a1232484ca7b14d5032e28488d70baa172c2e8854d0ac6155c2b48567019613c4484490b8d4217dc4824909827e1ad433147af93821eba481c87f12052406567826b160a099a47dc8a10ed902ae09b86b50156093247bc6a10bee21b2467c13b07d70b0c12540cb81962b340c184f883ef108c3e440cb9592032c0fb882111ea029427c41f78d3e0b4434e82af15921a6435088f7102e20fc0fb88f7102e1a7c168869d159213e405380a511420bbc1578a7b0efa233c25884b9110a04ac06382b307d6228c47d43eb8efa19b435f8321007e24020fbc1f70efa2424211890b114e1afa0fbcacb159204fc126824b090e123407883eb0262031c159841b01be00bc180816b0fb1032e34f82d10d3a0abc52e8a5b159e1d7406588a30f5e1afc190890c81971a7c168869d055e2b3c3ae8ac908462204567869f05a21a741578ac90d7e25cc4a5894309f2105c20780f7013e029c13380cb04e607dc570490d827e121a440c321121618e23aec87f11021d720fbc1f70565242e190886307fd1ebe45187ae921321fc440866309612416564803f0846037a481c88109612406211837e91ff04c40b3848e91f700fc47cc423118d23de38b84f891eb0b2c12541f7878e108c01f838081971e3456781f704e2032c127462593321892477c03f056523b635085f701c1237634c8aca91b726ec46cca9914d517de34c85f71591235e0488ac8829704dc0a586b48d37053c0c186b48183030434d8aca919f2a6453548cd9c1a38ac716867b1bf21bb2465c5b3099907ee06c807901b507d66848d0b03ea07ec15948c7863e14241bf40af837602bc35748c5849602c412748b7821a043c570453b95ae162c29d48b38a120eea242c4c30636121236ac6d30daa22be2c680e6846708dc119848686930bdc1a4869318dd22b62c6880e914320fc135483986fa2d041c247f78202212c3f3c425135225fa397c2d5058919b63be87ae8cbb28f447987e686af1b2c67b8ac90fee317c32e85e510660d5a1d0c3a10cd918c6318872e873720e4318839a8cb70e8432d45af8c6216ba380c6cb0e0119963ef866486831b2c3ef83230682385a1c6c7df0719171e36583230b8e35e21c7c7df071d1c463ef8710867b1b2c19e43058d960c120c5c3230d96062a181c6cb0605189e19187df0d96189c72f43638d961f7c19183628ddf0c8c36587df0ddd1b9636583230dc9170636583230b810e5619186cb0fbe0e5471d489b86461b2c32e45db8d960c8c2ed489986461b2c2e38d72912f1b2c191835686a31b2c191835086931b2c191834885ef1b2c19182f68b1f1b2c191858f1a9d1c1600587048df31b2c3ef83230df11d2e1d0874a8a970e842a546ff87421bfa330c3a10cc11cee41c873a8e6b20e439a439f8c620e7a32ac6311d22195244ac8391d79224e41c8ebe91232b843ec85010919223e564810b007a0382446c15b0d69222e0dd805d0381222615980c506361222443c15d04d521de0cc819b055921d627c8b2509f921ce2f18d6690df2b3415d8187037521b606f8af501b91fae43e87ea90d32b343608b710c7d06e65668043058606e2433ce210782388a432cad50a6e06542e1485b907e2b3c10383ee90b32b44048859d07f9215e19186cb06a21a342f248558a26061c429c4f516a213da428c2c301b1213e1d783b115c1213604880930c09212e56480db15fe037a424cad50a2605fc27c4847811609d41294843828e210a422cac90086108c2fd47ef8b3a1fba421c0430a36071241bc3a11dbe201c3a486ff0cc220d62a086fd0b2a20da381c0911591002e3658703108633dc42088350015210e19e800a90830794671483995aa3adc22b8eb88d9732a40a48caa87431b2c56a432386461b7c1d048379e960d1a41ac305060520ce3468ce4905f14b4258482d959a00dc285882b828e06ea34bca29144e0b12349cc8702223212143c6930d2e0aba028c05110510a0e1438283129520a601b8544904b14bc27f48239106282240dcacd14661b742934819862e205619586b8902700ec2a240b7816e0aca408c53111c90ee61dc82b2901f16b42be4307959a1d8436c830716be1b02404c50115c10a6e3b082c4841b250c14d894b041a0b12403ceed0ab11fbe04887ee90073b6477447fd8b2612f217bcc5f05ed1fde1d0804506451fd67008e148ef734243bd8d0a83cb34240f28d0a8fe712d459e84b88fe33b1c76c47ef828e092a35bc58d0af917de0858aca844339bc2fb8e70843f088410f86b68fdb051c24647eb90be1afa10ac215042e0ab23f4c09b01711f9e4728b8d11cd1f9600082ac8fb313043ec46cd929608344a141218d9a0bf208dcc87190a046c09082b285c70bf415741ed83da0b8a3e9c7d315c11f8e7338e7a8103020435847e19cf63a2a3efcdbd064236fa3eec52d09f90a6e43a894b053623aa0b9c17315c107fe35181ff0d491f6e07b82b28fb312fc57047d79a6e35322f6c5ed15a91f5645b85468fa712fc29484b88fa30eac162887512951f3e482890115c51f36044807b01bd1f2e43286c68f93) (q (ReplayFast.packedGroup 6 0xb2c6c1430391260c0c4ea8cfe86070c0c68b49d59a12342c5948cf6939f1df417148af828e22ba4e5c24b01e209324e4c20308c222324dcc0910586092c4dbcb2b049126d64c38425014e04c41ff49b3864e1ae24a2c509062a0dfa252c5ad09491f7622e87dc80a3062402844d79592108c021867885f3235c17c40b989ae2b5a03ec07900fa251405c41e599ca199c5668d131a2a079467b8658936327ec76a49af90be1afa3dfc2010f7d26b63418e7693572b343b086db0d49269e048824a934b35641498d5a8e0f1c1c6a88d4493430ae439dc20f05611cd626184c5018a106c4a046318c621cea32ac6550e750e3632a873486970d2c1c6433d867a345a449c3031a311cee449873a8b5f224c76643978b5e39cc744438f871e1f7c1cb8e0a912b0e3c70346df871e38122d7c5af11290e7e746839e836f1b7c0db499f8b662b3a165c2cb1591095e12b87788fd300843f440df9592042c46b80de8cdb074c33645638ac62b523cacad10b3a1e520b6c86302d9232e2d688ca8d3704d434d4855959e16cc44348438586210a028c0bd00a11fae44e87ea9033215456a444d889a20623e5c9bd0f9520562848ad48f7305ec3dc47638ec62b523c2c35b0f0919de2d6867685f3003417c446388c62052397c8fd0c8a241c397487590ea2b52389c7890da21c4c17e432f865e2b52199c0930665199e38086668eab1d54564499d9596026c0814995953215ca4c9ca7d0999264622f8461055926063c684c892fb0a6c434497b8d720ab24bccad70c1e0d324bbc60f0d7125d653c8ad692e7142427a496f9d160e7a28ec51d0bc125b6564803901bd25ae36b82fc92d31d943ac49678dc604824b0c489091e052428686a292bb0864407495981be2c2c06b445988b2116c15640c181822b22082cacb02062bec08249538c621cd24a7c3c507922b824a6c351112e17940f28cf6926324c43418ad0928f2b2c0818afd0b7125160398075049d2506564808b05e124fe05282ac927b39dc49dc8951d0e16ba49cc09b159d1f1e0108019159e17fc04d87c68b472b2c02a85a281131f1c567407d80fa0284127407980f2022412749378042006456782e10c010a6e3b2829a926b026c2dc49338042007c00c85ff0fd124c673784191ce11f863f0839e879338841e48e22835306a40d08102878b388c1e28e20914b38845a28e228df71bec1cd45e9914a17a2497cec31d8d04460888ac8925b13140aa87f290db21b456449298fb2046408f80c4924f058c15949259a9a358a48fc59d012209521a4cac918be0d22144c03d03c2071213fc28904fe2b823f4c41b0fd117fe13985fe923b2b2405f8476923712c409684b8902b0f4418983531029030e0cd800d06b600e406149198a120c6c1ad891380720dfa487c2af0d39240e2ce831d0cad0d0e086810f0686106a404c507101118ee54c863a81870ab4061854491ff0e0c59b838091b311cc46c47819592261c3c048fb8a1205ca30ac5090c29017e02f806301ad235e05d80bd055922462108ae08d0f1a0434382b29113224c76547b7884a05ca3aecacd0306061235dc0910c151a8659b84028ac714dc3b144858a5e12c2203c52f097101b60368ac88797142c56642618d3e1a74157419195a20c7420340ff81261dc2075c0fd161203fa055c09f1285029e2128987080501b609f869f01560b442e585d10a9a158c2ab8191014e13a427884ed0d3a1a645658a59055e11cc3be825f04c212e425882ef090a131420d8ad1018a130434c806d013e1a5a036c6a1007e0f2c565804b00da04142dc80eb085a22421e5c4d5133210944c3854707961eda0c8c0ab0a9a158c2b486b50d3a1df4073814f0a12222435085f70d7613b40c846bb807e13e41b2884a8d2f26644a140ab8ace02ac168869f0d3a0abc2a68697114e21ec35f46978d3e0b4434e82af15920c842038863027e05b2203cad1080e2c04200466380960402049c0931591061656685130309191e34b8003056518563db803f0c29181e3c68a7d14d5061602181ba82e70d54303416d8642039a065c13704e617d2055c0ab0baa032c2e585d10a9a158c2ab85690a121a7c168869d055e05b43be817302b62b3a0b6c69915921a845688647012605b43c68a7d0cc61a8434c816d027e1a7c168869d055e2b4424386b50642060c566876d107e2b3c4ab82630eba0612323c69915962b243508ad1027e12342438167018a0c84262841b12ae1aec323417395a2218c4ab890302e625c435f41858bba027c4b7894882db2b2c564813f091a092c0b38185018a131425f82bf08362b840b6803f10951aee2128259807e212a055cac90196172c2e8854d0ac615a427684eb09c602ac04982590d3e0b4434e82af15a2218c53c89570d75096609f819081571a7c168869d055e2b4412c898712ae02ac0b988fe84b32b2444080aa83231ad424a848c82e72b444318a790bb902ae34f82d10d3a0abc34c8acb15921a84568895702e60b441578ad1015629f446b8139121e1ad20b9c2b3083600fc17880df02da05cc212869f0d3a0abc5688a7d0bba096426a4173857e05cc53c88d682e704fc126848d032205ca46bcad110c617744b88778910304c40b1867481970b442ea854d0ac6155c2b4856711ae142406584ed09d61a7c34e8ac9055e220434f82d10d3a) (ReplayFast.packedGroup 6 0x186a347c0bf05721a3a486c58d12191a46157869095071bb43794a8190be2442075c0eb1595260656b8a7d130129fe41e800894ef026c1594a67951a15ca35ac13f0d6929962af87588f9f38843e78e228db32b343b086d90d8129465488ae28eeb33dc44d87748eef218c3bb47758bca20cc1cd4135829a04d23b7c76f0eea0b1251dc13b139128e64318778942316cc2d68572852735641498d5a929b0b4c162417982aa05e247ec1470ca1224e01a8a508fbf1bbc37946fd91fa0b12365c6fd0b2919462d08a79090d0e6e51c8a1112990c8e71b8a111472224c1cd87df06461b2c3288e84906f28ec41b4357942228e41ab48579472284442b46f39c6e1bca1a0ca391422224c1a045c7942228e42e347259c6e1c922dace370b69062e508818a8c4f38dc5088a391126189a1b1ca1114720d8a377ca1114721bba372ca1114721b922e0ca111472170244dca111135176e5088a390bb522665088a391131225e5088a39112d0bde50882f68bcb28e42f2458f947228442c7470594721c12005ca39001634b46a046f99c6e28e450888930df1150651d85408b2b28ec2ca4a639c6e38fa530ca391a55295e51c8d2894ab38dc7204a51808e15122bdcad70af62cbc1a64a4f827a1ad2526c1470b1a121a525c14d0d690e5651c8e3714220d8c3798a3d072920d651d86ff106909462f18d42816b02d41284a4994f20244568428f851e2b82374c6e906951d4e0af8752948f2b5c53d89808377146c0dd4a45827e134a493c167018e0aca031c09500c6249a0a7c14f026b04d435a437d8a360df251fc99315ad28f64528e0c94773ccc4cf8f348f4f354c33e42978b162b5c2d087a7173a1332149c29705260aca3ccc13d0f3128e668f82091a4121ce5678d451aa221ca104c209159d122e2478b170915241e73b8906946b222476e4a2f914e22a41574a29887e1772489c4231225287e2118a1e944f0c7c07347c183121f02512c6eb0cc923ee159803f11f5288e18f858b091d288618f8386943f00fc1c44a1d8dea1bea50dc58d04a10ac61708187057602fc2ea82b0908f051c4234a1988a216343f648478586211a1a8ca11159631c43498350942f1afc1574a15827e04ca509c5ff04d90d261a48a1198920302507cd391a9a0cea506c6df1c3114ee2c584510a762cbc2bd47ed8a161fb2505c7890f160aba146c3a5051a213a504c1450499281e56889870bb913de28984f68f7f064c3df43c18782151a02dc80909f900be02d802f0705281618d8309162e123a4fdc2b3063a12b24fccac902161b524face210c8a388a4b4c34b1ac635da49ace210e5e388a483c93b1d8d22be22582ee902304f4243434b91260d2a332c8930cc90d76449835c8e17224c38542ff91260bfa1b1c89306c51bbe44986ee872b224c1ca477f95a229f4302476b8a122b5239ac52d1021161e2c385e08dab2b2401e876a8c8f2b5422e84f88c5b2b54224850b09f1120e2418ad68bd70514262848c89a7167412544d189a2134c159445788ae2b5228fc62d12d10f36684877f1a150ee671089071c450cee2f18d6285d72b5438789f90f850a7e2698646841725541058948834716242f0419f915218cc470419d930e227c4bf418d892e3b52064ce211c4603241dc412394f2236a078cad50fba2c842ef40598d822d7c352405795922b542848001033e045456a85670fba27d409184f50f86005c00880c1000203e41e888af0aa203c4210869f04c21a7434c8acb021e0634165829f035e06742f581a3107e2b3c02c884b0daa00fc02286c10e621cdc21c8057126a12b20c6c10f0d3e0f4456884210ace048c08a87c3000203ec07c88af0aba15bc17880db012600fc1758a790da6236c4e7860b02be19d425a8901077a031c0c642eb824603e42a88735091d08ce40f882715c5067e34f853e831b01ec15940f187a22b441198a790ace048c08a84fd15aa148429587dd13ea13d43e1800101f603e4457855d0aa215bc34f82610d3a1a644fd89c30b8a1b4c5658a6b02be2b3c4808a8f152e12d4502818d01f2045400b801100020b2c14f81af01e206742f58ae1034620c439882eb033e0cec36086a505ea1f3c5af851f07992816502842b13e128162f089f0892b18b43b28756879b05941e642338ace048c08a84fd15aa030407c855d0aa215bc07389ff091e130c24a8a050aa203e4091848f0ace045427e8ad50a5610ac57b87d90ace048c08a84fd0aa203e4247849515aa27fc29580c10aba15bc34c8acb06860afc07082331201281634c8acb083628141178900940b123c06d803f0e6922be56a856f0aba15442b38ad1159a144c27e87c31592010c34c8acb04c21a74501853d06fe10ac21088af0d3e14fc564852b0a422b3c502815f13e22402502c6c9139e27c40f94a03884a261c3e449fb8d3e27ea002c0050589191e268864680f301e44a040ad905e14b405684ba9403034c06a837e93ff039c28489fd8166123a4fdc53f11b524ce045893293f3144c56645c5938617124fbc15f087124de04d893693eb0454091856715aa14242f649f382ba12124f8c27704e22b824f7c09b128d27b60af89ce93c3216c165881693bf2b3c139815512011e4640e8831102d1e3e3c78791055d1836710860d1c45277656482b913b72b240848940912310ac44848939b0a)))) (q (q (ReplayFast.packedGroup 6 0x2c0c34c8acb159211442c68315009e2ab40a586e7095e0c6c02a818f055a01ac580414b862a2b242e585d108a215542a984410296235c0c78562829711440a5818f0ac5052e228831515920c6c027814b052a10b44d48537055a2be4042808300fe0bc404f82bf1286220c46a87e70fb2054c47d436f86de0dc4425429586ea0de44254291852a0a441594b0388a214dc59c84fc85bb2b2c45b8ae105ba251a580cacb159e02242de810b0bfd249656782e912491ee610887b887872b2c1c583c30749052e076841b15ee0ab40c7821102952bf677a866082a7054c25b4afb82a6101a147c3c9051d2be644280f512860ab404f8af7842601fa03ec08b00f9001e15f800689ef05fc27b4af585960362579c2bf01c5249656785ad02ba098a443cacf0b5a221a287cd37124a2a720d1c50f0345079e333868d0945001e0f380068dcf114437340d78596035a574c5d5017e2ba2373c5370dce0d5459c84fc8d6b05142fa80c7091905660c7821102b21ad2578c885128527be565810913dd1fce0a984c50fe52bae1398aea8dcf2b242b485570ace1a645658acf0f8e2b1c036804f062a0ab2090c6e70241019e56488d7055a01fc03388c515df106c17848658a6e21942e18aed831e0ab2575c1450be92ba60c982e513412b6622884fc94771e34410897a8fd727143f549cf899a2e74264499d959604244ce497b96da205a122cd6306b908ae122822b095d14c62988ad486a32b2462f835090df38bc392460d8cf637e2064c0c905a61832415cacd0a16051c437422183ae088240cc8ab10310dde161882a868f0ddc1a348a9959a094c228850b14991f26104878d0ae10a3e1478a248f8735141a5478786ba0e3a3bbce77073d188e44a8e188b1339e41cf4587884227c22c1c21d0d8913d6166858689df15b415742e38e360b8a255c5890b05094e5498252877b060c51d43938d3e1a743be8777055d06fe10d81be84a72b345648ad50a26010c129839309de1e1c21e8043133225fc212879d01810e4e5668ac904a62b54501899912fd0e16060869913b62b2a1a7c34f0725094e56a8b51030a2b3456a88ab04a60e1428987c30d322b2c290852b114e2b3c2d68ac90f9210ac13086c902be0ef21c2c1850ac22b3a129cad5114e22a456688ab030a2ba42898b510f8614fc34c8acb159e081c2d684f50312188c295852115920b0c56c8385077a057c255869d139e05240f982530aa202144bd4ae9830a2b5456785ad01712b9e0b88ae095cb0bdc32c4adf9c5e259a56ece5b0de92b6e0af86c895b31624215851c956f1644048824e8b07160c45b4a618ada2982549c9990339012e02586aa950f34bc69b8669156d29863d28260830b2b542768acd15920b0c0a3818494af39a473d4a5585a209824d7cd2f0b82289412888988e93087414c43c3813603aa1decacf040e24041c2c28d070a27c2146c9f107860ef2145c28d0516213a385c0210136180214ccacf05d210ea147cd591ab60a64147429f9dca0a7c77342f98b5e3b742ac8eed0e922a4a12ec013002a0be212bc8a3135d030e12e8256801f004400780c2871f1c2c1c742ff85fe0e3a388c70b0e21150617f871086ef15041bb434f8a820d3a392ca550e49283e52a8e5492cf2954729433d867a2982181c30314c10d766be835c92c3345452b464f8c9e2582481ca8715990ac610c82b08a7714ec56b47dd8fba2b5247bc8f715911fa600f87e88e1b008400e89028cdb0724336417b88b605ea019c0bd00651a6e3868966836f05240db446188c21a6a198c88506610cd60a483348f531ea456749278142249a375ca0f159d1996375866489b3136426d841a8cc72b2c085866295a716444dc4ac7810a1b12562ce7b1cb6399a192c3250d71020e04b8082913322643324a8995123b9203ac26300ea09aa53fcaa114fd2b0e4d481009583358c37447e19cd21f823d4cd45141d0ef61de85fe8d7b396c73145c787561ea435e82c4824714fc091434b8b8e0d2a531c5e50cd121e64cc819e8c13262c21186088dd71b942f186ea8d7b21e443586bc83cb079452b46fd9c5a298a315cac9008618ac37e4799907e205a37ec0db0576205a327c48f162612222dfc53311c9138637e866489bf3b9477385bf09c2137c327417b82f61e6255fc2e901f909fe1e2866504fe1baa19dc33b159d2af67068e14957725bc4448836957316bc76e46fd8d161baa1dcce211c460ee437e48cd94c622944664125990e04946424ab7959e178c6b141bb959a010c0dd411d823a24a255acd7b06b9134677284d11dcd286e0a38a1a8947344c52b44938946124c2454ab39c56298a558c08b0749017e02f82b2877b0ef44f84aaf8cb21792556c21104260ab216cc2d9000d0e16210838495572cac1324a8995123b9a554c24d1622093a553c5e51a711a2e2f2867e8b2b1a2c2ca49358dda24d43794aa59c0638523a9c75304cd2a8e7158a631c9d1dbe6848d0b03ea0b4c3b74a9f9cc624f254ecd7706952a6e2f28d391a99020e04186b0952b17fc12a404180820ecc1c14a938cc220d21c2c38715f20e12546c58d028e146c22c84868bb7176c3324a8b8a362932544c4df09c20aca543c7610db61aa2116c6fb1d9108a6114822d090d013e02780bd0f091e6610d8798806700e401941a3859210ac0d14a85918a) (q (ReplayFast.packedGroup 6 0x1a74060869f0086144c3c685570ad22d540c4882901c22b245688a03114e1352070c71b151623f4530815f120208e45878ac90596208407088a9015e246c20d4b0f902e20fc13180e905860382586cac90ace1534549842301220ffa514c42509a927b628584ac91b729ec46d44f389e629aa3dac78d055e11cc46c87b5161125ae3f4827d050a2b8247ec78d055e1df436b82e2911f0254060886c876f0edc568888f01222b22447c3b715a2159c2a6888f06262b42447c3ff08462b22428c0c115920b0c462888f05650ede18a83b68d4303044288ac8868b20c441e8344896b0d14514441d896a057c17143b78ace26645648017002a2a4c21e8a030e2e2d5438c869915961a744d985130cea000434f853f0a9a155c2b485cb0ba22b3c4f68ac90d321c645658017002a10f402185130182280c0fb88fd0d420b0c1c289df138625ac20e82b30dc60eda4f6c6a105860e144ef82b3078e0a340f989ed12010ede00183b6961714bc4244b098de20b8a583c2c30bfe01f40a085f48d43051c30845858b0a2b5a200cad10d421002582c31f081105e606282b30bfe05e255fc3490e0233fc25187a895633bb441ac66110690c1e566870f060d2a1e55a8d6f0d1e2b3a44ccd4511312856565809d157d27f6042828a92f72b2c6388693113511ae229846a905b2b54224852f09f508ce566870f0abe08ca0fac1f50d1a2b32356c09f0d5a03f231fcad715321a220f7c1ef0c7d0dde1bb8acc8f932b34161882c8f332b2404882c309ad1c5e4bf8651914e09822f2cc5f15922b2c6388693135d02d60a080b503890be676a82f88697081c567425186921c0467f84a30cb217945438d2f0b820d2c12886e88b4721dc34744ff8f82144c27f400786aa001a2c2c5ad095d0fae0628329097501360a284c50911001e2248ac90d3e1a7406086991596001c56b804d0a122b3c17489ef152619d41d983ad074a17fc0a286510ae61df41f540cf95ae29e406743eb818a122a1a6c08501c10b76575807c8517051c1f541518b422baa067c77d0991001e564800708a214dc3b140cd827e17d2003c69915960a2c0668acf05d21e240038a93009a142433a83ad07660824060826113de0004159815302a201ac139826c819b1a64565804d1526142433a828b0412163456782e9160a2bac1d289ef019a033c1bf400795260134284828b0412114434c80070f120d342c283c305b90d360038acf0f121e34284820908a212bc1a685ab0b960b721e1cacf0ba216ac3e44007959601542848675031e065410484510b1a068c567800705d22bac04183c30d710a2e564828a8ac727f4243438b821a043c20d8145090e122426d880885170a2c22885370ec5020e04182ac8517163434c8acb0516114402687170ac62a4c28489ff091619d40b283a508360e2c0604563809a2a4c28483910ce90e2e56589db05960e2a041caad11ae020a1c5cacb00aa168c3cc830085170a2c22887170ac50a2e14584510ac50a2e549804d071613a42ea828b159219d4410897b1596205c41f80c10b962b3c4f780068717114429b850909f90a2e22885370ec62c1c2e585d50ba21a6456580550b1a114402684e91612030440b883f15922c2c5498aed0cea2ac414583af057e28042fa8ae1060216e423d814507160e9403b8097097a28540a94b0b840e2b3a584cb0709d2172c2e8858d009a0b2c5648b0915262ac633a828b0bea1a140a28ab09613081c5674b0788a214dc28484fc8a8b02f42a24b0595d6142433a83b3075a01f216ecacb159e0ba4060826115920004576867513de054c1d783a5013a054413185a505b915ce26485730412215202ec05d03b52c0e1f68262960314fc2644af98b6a1c9a576c503076219d20d1c5cb0345001e56782e9040e001a50ac5530d71001e1d883b3075a0e942ff86030b4a16ac42788b7000d0a2e1d683b30515264e2c8809108460e9c204498f82fe07740ed48d580a20ab208fc827023d1eee14d865f90421b7435242918cbe1eea145c2910515200e1658802846708cc3604695909e18bc1c3404d86aa0132241cad70f1a120a320cad70f1a16f653e89ce80fb17fc03e82b288db080c50a446b855a18f450a440782ba101a026c04d159110c60b0899282970ba4218404d959e052c56b8695153223d418d83150b7a115c22a846b08da19041048aeb0bea17fc02686991596013c46b841b131e0ab22decacf062a2ce418d853711aa285434c8acb00aa0ba402788d7055a02742de810b083617fc240498f813a16f246ac20511a91a562248537159e155434c8acb009e0ba402a815d062a18f450a88d7055a02742de841b04e609b208fc98f0d29046608c811f0565264e09384b291eb2b5c3c6899291ab054c27c4803936e23d2373c17f0c5918ee31d8ad68aab058409385548d2b29d434a455582ba12da220c5591dd109ee13d884e86e3064c40b41cf9daa15644014153832a2bb20a5c35508a21a645658ac9062a052c46b818f0ac5052e34c8acb02960c54564804f155a11442c680550dce073c18a869915962b240278aad1606154c0a98ac7159d073e257837100d603f40e7856286e30c545658ac9009e2ab422882ad142a2b3a0a9c31515962b240278aad08a20ab450a8ace82970c5434c8acb159211440a588d7031e158a0a5c4510ac6) (ReplayFast.packedGroup 6 0xfb4126836500da10f4480815f0e261a6411c80c104c20004156896d007203a407689df0a8a0efc19384e90812058c1c44401959e0ba442a43ed87da09d456743ed8ad22b2407085670b9617445aa806d087a2b3c138827304ee029c1db801106261ae44c9812b0bfe142450f43bf95920c4c18c88d70566106c48243b7887a2b2421188d7055a25b401c810f083618bc18c838882632b24139803481bf1e3448440358b06100c1ff82ad02620acc01a80de86eb0ba44f74365927208e63c6876d107e09a205ac31f13fd019e2ab856904720bec11c8365016a019c1ba438391260aca1bac0c1159202442b3854d08460ffc098841b12da04a21b2cac9012202d42b3854d08010c9e20d806d05660ab40238101159d0bee05480b1120108e6565869881ff006403b8600816b03fc05a4129959e159c2ab8569158e0ab403680a304ea240207fc0ff0d3e14fa05ac0b501ff21ec45386bf1246135205ac031159a1a6434e82610e2a0bf40af82d115962b2403385670aae15a42ea80b5158e2b3a05ac2ad016a0b2c11788a1102d02d65648091159601fe5648423007219e2033c07f00622b3405a80010a9a155c2b485d50b9617445aa869f01821a6434e82610a7e2b245658715102e0b2c4108703118a019c23d8a7914d62a6420e832708360bc2033c24f118a000429f871506260bf40af8ac916122b3c13880ff0686019a07fc48f09c612e203fcac910021fe403f40b595920c4c2b3854d0122108c1ff407f8baa00c4566870f0626005c0008015102e1a7c34e82e30e621b0435281b70a2a2d7c211843d06fd019e07f80dc806301fc2a68569025201fc0338a1916aa142c5268161076e15342b48ac90d6a022c15980850f820edc00c806d04720d6c5648035028e142c16181c5006202d211cc2ad010a2b22094c28b159102d62a28acb0d31029e1398275051a0efc1e382b280cf08e41db85670ad22b24033807f0a9a15a4036808b119d019e46b80671592010c455843d14521e72033c0670f822b1c56740678ad22b2411c83b70ace235c17d8ac90086144c2b4807f0a9a0b0c05a8b55058e13e411c807f014e1e645688ac90086144c03382c30ad2153403c82b30d02109434e877d084229e42ab85cb0ba22d541b2884d0642218c1c181850a7e1c6c130812902ca1b4c214841c86cb2aa4567852113e10bee1568ac7159d019e03f8ac9058608e41db85670a9a15a400c801d00da019c46b818906b6224a11ccacb0d31029e11c8ac90ace1534053807f159202441618699159615a42a68ab70ace028442889b50a79029e04880a70a7908e656889870a79088e16189a6824f1a7c34e80ef88e61b1c1574081811a21b203fc0ef1332020438b807f0a9a2d5406084251592010c289832104c225c43bc841f109503be56586988103020411185d515921a7c03f83210f1a0edc2b3854d0aae15a42e585d116aa07340ea86990e322b2c060881705961ed40938425166e2b443bf82fb0642109459b877f01260d94168804304721b543e082ad01de1512093c78d0e32030456480430a2618ac09389de8103088c2ea80810d3e266403f83210f1a15342ab8b550d322a4c29e889f131a26145658ad1084a1a7406083ed03aa1c6440b82cb103a1ed41ba8a7b027a1df447e86d7152e2a3c291815f0a6628ac2a389eb110a19221f6c0c1113e2b2419082610ef2142c18e85ef083602444364375959215345aa850b063a17bc20d875506e9088e564808100fe0c841db854d16aa20fc41d8acb07da235c2798a930a7a227c4c6898515a21094302889f10762b2c41e883116fa2b243c682230d92142c18e85ef08360244436460584c21de4285831d0bde106c048886c89e720fc5be883b15960fb4564807f076e159c2a685570ad22d54279865d0daa181232ecac9008620ec56588d70642212c2128b3715a21dfc16182fa89e72b2402183b710762b2c41f83ed11ae266438b8425109620ec565883f13321c5c2128ac90c09088e3a382230cba148c27946d58086144c56780d106ca160c3e082ad0a8a03a420f8adb04c51816021851300fe1e342a685570ad2172c2e88b55083e190c46d812788360d0c093868109d612ea20fc5ef0636106a1f6cacf159226642ab856905a201b438b810901361094134807b10da0302040c07f01020c7c568437588360edc03682b311ae1b5207fc41f0fb102065aa807f0d322b2c56483b70ace155c2b483ed0a5a03fc2b483b700fe2b245aa86990a5a2b2c190856706ea030453e8081159e05542c18093010e18141aa877286eb1f043b140ff89720304190852d0ebe02040098a7d00861edc1ba8321018a0c7c07f80de8f6f010c289808114fa038411c89010126031c3db86048ebf1f04289875e8ee70e943b946b18136098a1f6ca990c0e271c4e2826084bb0d7c46a40978a6e0d544244081812e020209eca7b0efa29aa03fc07f1156097456883b70a9a0fb4168839302790fb656488ab0d322b2c21e88d707da109426a43ed9592010c3ce413d827a039a12ec07f1592159c2a6842304ba0234447840884bb01b421e80870d322b2c2c18ace81c30fb412e407f959201fc58681f680ff03845688ac914061a6456580c1076e159c2b486b1055a0fb403f46b18d3a0b4451784d484730fb435840e18baa2b4456486991596))) (q (q (ReplayFast.packedGroup 6 0x273c56b42e391561dac2f642658dc61b3c17140a189762c7425b407b90621d342df407380f601cc1324077814201dc13245359ce224c43ed40b7911602da28ccad1063e1e52279c08d018a122a276c6d308721cc4352411d86260ffa08bc929023a045c06244e782121d52271c08f049907be0f081ee8853144c47f426f814201dc137440388360a0445b4401818221121f5cacd0e1e26aa1dbca13159d0eae3be8ad6872729e4264438b95aa063c234810686cf2b5428484510bd90d964bb82ac8647021c2c142fb93322a6444186cc84731424510420b9e3e0be42d7863b125e20da0f9c32b0d85073e734872d12a61d043a583470d9619847768edd111225bc35e8e7c8263128c34681e481c333dc5668ce30d1a2aba058c5210a5622da054c95b12c62b8a04ac861122100be0178acb0d3101e631386fb0646019e3418e46806b0fac1594031959e17fc15985f501522402017c031159a0254387802f148600d403388010616125403640678d3a00c4566870f005e019c03c8a2f024e00d434f88d91242135203cc79f0851019e01a8095005e290c34f869d08e600c4566870f0a9a0524033879f02421bc428f806d9332220c54c83ab1295019e130816d024d00d634f869d005e11cc0708ad0805f00bc5688ac9084600d40488066806b00bc5688ac9084601e403685670a9a02441ff8035062e04c4567403595922b44048807900da159c2a685570ad2093417d8acf076e00d2033c031159a2b3c03c806d15a22b2434e869f0ace15342ab856916aa0ffc18b803502aa240406384b909c602c43be86dd00cd01e656885d5159203040188acd0e1e159c2a685570ad20424046875508060b2c050807704d208e40f98067107e297440b402f8baa00c456685570ad226640178019004201e41b285ff159d01e61698021003203042ea8031159a0254387854d0aae15a403c82cb159e026c2ff890110b6057c40b832d14b61d943b087d0805f2a4c1b389990baa00c45668ac90d321a74060869f0e1e159c2ab85690b9617445aa806d07162b3c017877d01c2082c156803907261e7c21c869b02be24040e78003003a042c02388930756040427684b1110a0e8c29a80e50c960ce441f8437102e10cc16584211592030434c80db1596277c20d41cf82be17fc48d84e30a42161c340402f8baa35bc0188ce3012a33dc566868d18be1a646388ac90d26215c0948a931bf238045aa854d0ace0c141818cff094634f469c8d530cfa2ad444a865300161c1c1c78e1b0e3e1c941b3806d0ad2155c1c58acf1a8a199433589990d063b540608e831d8614242ac80b1090a042c0178ac916aa153428485690aae00c456680950d3202c4242810b159e266406080390802011c08084e7109500be01f82ad11f2251418a8e45005e259c08087291dea139c4a98741039d0e4e517839284171a7434f877d159e0004130853f08721a6c0af890109e629e456480c1000600fc08583ab1096109430485dd064221ac35c82c5110a082a279c5ff061f0c3c4d944e78ec21a64060870f084a1f9c38b879f0dc61a6c1968a59107e02ac46888d30eb11216159831b0959100676a85591d863a0c34185d51ade00c4671830506062b3404a868d19ee33fc2518d3d15921a4c62f869918e2215c69c8d530cfa2ad40948895152637e4700865300161c1c1c78e1b0e3e1c941b3803911f239144b3872912a61d045aa85690aae153428480b1159e3514332866b1dea073a058cacf098a055424680b11201073e2ac8ec31daa219c5598e4f1cd239ec4b788891dba3bb4330854b068e165432d81cf1d8e24ec73b8e5b1cc50e2e5648ac7159d0d9e45584d5084a0d641ad84e7159203042b38b5507160424041884b05a20d9c1c9890c87172b242b3856900da10f4279428d8f1a1db2096cac9007e042c06d4129957e2a7204ac129012602545688b5500622b34564804f0ace15342ab85690b9617445678583051a0ab4000851907162b3c5668ac90b06013c13082d1055a04b45498484825b2b245678583087a013c15686990182142418a848f0d7227fc442812d08360bc456782e90f8e08bc159840100922b0c055438b883e2a4c242428d959e0ba42ab856900da055c3584129812a2b445aa8ac90ace15342ab85690b961744094800106b21464146809515a2182c0188acd02522d5456485570ad2172c2e88484851b107c2848315028a123c35c8885025a0e2c0608699159e1f1c17482b3009204044d4819d015619d42008177051911062ca87510882196a28cc79f04c1121653c835900021a7c34e82610efa10e4535815f1532121407a8acf0802029c284867489e72b1c56741299592013c094441f862a039a094cb551592159c2b48129159e2b1c3d540958ace15342e585d116aa038434f80c10d3a2b243be8423012202d4485831f0a122c1424789fb012a10343aa82bf0fb110764cc85428813024456443ed8566031457d43b795a20c5c21183fe815702ac2dc4327913e266429e887b0faa1afa125c9990a31058e73c893a81c31a6456585690a9a00c456680e10292289c36e86d30ace172c2e88163049a272c5678275014e01b413982771592160c1db800104c1058e0488ac881d30b2c381824a81c3019c565869880cf2b240338031159a159c2a685570ad2175421180e10122) (ReplayFast.packedGroup 6 0x2ab44fe4141805e2b5201ec22305860504159841b007927b606385f488833b0c76388070cc2152c2208346816f273c05b49ad8dee26b23f7c7c102b61fba4f5c7c10fdd273e0b08486808f2b2c159841b008e04024dec2070d6d26ee0178640936b10641fe49b38042006415c85ff0116080434249a7959602fc17089ee9347011402186a29307260c56b491f828a17fc48f475f9c8e1bdc3af41f983f22382466c8cd1565134e04884d2932b2b5c2c6844b040e16124b8c5910afb15dc017845d0af903fe56486991596030456789dd070a24cc07f82cb107e1c3c40b45a38baa168a376cab30dfa28f437648c58122231228ec42b059a1472472c97115a1146656884230a311a1e34386a8916322c445e88e48c3f0b0c30f448395ae120c5ce8a3e8e7711cc56b45978122165a310c3230c1d070e56681c9038628cc310873a8223321c0888c8493270c7c28484490ac612b41d28a1e931309e456744dd85c214b421785b109b903c656a835501e1260e22e832492ef0c6c15946a791121a9a30ccacf0b5a18624b9c1410e2525c62118896807b00f40714963933e2c0a4adc0a70d09253667b868d124525164398ab48aef15dc5aa84ae915b2b544568b55012d24e6290852b15c117c622485f081d726a44d180ea8a9b153433f455b88ae267c2ad8352926f21fc50b45578aae14d21abcc7115962b243498356833f220c521819e815302a4737469791061a5a06fc9bb01bd0ca619484c301411ee623287b88e43163422585788e3f1c7c3908a3d1c3124be4d1887d145e238232cc3490cb124a656a851309f10cee19d8a9c924733fc2514265838e07340ea879f04c91ae61ac86b8922326ec31f49098b3a2baa3a9c35b122504be34e869f0ca21552031c063083604bc1fe46bb81121d4a049c0930d7523fe54c8a6a8eaf14c4297870f0ead23ae0c4862c91bb28142ff48d5933221ec4a1487190e2217450b48d39aa2359a355c3cd0d5523466a285db9a5e178c2ed48cf9312260c2af48ad95aa14dc1aa84f68ae324dc56741f983f223aa192cad70b5a15c2188c3110649228615785e90129225e56880910b220472374cad70f3e18fa372c6e50bc61ba2240c273090102a60548e70911f2b340a381ba911b191441c488b917622e435147938846010c3c9441595a2164c20a83fc8ee711cc3b9486592e62b5240dc1391495133e09f888c89972b34410881a85f3396c3418e631cf639dc4b7893b0caa0be21a1c3430996133c45b485b95961a6242bca2f13322382371c02f0dc5187656482cb1042187406c46af82aa12e2353cedd0e862ac2343cb7b0d4d02be212871680772b3401d80af0d0e1aba42ac521097e0282428c4b9133e1a22412c02101012076453824a902706241ad88128fb705240a385268fa72b542848ad88e27081c2fa46ab8ef625340fa44d989b222da314c17715cd0af615e85e08aab0abc43d8a16867f08243c6833e8007179c001853485bf0c74261848a838b071456b42858efa291a0eec4730c7d07163be8a7b099105f623885468207040c5674169933e167a081c201030e142c416871308920b7c297880b030e1a645658ac903c2155456482a10a16061c0e28ac90d322b2c060801f03ba2b2434c80c11596026c0c3880b0e2605f415087db0ba6173c224815d05be23d4136828515962b24087810302d218a2142c99f050a09f43e941dd95a2108c04041c583ba0acc0a18043038907860f08049021600f403286aa8fb71124285852f108e051c144855503ba05e20bec0c10baa05f456447138d3203043ed85d5030e2b2c17287128fdf0ab42298a4e8fb7202c34e8ad70d3e11cc31f4611862e1842340c51300861a023eac76906591f1e18e87b781ee0ff23dacad70b16112c2c247ab8b5a112c496477f8c12219a3bacaab04c51dce54c862f17061a223b5c93b0ebf2b7473c435f84121e341af475992fe030421280808ea310f41b3473b959a1c543514713856e1cea373c99f01722b3a371cad50a5e117427d46d7800e2b3223fc635148611fa36ac2e900aa076a2a2c5ad0a8917ce28585f281032b2420d808105651556010815d0aaa246c2d688cb0a8a16844f6435f85861fba10ec21b043a0d7a367c17f104915361a4854c89c71674271439b90ae0e6c56646c39592235c4ed404d8bd62ce402646bf8a561f62057cacd007602ba35ac5e3159d107604f841c867b0cf46848303060a33946718b271a1501ee3a7807a896b12d4568469586aa1a522a2c54515ad1ac60e38b088d5b081c456467d912e2afa094c897025119764328ad48ca72c2c56a40ff804203fa1bac375159502564de809481d32084074464b8a5e1b9a324c35515d90566232815889ef13dc56a44f5884e13d20dfc1bf15ad18ee5208a7e8b37119410d888c8ae32b5c2cd857086a729a456b432387a60c8a0f9c35303e5025e04b8ad488db20fc356411f946e047a22ac45508d90d861028ac680a30d8402845358a6a39ba0f3c1e703c918be4ca8ad68c572b5c54c8a5e8c17007400c81f48c13008c00f81f48c0b011406c41c185d2237205bc48d016e07022eecad50b862c8427e42f38a120bca2dfc50910e916ce1cf8e771cf21a0c72386f4823b04745684569937626522abc2d50bcd15363ba80e08a8b16cc4658b9b0d11150e5808ad6896f)) (q (ReplayFast.packedGroup 6 0x244e568808707f92186430877892232b3c53b83b691ff21bc2dd86f28f7b0d244a68ce487770ab43de813f077523ae3468ae50d1523761398a0891b3233417c470999ee1c220e7ced5039d234e73d8e670ffb2b7c38085bb947a385226dcacb013a015420d80bb0b7511fe1d6847e85030a0426d87fc8b7f112429683550b7d0d3656482b9069921460a486dd0b16289a0a8c449038e031415981550f5624b44288a1104121e340a84615814e185244bc275018a237244ac44909150d261a484a312c2275432c423f847e091c06c42f99c8a2b447278e690e5a0be2438c5ef090920562d285ab109d05e63b481788fd3298c4b486c50f8f178c39247c38946210417b47a98d16210433f479b8b3a26e222fc45f065620ba36bc52d01410e2e56a852f0715025e56a80970dad186610d86188f2b2b5c10e87b48f0f0e9c3a8465f8cbe2b323b9c6ad10e509f616d827d013609a23a8c5ad040e25c2392cd430d1512b64558355133207e2244c48d16721222225c44b09591c865678d450bc63534122471f8f1a00bc0e242f785ee128c4b089d515c91c262e68cff12c225346728ae48e0b199c553868d19c90da638283688d0f19a4356870710e61a1a0c5c5cd03151c0671889668dfb38c450746f39c621c92377ce2f141d1bae37786fc86c70d8c37946e5912a1c7a371c8951c351b7e36f871e8d9f1b7c70d435d9aca0d72362cd6515390cf619e8d3a8d630cf469e400b867a002a181c3031a751ab61818d3c8cd30c0c005439b873619a233fc39b0cfd199e1cd8d3886930d24333469786921c0217bc2f70ccd01ee41e807a8cfb0d544c9465d90e20aba1b8c67d0dc9065e0cb83708caf1dcc56b464b83aa24ba0eec1dd15ad181e3e38ad08b1f1d4456a4555945e1552089c67d0f8503d608980f50932123a2b4c56915ad15de4758ad48ad7244456b45418e422b5a1c9c39315ad12062408ace89cf1b8c56a44cf8406133a1e5c4e715910db60e980ce86d7112c356435792b22b2218bc57715ad09964e182648547192c56a4131813e1a5a070c13101c2079456b869915962ba456a41e791862304351413198be1a646b783490e020c0c151813103cd03861a48701060633dc67f8131062e03840608357108a2b42070c0e10a821e1c3758d4486af147c5498df885ff2b2c63886930b1d0256451809483cf0c5c1ab407780ee1fa20f2c1e703ca1c3c1a48701060635bc62f8a3b05460f2c098835683cb0bfc1a481e485ff3394182830303ce35bc18b82ff156a150434c8ce5159631c43498c5f07350da6383865c83cf079c565869886af0bfc3038ab4842b0d6410a41e795aa079c32b80bf0a3e37e42e985cf05420d5c5a0836906d60db406d84570d3e1a743be834309150d5e1ab865708ae14bc284887486af33dc19e856b0d3231c417b8701129a0c5c1ab85410f0e1a6463882f70e0225343758d4483cf1ac43628ce3060a0c0c34c8c7105ee079c69e831715aa064c439838f150d1b1656a81028d6315ac3588ad519ee0cf42b581870d3231c417b8701129a0c5c69e8873071e2a1a358ccf7067a338c182894d062e1a6463882f701c215041c7835d0f51195e2b5869918e20bdc380830315aa2b3c6a283cb0cae061c0c9894d0d61195e32b868e8d63038469e88730dd61e1a32bcad50cae17545234687956a0bfa32ec94505fd195e28f8df915aa205454982b9017e2b44211859d063e277409686568c0f34f4439456b95aa2b34021882a8a3f147c2b587110c0e0d240f2460799ca0c141818d3d10e515ae28f8ce5060a0c0c18b834903c9147e28f830306921c0228fc51f07961c442638d3d0ad5173617b87008ad70d2438081e7129a338c0818ad48a8334f469c87a68a3f35bc2a083ca898f2b3c6a285e311a511fe18d867487973514567800b0bc61c2218bc00b1a7a1c1a151cacb18e21a4c0c542438f362a32071c41b01c508363438acc838f112419441278e3220ec23f405980b22b32009c01315910486521851e81bf1bc421c4031840e2baa009ca990026266431281270e2e10940e380c11532189434c8013024e266438b8425122a2b4456a803101be024409041c7922a0c843ca4121922a2b442c5832108a21f1c1fe8419016a2b2c159841b120900c62b7855d15321894009812713321c5c48a8ad10b16109419086991596030404888590f8e1064090801b00610486159841b1209004e56a84511106004c54c81c7039a07543cf89c7133215ac46c820d08a200bc17184d505a226643128451005e0b8c212879f038e073446c8917087a0482106ca430e361ac4378814913d2208c26382430546123428f83ca82431e7c4e3856b08a2220c01781211486083432e8ad100ae0c5c38183fe841b07e410641218f3e00bc09081970b9904864e38451005e0484566850b0d9d1256521849506160b12180c897055902ae18089a90155116e22d890c8ad7168447f406d863e244a009c99900262b4454c82cf0d3e01b44bf86251286245446c879f024d05065658055142901b634c8acb00262b4454c82cf0d3e11cc3038acf002a003455680850d8a15440a0856b04462b343878a2f14861e7c34d86f10a3e01b22b5cacb002a003455680850d8a15ac17149438c4a245c4bf40139332220c0068013074e2a640608943013e2bda111c015001a) (ReplayFast.packedGroup 6 0x79c0a48a2681d720ec41f88010b5a081c321802f06d6163456488f90a121144008800d0fa603fc2958485003a03ac4a2842108660f5421a85b707ad03463468c5f1ade04a47418ac90ab23b54761828d135e081c2c68e0315d61b8c47f80d1102e250c4fa80f30a5a03b2079ce0d1c2a082c5598ad11c8a1bf47278683152639a43948df91cf6254c541896f0e820354444893b1dba3bd472d8a1d088103b601787d281a32b24103858d15d60b1c29f8a5d0d322b2c0688425114e1352068cac91096106c0e383271231011e0cd818915ae073438e804715921a7440b8025005a0b1c068826101e6033c07688f915a103ce741819b008e35bc0c48acd032a338c182894d0d5a21cc55a868719ee1a64638868d18be2b2c564869302521b94567882d1c061b8c47f8f1f004a00b416380f3039a062438e8449152614f456881e7029222ca079cdf911f219ac37686fd10fa3bd417c40ed959a28cc27640eb8bee212a068c19b1ade0624566819519c60c144a686ad15ae07344398ab50d0e33dc38e869918e21a340238c5f15962b2434981290dca2b3c4168e030dc623fc40b8f1f005600a4012802d01a2115c4e289c104be3b547618ef50ab203ac4538831107a03cc0e380f707221f9c54980ed15a103de41f89ef159611b44a280fd11a903ce33d85591e3e383470a8ab30dfa26642a380f31c8e393c74181ce81d737e447c866b0dda2b4472286fd1c9e39a43968e5b0d060542068c8a703aa066c6b78189159a06546718305129a1ab456b81cd10e62ad43438cf70e3a1a64638868d008e317c5658ac90d2604a43728acf105a380c37188ff0d3a3c7c015802d058e03447068e1501d619ec77a8ab30dde21f42aa88610ab23b0c42f8e471c9e3a0c0e740eb832a33dc0cd8ad70e3a073434c8189159a2b3c023882d19c631c43468c5f1ade2b2c56486930252380c163802d005200ac182894d0d5a21cc55a86e30d0e1b9447f80d11c1a385434484c9054e229c0ea8817106220f441f8d451e3e00946fc88cd0dfa03ac564836d11f22b42075c0f711f229f453a8e451a5e1f3c72785e30fee0d8c734810b02121cb40bc86c7083a2484075871682a3398c73d8e77073d03f64cf892c81e723cc4788ad7023e14cc2918a6f099903b6284831f0711034656b84c90b42075434c8ac90d3a205c41f8acf13de21f443d8555064203443d782570cfa2b42068c52d02a214241d98674808f2b5c16380470a7e229c4308ad7058e011c29f88a7004a00b45648a3915a2108c4634047858e2b5c0cd853f005a0094014802b03122b34671819519ee35bc182894d0d5a21cc55a86870f1a1a646388ae50d1a2a9c69787e90dca2b3c2f18d450d16289470186e311fe011c6fc866b0dda1bf4453850904122b2c78f8ac918be1fdc47c8111021604247228e511cd21cb4068810b159e1f9c07980ed123218041db8b1c81a305e44e286c7083a0c8407e837f0cea280417680d10856256a0bcca891d863b5477a86a681ef2b4447c8ac8808f062456b81cd0f1a1c7434c8acf058e14fc1048acb005600a401288a315921fdc2fb81090dd61c0c02380f702f227144518a8082f3108c56840f795ae1a645658acf04120b1c29f878d15920094014802b11461fdc4e28a8101ed011e564878d058e14fc3cf87a104122b340e3852d008e054416a81451212294c12d817915a21dc4503805912aa0cd419983cf0dc103de568890908360c7442c80f715321892381c8a313521f9c4bf89870f022b442ce89090836071c3038a9910fe252a375c19b1ade2b5c3c6819519ee0624671869918e22b94566868d060a25345538d2f0fd22b3c2f18d450d1628947018acb15921a4c62f83410d5a21cc55a86e31c1a1bac37e86870dca23fc33d87df1ca239a439682c71dea3b0c29f8f1f0bee04245448e83039e254c3f58e4711491a9e37b80d51cfa0e7e1cf838d0d4d071e29681c6839b1fec0158025058e07341058ad1019e1a72105c96715910736012802b159200b43818ac9005600940e689671c8907363418e5b039a066c6b78189159a2084697819519c60c144a68d370d1a33dc32c87e90d5a21cc55a86990bca380c3718e4f1cc639dc4698ec3033635bc0c48ce3060a2b340ca894d0d5a20846978873156a0da469b868d19ee19643f486e50d32179470186e311fe1a0c72d8727071a0e7c1058e8312751c0e568870311f22bd4212853c92cf1c0c2118af4839b066c6b78189159a2084697819519c60c144a68d370d1a33dc32c87e90d321794701802b004a17f446681cd1579082e77a820a914b3b0c06a86f7127639f47638aba839b066c6b78189159a2084697819519c60c144a68d370d1a33dc32c87e90d5a21cc55a86990bca380c3718e45114a2b7c1b486e511fe0b1c77a896703ba07340e9890e92cf2b447228f1f12ce261c29e49678ab23b0c6fc866b0dda393c74181ce90fb077434e41f990fa07e20a5c14b159d09a641f826892c3004c25b49599042200a4a2cacb017a011a142c28515ad250e010801f00320b2c410807d15911b3e70086ce925f0b0c0a3850b051305fc144482d95922b2c3498c5f18e235bc566868d19c619946a24307959a208418345158a2a20b2088c1110729245e701866a922b142c526475f887a185206ac9ad0ebd034e06a80d30711))))) (q (q (q (ReplayFast.packedGroup 6 0x247a0a1c2050285128e01084a280e301c456742a7854e2b520e9c1d30c950af62e782bc89eb172c27a45bf8eea2b3a13ec27d159d16ee4298ad4899f1864567444f8b7e2b521cdc5b907350db622784ce839307241b6415182a216da2dcc3490ccd0a6614c84b8866b31c467182f718be0cd229cc0050251050e0a1858d05860214139825489470064215c2c3028e0dd60458374882b2b2c085804901550e96042861a86eb081c2c68a9486c714e41b1418b8092267406240778316128a039c0730f9a01da180c5b50e5101c604e807107dd0a664cf8af1014107860bf82e903c108ee34c80c113dd055e1d2884f011a1052098c79915a103ee1ba82b280eb01d456a40c7959e05743a4407580ea2b5c3c68a7b0992110c4e1826080eb01d442d852f08ba21241ac804f018e01d422e82e7133225fc21280c100861e72063c7b9055901d603a8ace808f38346fc804680eb04c442d8075026214bc22e84a510b6081c2d6815d053224040a980fb047615f203ac2070a5e11742d6815d123619dc1748acd120201d414c80c70e1e0acc02481db0ed2197c28682a7087a08d42cd413182620f5c56b88ad02620c042dc8acd0e1e0f5c56b8537159a001c5688acf08560d5427c850d0646013c36e88210d4a15b43b486d504c2055c3f245b9860204c4566800715a20f5c56b8acf0646054c000856d04c10c06565869885cf22ac329426d929e0b9c3e7419583ae155a098ca6115a20f5c56b85b9159e0c8c0ca81c1009e2d54103830102ae04cc11a890104da267c098430195a2108c1d383008b732b2c34c404782221dec023436795961a620cac195110626642dc83d715ae22ac1b345b994862382292c31f0ea5141e4718b9711cd109e280852509f50af62838599084e0af2115cad70b1a08aa288cc5f12f508ae56b84af0456107c55644f58a2213d213dc27b074900163bd83cd0009119637785bb0df9053e232814e8b2716342c984848b6f383431182dc8b2b380c70a88cc8b2716342f545338c1a1f7a277c1d715050ee66ad89891ab10766011802113e9075e0eb81d90771078e0f181f1077113b600c801b13e911d607d8444832b065456b8a7b0f1a132422189c304c110d62668449133e246a16ecadf0c1a0be2002c00503e906560ca8207159d06560ca82dd0f4a10d434e42dd95aa0b1c297845d0e3a05fc0c98acd159e16b433b847515aa1174567815d07160a6421e82dc88eb2b2c51d84750af112b644184ac867f010c211831f0f262cfc1be419595aa0b1c1c58ad1159e05fc5668821032a0e9c22e833f0e9a065a270c8b7015511b653180f688971bb4727444199fe1f0a07ecd4501fa2b3a21ac63309dd10ae027862087af1e3446d43d5954e1c82155c2ab14a10f3e7238ade873f2acc37e43918b26123a1b1c7f300690cd607b86671a990546311815085f3380417c40fd954e03f2199caa714c50c9e20981f485f31b8c3fe42dd95aa14242f642c795aa117433742a78a5e191a148c5951dea196a12fc9bf0f65096e565809b021216e210fcad1043e0a4212bc42512fd0756137893282f32b3c00c870a81a32274430405f959a0ab43e087c8808f19fc5128df915061dfc1ca402d818a2252015cac90086144c340805f070100a60cd8189159a06546718305129a1ab44398cf700161c1c6b78ab5071e05e46fc86df005220ec6388ae501da380437188ff008e07540688ec3004a00b477a8ac901d623e43358e451d061c044668e4f1cd21cb44a98e831d86396c3418e631cf639dc4b7893b11123b1c41b8f21002500a60238451159e35142c6819b03122b340ca8ce3060a2534356887319ee002c3838d6f156a0e3c0bc8df90dbe1424068802b0052009401682c70d32004c5648351159631c407588f901da380c3358e450dc623fc38088cd1c9e39a439682570eda282c45387f70bee0424225831b083617aa12bc02d004a2b2447c8e450d263c8462f85e31bf23b0c0ca8189159a1a340cd8d6f19ee338c69783950dee39f4741838d1dea22920eac179004a00b456888f91591073e5678d450bc613820bcca93008e05e40158025005a102456486991596108c42586790b16114428480b5063e018c06941cd8b1a0b720bcca9315a105461da8ade81ff178c28740ed8d1a2a9c07f40d19d063bd40768e47033635bc0c48ce3060a2b340ca894d0d5a1a3467b8659154e1e9c55a800b0e0e0e3c07f86e50b6a00b40128ad101a23c8476a804700561c7472d8ac911f219ec6b78ce3060a2b344a686ad0d1a33dc32c8aa70f4e2ad42ac8ec302a21b8c70180eb0d31054656f8e670e5a254c3a088351dda3b74444896f1cf62b2447c8451159a39bc738895f12ca0a6c28485fd01e60bba07fcd6f159e351407ecd4d01ef178c4b440f382920162076c18919c60c145668195129a1ab43468cf70cb22a9c3d3800b0e0e066c6b78ab5071e03447908025005a3bd45498e83159237e447c86df1c8a16d434c8e4518be2b24566868d1ade338c5658c7101d61a4c0948e010dc619ac38088d881ab035449d40eb905a2b3a068cacf0312338c1828acd032a2534356868d19ee196455387a700161c1c0cd8d6f156a0e3c564804700560094016871d0d322b2c638869318be00bc566868d1ade338c09486e501a20cbc56680eb152614f456887f90b16) (q (ReplayFast.packedGroup 6 0x38433785d10b9601c44dd8d451d06013c56782e908a23bd43418ec3066a380447f8e1508aa396c3938953011a39141d385ad045502361038ec30b6e1f8c4b7807b1d8e24f47318e4f15663884053888680f73b0c333407380e22b542288acf00261582038cacb15aa01542248acf05d205740388ad70f1a29f406088cb080e01cc02a8ad51596112404b8acf00e22b5c29785090f1a030453e88cb02ba10d447a8445080e131420d807b009e02ac410807500aa2b545658a930892025c567807115ae1e3453e88cb080e131403d8e5b18e217343498c5f00ee1dcc6a28e0d01c237e474185591daa3bd43418ec3032605fc38e84f11ade2ad419a866f141a380447f8e150e4e254c3a08633068e18643308eed146a25bc3f185b708ca39145598423118e023443340ab89f20d64198846b067210dc19b85d9159602740a58217020a06a42eb81b3086501ce56681e100860b9c06284d5131601ca046c0450db101ee0ae82e90a121124297810709fa063c21e809d0b7d01c65678acb15aa031c0468acb15aa26642248acf0a5e19dc26284c3083616b40ae82e9104201c410487890ce202bc01f80c1109501c602a8ad508922a4c2848acb159e013c06080711596031c03d8ad5089214bc25288850cee1314174850900aa025c0cb84f102a607443a6874f062a096c28386450ce901c6153835900e10236566817b087a0a8a03dc38b0b1d01c606387a3055a04fc099406582da1552030c58b1609017628d887080ab1a6402a8acd02622b2a02dc01f1049016600f80210eb1015634c86a700aa1a7c02c405580aa2b44211831f1596016c1728ad503262b3c032815d0a5e1a9c3c684490a1201742d088cb0ce20aa427d405d80b6015456a852f00ea11242848ad1063e108c56582e503262b3c03284f30182123c2b184c3083613ec15082f080b701d45688055063e108c353878d15aa11242978acf0382016c1aa832905e608ec33e816907d9016e567815d0d4e1e340e08ad50a5e14242248acb15a20174568859d15aa03040c78acf038201d402a850908922b4418f84231596121c24785630986106c02d843d0c7208f43aa405d89f6139c27c80c106b201842d08599119610d420384c50836039419b85d90bae068402e406191561a9c0e080750a121124568831f1596123c146874d0e9e016c1258a55087901760c5810080b72b4421180871226242c1ff892700e1015635380550d3e016634e810280ab2b2c02e8ad50a6e11245688acf03820574060805503260af426e86d500f6198c0f58061135210b404f87d90531015656a86a70892017429b8acf15a21d8c03a882115961e34224853700aa1c3c0e080c113de0ca40ae898f0d3e205c34e805902a6136c02d84c509d21ce4079850480f727bc1948acb00aa0d8c06282b3133e169c05081e9110a138202cc001055e1b4439c805880b72b2c29b80c108920ca40e0814109b60274217842d125a13144a385a7014204341cc805a80bb1a9c02e869f03b5017656a807b0326208456781c113322b2c44f80c115a2108c02e8019003e0084169808d02121d5412d808106ae0a8431b80450a2a203435182410da211c4130887b11d101760558acf02ba2b54297807515a201ec15e81930d4e1e3441081c113322b2c44f80c10846112440681ef0ba60a8402e852f018a02842038885133e169c366859f02fa140445b80db01ba01141f1864e83df2b2c56a807b159e064c34741db8d3a040e009865681572b3c0ae8ad515a201ec15e86a70f1a070456580c108461124055808d02121d54202829d056a103413785b111961f6420c40ab913e1a9c4cc80750f1a2b542248ad108462b2c0608acf038201ec0ae852f0326040c2e982a100ba14bc5658ad1018a02842038885133e169c366859f0156043c086880902f9040e56a807b113e1a9c4cc878d08922b442118acb01822b3c41081c10206203429e815d0a5e0af40c98515084e01240ed876903de016445d8190884f14bc44f8acb15a203140508407110a267c2d385b10b3e109c45b80aa80bb17dc024805d01b505f64fd82d502f90646368854710f6098203dc6a70d3e01ec009869d0cad01ee353878d08fa0644547807a83231a9c56a8acf10421e3422481c10d9606442668a710dc1106628486728323057429789991596227c56884230aa20c8c02b855d0ade12940a9853d110a064418f841883231c3c0c846cb8d4e1e3423e86cb151e01ea365c6a70d961e342668a710dc101ee44f899910421c3c03d88168dc31e344108999113e11f4387807b102d1b2e5678ad115aa1d42353c6cb0d31199e33388070cc212dc35383468d972b2c56b807515aa114456885190a120c7c027890d074d1b1e420892280cb00fc032883888332b44046826f07f9105625b8346832314bc0ae891b05d20fb4024854703b622e445d81ee80ef0bdc420807681572b444a586cd015610540c88ad1011a106420241918c6e23a423882d50566104c0c846a78a961a9633485588cf73b1c333466f9c1a1c8c30686de872f39dc1cb45af8b5e1d0a335c5af1dbd19a644487428ccf222476f465b9cd239f2325ce670e55191e33487068017002c38346339e3e1d2a310cf1f0dfd186678f86ca8bfb3c843a545ed9e421bfa25bcf210d9510d625b84348bd724dc15745cf8036) (ReplayFast.packedGroup 6 0x156407982d7159a075c34f80550d322b2c567823f0ab23b0c7068a931bf21a346a28cf719c6317c3498c7106e21fd418289230d622b941e383d5141a079433780bf1daa3a0c211842703b2008a079c2dd01e508fe3c680cf0d39075e2278acf159a08fc44f8df911562b4456a870f11f2075c41086dd148e27344d1423f889e0b5c3c6869f0d3a07140c88df903ae2b3a0c8c4d513322b34410870f03ce22f40c841d785ae015456686991596079467b8ce3060a1a3449186b118e22b941e38c5f07aa19bc2ac8ec31c1a391c3498ed51d0635141b88e5b03ad0176096823f00b905a60b48034801f142400785250c6e14f2213ce5b073e129c21385368a7b2664458853c8b032b3451687670d510e4635f8391127115fe022897c8a4f096c4608526810f0c7c289808707f615c6408843c81e7391456f8ad103be2a8c07986830fc112764e1849c8aaf015c18a86b88a733b542ab4459959a338c47542d7959e2b5c56a85d503a101b62c5863900da116207bcd45159e14e407b404b821600fc1d9804a83fb07f416b44e98c6e1cd223bcae509d102de2858147016e1fb2011c2b9040211dc011841a806b24b401a454b894e2a0c4b7839b146a398c23680670a950a760988cf711360a722b0c999113e261c4bf455d98e21c2467b897b0539155e761855901e50a7614e88331535152e3f883a11dd20a441a342e585ca0aba13fc39f04fe0ee229cc70919ee2b34671868d15ca2a6a29bc96f01e7254c07945338d06295a055c69f08e500166718305159a1f8c2538e6f1ce224c43fa8965000a02aa15ac5bd15ad096e46188b512fd075e50681510fea106412d895309da075c15a80f286570cac12e425b884e254c551825b01e5098e56782e1083a098a294c7230dbe07640f186ab07a9114e22987c1103503ce51a866901e511f67068623081d03ce236847d01e5143e28783468a3725bc28d4517927a195455c8745085e145c1a3451b8a1e0d3a28bc6190a2b11b42ac450f8a0a18620a0ce450316398c0a045079dd2156220ace630cb625bc32a893d0b5e2ae420a4505946a11b2005c33d00151406358800a89e702bc35844ef88821ac2147c39f078a0a3a26dcce309b513a619980f70e4a1b12149c1d909da0a4a147c39f051e1332273ce5b09c5129e3f1823d0d06129a271c399047a398c2d943cd80f21bd430583cd0aae1bea0a0ce45028113864cd863a89bb049c348419f9332067a207ce0d081e105c30687f4899b383455284cc85473514567839f05461332193c41915f20be47378e7112620c9c07e44db80f2055a110c9170895077e3418404828308840ef8140831738340c542219c8a2b4449e8221028338340a04471877a1e1a20ac46d08e21052266c39f0c1a0ee225fc3990c1a0e6a253ce471545109e72d8426894b0ccc0c943ff8d2e01dc356864707fe1c4455a86df15f210647378e7112620be44b28538828734bc0a14341822622647018340815f1a5c057813088831c242e6844089473bbc2a5448d9dde2bf223eceed0c4111c677685ec88db3bb457e44659d923b62222ce030dc510d677a85fc885f3bd431943a19dea0e82216c86f0c95109e379864a883316d4325441790de1c9a207c6f30e4d101e4378728880b1bcc39443ff8b721e9a1e3caa70f4d0ee637686fc87371bb47284399956639421b6c6051591050e1b6814280b3006402c424384862b5a011c0230b9d07a60f488fa87172a6437341db83b62b5a02dc01900b50e1e3d4854c85ff0bfc5658c710d2616e21b6c0770e090d8e1c7866e86bb2ad41b4866e86af0fdc454435394da2a3c53543378f8224a215ac2b512dd0cd613e87d883db14a41e381ec84a7094c3e0810684d309a435d432995aa144c3e085ba85470a8c33242e795ae27041a9426f84de0e520e0c01903810b963c7869a85bb08040c742c7914e28e203bc07702610af62248928835306a433242a795ae0a9c34442b58aae1f8a153cb9b09990a8e0ec81e30d5509be1378a8285432b7c17c81d903c61dbc07e429d8b723532033c93d00ce090214cc9390bb909be0ec876e84b708f44b7424b8b02169418b42438f2e0c92120c6f70ed508f635e865a80e71ddc0398588845b03043df422b8a36281210bc449116507b625f851703d900b6284802c83df34bc671839b12d21ad20cac4ed032901ee7618ef500f63a0c48341e183c22b520f4c50906aa0c6c1d6838683c314b431641db94de299a0e8c57f15ad070656782e10402007c0108571163a24420d9c4a1094e12320c7c9df031d06a60ec81e30edd065e7068ab5141a0b744b483b8832709143e3835c831f15c44fa418b8b2a393a0bec19906d905ee13a84e282db08b433541579d9219aa0a9ce6f1ce2103c20b893882872b3c0a1846d10660e6a0a5ce0d0a660e52039c0730aad050e07b8ace828324f40b18931126a1bd2098c6970f790416358887282070ecc50f40f38c320d1a072cacb18e21a4c1cd40dd9096250447740af8d8e0d22055c9230a1d025e56a85d515aa064c163408d874e0d9203acad1063e108c0ab407389de1bd2038c6f5072d015634c805500e219040dc8acf15aa01d42288acb009e01cc0bf84a3122a24bc121814312ed01ce56a8055000e383403a8a931bf201cc2ea8d6f18e21734565869318be01dc3b98ab5141a))) (q (ReplayFast.packedGroup 6 0x87a10cc3a10431087e23684a31dd208661488346806700a401941fd88da12dc1a3405b8a32016c10a899481fb31c467b8d6f01ee03f20c6c67b0d4a10d41a784b708da1234772818d0fe107ce5518e210792286454584d906dd016e02d8ad48253003c02a8cf715961a4c6388d6f0252182c21581f480b7016c4ca41e598e21c24741868319ee35bc566817d01ee105407e8aa282fb35bc2778873156a0be40768c5f113503f6075891680b7146434180fd0a5a3b5402d8e4508921a6456581f3065e1d8c72d802f02fa0d843e0417d9bf2003c0708d6f00aa04c467b8105156a1b7c57c8c7101ee03ac17c891708961f8c73187771d06145a07ecad5132a015467b851900b603f40be81e503f6339432c8ec3026239143418e5b1bf2003c0708d6f00aa33dc0828ab50dbe383450682a10602156476a87e3071a1d0421783470c3211b451a8e8312dd07ee341800f00aa317c0988cf709e621cc6fc80e11c1a1a644bd85291ade2ad45068e450d1a351454d819701da1fd40ef85591d863b5472d87e3071a1d0421783470c3211b451a8e8312dd0796017836a82fb14640be81bf8f1a110c24e826082fb00bc1b5414f8696277a07ec00f00aa33dc27981310a32383402d8e4501c237e46b78acd19c61a3434c887306a203f40758ab50a521b3c3fa85b70442077c0a78175005e0daa0bac5591d863b543418a57071a1d0421783470c3211b451a87771cb6398a0a7c519001e2b3402d869d051a1e3438787910d3e021e3c6813d159a1b743be883d10421c3c53e82c713320d4c17288fd0e62197c3608a2d146212d42918345087e21ac10f82c50c9a07f202dcad500b60cfc0438acb0d31021e28c8087042a2b5c191805b06aa108c0a78b5508ce11a430788d7007200cc27281e50701053e28c8087042a053c104817d15ae0f0c02d832306aa108c0ba851914c2021a0bac06d063e08e429d823b075e172c16d8694829f003c566805b0a32021c10a8ad706460d543b6883f04762984036c4230a1201b2043c08715ae1d42043c05b067e016c5668169065d016e56a8175029e2b5c04381fb0a320c8c28984230182298402d806d063e11442c5857082eb2b2c34c414f810e14643c68a7d12c1021e56a808715961a62043c08703f6146456b8323037e11742d6842302ea0d641ad843d09d613c43d1815b029e161448d841b07f607220bacad70a320c8c0df85d108ba16b427a8043084607dc340842906260fdc1f883f90f820c5c10d87a311ae224c06c886d01020b04087834302aa12e40ba8939080612f20e4c0c110d906fe56b845d0af606fc1fb843d03ed021e0fd85130846146422480870a321e340e48699159608643c68519089229f446581fb064608d20e4c1c9093a0982043c5f30f26021c34c8acb0182242c16f8080846b00bc28981c106b20d6c3d187c10afa0d5c27d42198a321e340fd86990d3e0244565869d019e135c2c1802f035e06d40e0859b087907ee56a81fb0a32085456b82190a3207ec2b687a504c1086628484510a4a288c56b8451063e1ed424f86b90f4508563c68013056907ee56a89950a3237e400780e11ade01545668cf719c60c144a68105156a1b7c7068a0d0d3231c407b87f515961a4c62f82a303be07ec2ac8ec31daa1a0c10a8e5b0fc508561c68741042a00bc21783470c3211b451a8e8312dd08560fd85591d863b543a8842f1d06146a0fdcad50d3e1a743a8828483cb0ec456b84230aea068c04885ab0b4a205445b8af282d3003c3c684490a5a0d54211828d0d321a7c060883f0d3a27bc38f867d063e0bcc0b441d7833e1ec42aa41c58c7e1a7405541c1838207da039cacd0e1e28ec72d878d0d3e1a7407580730caa1d040e2842f1d86143a0e0c3130651066e5528199876a2a8a0c7c4c50d5d05f61258ad6820700e41c4406595aa140c29084fc804705ac570400f85ae1e340078a7d00462582007cacf15aa142416b878d0046003c46d8ad1063e112414b83550ac6123c08184230d32269c159816710b1003e01182d70f1a003c53e8960801f008c02e8ad505ae1e3446d850908922a645218ad1063e167c007848f00c903ce18f88c7107222ac1e04065959e2b5424b849b094221d410a826280bb2b2c34c402380462b5402e80431055017656a8023159e0b5c02a869915960ac43c6818701e6019405f8449108a05f472281e519ee31c438481050d1a317c4bd83d50cde29f44658e0d1d061a0c5498df9141a017440c82a91cb62be429c896f0fc6063c56f405d80460aec0218699159602fc26a842503f601720bec2d70d3e08fa079cad50a5a0d5415e406580462b4434c8acb0576024426b4023959e0b5c34c8acb15aa008c03282e10b5a142422e85d5017e07044d0817d137a164c0cd8057007e042c1a682ac80cb03cc0118acf159a2b5416b869f0d322b2c17085ad043211742ea80bf0e1e0ae44ef80650b46066402b841b12ba091c1784065859e027421d80850c261df41f7815f0aa208d4364806511f906662ea80bf05c226840cc845d0b4610f402b830e81e7008c5688acf05ae1a645658ad506461d4402b85a28047113c16b81e500aa33dc6718305159a1a3449186b10d3231c457283c703ae317c1ea866f1c1a23d44cf8acb0d263b547418a930d3e37e45678d45141a0dc43fa823f1d86) (q (ReplayFast.packedGroup 6 0xebc4b581e9029a0a0413d890081e70174197406f8fea1f8c551896f1cc601ba043c05d00b6159c19740819daa156411f406b959a2b541f283d307a2094a02ec05500d6290c02e8635024e074c0d4405d80ba1a0c0c28ec300b603cc7418df9001e03846b7805519ee31c43848105156a1b7c7068a0d010239140438c5f12f60a846a28acb0d260a7419d87f503be254c56a85d10b96159c060810714ae04f403d8e5b1cc5041e22881f281e7396c0da81851d86016c0438e83010239146fc800f01c235bc02a8cf718e21c240828ab50dbe01743418e0d141a03cc6728ae505420c044a9806b15961a4c7418d6f1c1a33dc3848105156a283457282a10d061f8c4b78ad508a2290c6a28acf18be0a7419d87f50272398c49e867b031a1a943e98107086a22ac08a84ad068e08d43e084b7131601a423688f709bd06d6035801281e701743418e5b18be061476180871d0602047228df9001e03846b7805519ee31c43848105156a1b7c57c895300d6017410a8e0d141a2b2c4bd80ed05421fd43f18ad508a215640798e831cc604f40fe41a9833e1a420c2c06b00ba298209ec7771cb6398a035c69900d601743418087010239147068c5f0ab23b54761805b1d0637e400780e11ade015467b8c710e12041455a86df159e396c57c89530e82283456586930b5a2b5422e85131a8a25ec14e82a106761f8c3fa896f146a11b41d08347096e0a442a8856f1dd217bc3f8893d1cc604e45518ce513ea0a3441f817880d71a640354139954606a422540f3959e16b45518e211c460f141e4820713be19142bc809b02f20bb41bd406f927a091a035cacb0182003c0358e0d1bf235bc02a8cf718e21c240828ab5141a038436f869300ba1a0c56785ad1daa021c0408e451a8a3a0c62f897b0aba0cec15087f50602396c1258aa31c42388c161814f13b61912035cacf0b5a2b5422e808700ba016c007856700ae15442b782c70a3a01ac3c68ad5051a1a7c34e8261107e04f447e82d107b203ca035c69f02720b2c035805b115608d413080c113160b4430e8069087901ae19485dd00ca0b3c037806b00d222a429588fd05e20c6c0af840304cd04e63c68ad50d3a098409e871b11fa0b4440b815f107e258c079c43d0651021e02a80871486067c079863503a61372079c05d1bf2003c0708d6f00aa33dc6718305159a1a344918105156a1b7c7068a0d0102391463880f70b6e1fd40ef80f31d863a0c4a980870d060854075844b14ae25bc6fc8ec30ab219a421a8347096e11b433d8e5b028103ce02e8a61010f017434180871daa38346fc800f1ade015467b8ce3060a2b343468923020a2ad450680e10dbe0204722869918e203dc3fa85b703be38343fa85591d863914075844b14ae0e343a08e8312de28d423683a1068e0a4477487f11cb60502043c0811c8a37e400780e11ade015467b8ce3060a2b343468923020a2ad436f805d0d061a6463880f70b6e0c0470687f501d63a0c76a80871cb604e2043cacd0e1e1e34146869f0f221a74043408180ba016c56a83e507a60f4404085090ea6116c156408180ba298402d83d107a601741f28acf15aa075c02185130f8207dc3a9843d0f46056c230859b0b5a2b5422e83d107d20f4c1f0869904c62b2c07980c1121602040da84d68103061448d808083af2b5456785ad08ba017402d83d107d20f4c1f286991596075c0078acd0e1e016c1f2869f051a0b1c34e826111fa0b4439882ad0cbe14343a941d783ae142456a41d78ea6075c15687a302b6090c48084eb1216246c2ff41d780b62b3c2d683d107a62b543a98675055a1e8c0ad82431202172c2e880a68273112c125405d80b62b441e883d315aa0174284831f0a4a116c15640f395aa260c194835b0f4501760798ad10f320172079cdf9001e03846b7805519ee016c568869918e21c240828ab50dbe266409c856d0e2e220c270819f14860f5c5678e5b1d060f4421183d31c8e383456a8acd19c603dc387882110a22b942db87f5064e0a5c104878b1416075c51787cb10ba20040fc8547092a03ac18582a50d9a112c2f38a91049626c422e89830eb6157c518850913461d4c1bf80f3055a13c440d4297959a1c3c441819f148615b44cc876d0f221a7432881d710ae1ec42a387470e6e0a9432f8a2d1462275c155882282731a6409c8ad10f322b2a09ccdf9001e03846b7805519ee016c568869918e21c240828ab50dbe3b544cc8e5b1d06108c7238e0d15aa2b3467180f70e1e20844288ae50b6e1fd419381390f1a1e243c58a2f04c203ac43d844b0a8e092c7378e7112620f6c4af896505361cbc28482f4827337e400780e11ade015467b805b15a21a646388709020a2ad436f8e471cb6338c57283271c1a03dc3fa85b715aa117476a8e83168e0f4421183d301d6112c09c800f159a1c3c34e876d107e1a7c02d8ad113322d1c1e8842307a62b54048877d0a120c7c29283fd055a0b44267812f04c2027c42e85c913ca25943dd4139849639bc73889310a120c7c29283dd0c0e0ab448582b3018a04e424842638d322b2c4cc83d107a62b542b3856f065222ac21e805905a21184130877910f60c84446854680b7016c56741fd927a07f2125c559082907f633d81fc848f195455c81fd8b5e07f211fc741146a07f621a81fc846b26644bf421f88ca) (ReplayFast.packedGroup 6 0x1a3423b40d984ae0362079c2450d6903c669785cd06061c244398cf7159a338c3468ae5094903864ed802c81a3163411140b3816627b2064ca1902c22452056c465091a141c10c4023830206c401140a58dea1d0455c86fb043d028656682c300861f1204ac46d0ab1023654181e304dd021e46b89f881031eb41304033959e2b540198acb0d3100ce0198ad11526012a039c999113e098443d897f117a151a034c0d104c100ce019806900a211c2034c04b113e00cc0608999084625fc45e854710f609841688751074e00dc2fd4033806601a4568800f159a012c3878821102e1e243c585e9130e08d2034c00f159a1c3c0198821102e1e240258acd1042266438b88510a4d00ce0198ad11526012a02cc151147a2b7a01ac3b5073d00ce01a8059064614b422880330a1222bc231893f0ec500d601a856d00960254130405b99ee116202cc04b006a220c44f89990a8e22f44bf4035809600d45498ad0806b0c8c02c80691cb61eac761800f00aa012c02d883b005e14b422e85ad107e030411d80350cc60e8c1ce86d7105e177c3ee815b005211bc046405b81020144039805b07a215943f783a681033a0c6b78cf7107631c43848105156a1734343830701ee03ac00180c90dca111420b8953010225bc3f18adf1526391a039c32300a211742d68983043608743d183a706560d94188857b015a0fd41f9841b039101a6025805915262b44034805108e101a6025899904b6132a02dc7b50f2a11343d1405980962a4c568804b00b6266444f897f0646030402c889f0321016e568875080b30f4444f899908ba22f42a3887b04c20b4421e83a7066e13a4409404b80b22b54284835508fe01a40258ad7001e0cbc4dd8acf1302115c47a899f125a046c2ac8d451daa01543418e5b0f1a03846fc8cf71ade1a6462f8e83026215740828ab50dbe01cc025806900b62b5c02c832f159e2b544dd835500ba05a456640739c8a2be419d82f90fc625bc3188741085e0d1c30c846d146a1a7c76180cf0d3901a602c8ad1067e2b340398acf00962b5c56a806902d101ce02c832e80d32b5c3c6869f0d3a077202cc0691d8601cc02c8ad10d0639147068e5b00962b5c007878d01c237e402a8cf71ade120c76a81fb0262156467281050cb22ad436f8a0d15f20a843f1838d0e8210bc1a3861908da28d4741896e80d301cc02c8ad100962b5c0df405980862b54284805b00962b5c3c68423063e14943c9837d11561a6456584491332021c02c80c1038a17c43228547110a21ec13082d1087a0ea403482cd058221b44858acf02e203141c880a080e701cc34180a5001e015467b8ce3060a2b3434689231cb603846fc8d6f159e041455a86df01e2391457c8e45001e015467b8ce3060a2b34346892300962b5c6fc8d6f042a1a640758c5f06a20bfc0768197031605d2078c073014a016c56a83e707d20f7c34c8acb063e1424224848f121624cc06240738d3237e400780e11ade015467b8ce3060a2b343468923020a2ad436f8ad11c8e02947618e5b009631c407b8ae505f20c9c6fc8e0d0fea391c72d8ad70f1a03ac34f818b0d3a08f473181dd071a3b542ac80730e8213b4741854a814b012c036408780962b5c53d878d088613244e1826080db1a7c142869c8097012c34c405d87ca07da025c04b1d86017456a806d0a260d5423f805b159e2b2c04385cb0ba22d542b280a51c8a2b4474185671bf2003c0708d6f00aa33dc6388709020a2ad436f86930086351472d868315f2254c078805b15aa0174567806d1596021c2e585d116aa15940528e451cb6012c56886830ace3b0c7418df9001e03846b7805519ee31c43848105156a1b7c57c89530d2605f43f1896f0102144c1aa847f0a92030456a80510a260d542f781e1083606b40d781b3083e0bc403489ea81e333940788c5f025103c6672868305f21f8c4b7807b1cc6088462f80f106ed012e02d8ad500ba2b3c0368acb010e172c2e88b550aca02945688a61009503c6007805519ee35bc078404b8ab2017456a806d0a260d5423f805b159e2b2c04385cb0ba22d542b280a51c8a2b4474185530ace37e400780e11ade015467b8c710e12041455a86df0d26351476a87ab0a5a078472d868315f2317c2ae833b05f2105411080f308362b3c0d581af0182012c178808b006903ce67280f18cca342430581f5034e06941ba40a580a2144c021835507a6108c1e881f7074e10a43e083e307b60ebc1d8896b026a05ca043c05d00da03c2037c2f900dd01b634c806c80eb11442848525014901b60438ec31cb637e400780e11ade015467b8ce3060a2b343468923020a2ad436f805d076a2b5402d8acb18e203dc36781150ace15242e585d10aca154c741806d0d06041c07e84171c8a0e7c551895301e501b6228835515a20f4c21180b500da08e413e8074822b017419740f38fc6398c09e807a814b0bbc05283a6810f1a6456a8559010e396c6fc800f01c235bc02a8cf719c60c14566868d1246041455a86df00ba0ed402d8acb18e21a4c07b86cf01e6172c2e885650aa604543418417020e39140f28a611da9045602d80f30aa6159456a85d10b96152402e8acb08a214241aa8ad108460c7c292823905e60e9c1d7852d0ec6029424883350189041e2848acf06aa0f841f283e907be149411c8649074e)))) (q (q (ReplayFast.packedGroup 6 0x9618a86748027338c67b8c5f04a10016002802f065d00260198ac8800b00a4004869f114e14fc012802f006222ac44f8df919ee2b240198d2f067a178c1038e831c1a1a4c0d78d6f0d3231c44398ab500263834004889f1bf21a7c453853f004a06bc6b78031159200cc6978cf7067a1174017869918e221cc55a8a0d06ba1a4c45585e3040e3a0c341812318be3b5444d81430fea00ac3a8805d07be01ac72d8ce312661a342078d45020e0a8c08889f50c4e01e4002839909c61be41cb8186805700c467b8ac9006634bc19e80090d3e229c29f8025035e35bc44f869918e221cc1ae86831bf2383462f86931136050c3fa8ab5141a39142db840502463b542f18e83121e1a74132803b10ce3514551838714ae28944b78a830caa1bdc49e8ab90e8a02b437d8e5b0de9004e5688e470ea20f4c0e08e5b159a338c07b8c5f01d616dc1ff818b047a25bc32a8d45020e011c120802702ae053476a801280532b2c34c40278dea1bec1e684ed0a690096017845d1156227c03282eb159200cc0d182070b5a163435b87d3036221942958075005206d456880cd017e0ab40b48085013a2784127400993322b24019869912fe2b2c21280c1007a20fc17080630d322b2c01e82ed05b60b8441f8013018226644bf84250d3a1a7c5648033040e16b422e877d0056266434e869f0efa1a64565803d05c220fc060897f159200cc22e802f1526024c034898d130a2b44168879f0e3216443c38353102e0b2c40180d90f06052401b8027004a16041198105152e0022015c02b0346042c0528ac90346004c06082070b5a1174168879f0e32205c1658057021e0d0c25c852113e2240202bc84b02a20bc401c857d010a015c15640a58aaa098432e832110c61634568809108020ff4566870f014a0b2c480814f032e09dc48d840b1271029604881a3040e16b422e8ab70b2e0bc42ff80b11235018e22e82070b1a2b24085812d0a12225c0d982cb05862bfc2fa80cd05a60424566884b12da1c3c0db8787102e1d943b08ad114b61f4201ec99912fe109434c8acb1592018c01e85310a5614840598acd0e1e0294039825b118222c43cf85c50da61ccc10640a595921a645658063007a068c06082070b5a00ac06d8151087600c4564803303461a646388acb133225fc2128063007a14ac29080b301e2383469781130c4637e43fa8cf70d26338c62f8acd0d1a170406e8d6f04fe03ac060869f0d3a004c01580db109600e408585ad040e0754268800b067a21cc1b1877d1daa3a0c2be8057055a0b44065855504c214d44fa8863080e2a0c72384e70732090472d84a70caa02920a8c9010462054206dc5210a562b2410385ad021e27c413540b3818200cc0858207077a0b0c021879d0d42036c21e809309561a0403e406395921a6456580c1133225fc21282070b5a042c0d98178807b004c060899912fe109434c8acb1592081c2d6845d00c6266434e869f0efa004c060897f084a1a645658033040e2a4c049806915a21e7c38c8591007a057c17e85c502922b4c566403d83aa12c425c891b007a2214059841b159a151c30b86d31115018e085802b123617fc135402b818226644bf84250d322b2c34e869f1592057c03182c70352098438d85c5159a00ac021879c80c7056c0aa8ad10b2202443c3803912da018c08483bf107100c6564845d005e0b8c02a85ad040e16344cc815d0a5e00c434c897f15961094060801305d2246c20d884b03aa00fc1f6416995961a6205fc1690a5600bc22e80bf11562b2400782b9113e01940d1820f0b1a21940d88877010a1a1456781b58b0e18520d7c02f10322b3410780dd059e28bc56782e113ee10ea0b4c02f017e22ac3e940bf817e03741638ac90d322b2c10781af04c210ec4fb8168817f1a645658ac9017e0ae422e858d046a109409641b388ba14242c9412d93b604b20d8c45d005e0d6402b85570fa612a42be41af959e0b8456586988037007c00d8315005900ee0678207020d00ae56682c3040e012c0aa8a1b159a0ef421e851305861174017827704e209d4015805709fe0ab43e0852b0a42224401d402b84ea09c413b82c30b5a081c22e81a3005e15f411b802b08420a6208ec209040e2cac1028ad715920a9c29781af05d21a7434f877d019e15cc56885a11492108c027863d132211d408e41af95961a620d6c2e7129616843db41ab83b213b448841a9858e14fa0d3cad708e618ba0d2c9911235065e56682b308360b4c2bf884a831b14fc56b40cd84060332085c10b04b1044e566868d19ee338c34c8acb18e2317c3498112830f195455c814d8e8a02b2038cad11c8a1a0c038412d825a01340a6407d8bfe0b0c4b9807c830b08244ef41818032007c010807c82fb142c0a389cf0fd905d65658c710d2601da0b9cad1074e23920b8cac915aa1a345668187056e223a0b4cacd010a010c0b485d5103105a6094898b0d4105861008ace829b142424240dd95922b541b3814d159e168c4cc8acf0b5a0d6423382b9041e02fc2ea810703a2015c06e830f101e057c20d890102a308dc17840dd80ae10e438b830f084a106c06e414d95aa0d9c56682b1159d04d615c822c825326644bf40f3866603ca08ac0b3028a1222083cacf0b5a277a082c5310b85016e02d8ac081fb21cc1ae405580aa2b2207bc2f719ee) (q (ReplayFast.packedGroup 6 0x2641ac8315002e114424580cb02ee0372065c5d1057e0b2444880cb0c52034a065cc8501322b2456a8509062a005c1ac80dd15260dfc5648ad50ba20b2415f884f129e0f44722801718be0dcc34c80ca81bb2a4c33a40998d322b240048ad508a2163408a850901ba02642608a050236288c7228ad1112a2b2c20d812106de388206ec5d10b52037204cc12701322b242108ad50a12114457f858d15a21464459831f07a604fc1fe83bb087a05bc08140999592049c210800915aa11442c681150a122bfc04c8e450e1a22cc08c813f12da24141d381b3081a2c1204ccac905920afc4a781270262045c04c8ac9024a1a64090409995922b54284845b057e0b244a781270262045c2108aff109625b401f82ad036624c456482b91ade002469782c319c60c14181834910e62ad472d836915aa1634073822f1d863a0c5498df90dbe2be44a980091a5e3a0c56780ff0b5a026417c826700ee12840bc4131959204940048ad508a2163408a8509112a281408c86990241049e56482bf0592253c3ec8ad50a1222542288a0514462b44722800915922b54228858d022a1a64565841b0236048656482b91ade002469782c319c60c141818c7110e62ad41b48ad5159a3b0c7418c5f052a07bc6fc86e505f200ac4a980cb000e03ac110803b00ee04464b7809481973b0c7418ac9057235bc0048d2f0586338c182830318e221cc55a836903de1b946fc82f90056254c70687f5154614cc4b7803b012b3b0c33d86a5012a047a05bcac9010a009411a40a7840e2b3a044c591118901ee103818080ef1a0c56240759cb6060a032c147058626dc145402b8d060c02013c0c1109500962128678803306e456440058d3216b46388ad5000a06646b7819b18be1e9434e87150ac237e400c85f9004a1a0c0b98d2f0b9a0c0c564869300ee03f44398ab51cb603fc23e8e0d0fea351450682070bc63a0c0158cf70a9a1a3451284cd0fc625bc31889df13ea2a0c25f803b0b1a16bc389811f028e136c23640258ac22b5456481a30336142405b85d1014e009c0278159018e11ac21e8024804f2b5456481a3014e220c2b0869d0f4a1c5403287a500ea06646b781731a5e33dc19e87a5059e04c44398ab501fa1a341098ac90bf23a0c70686931cb61a0c2b0819f1bf20abc62f8a0d024e25ec5678d4501fe31c40e785e3064611f42668141031239144b786310b5a277c2d7811f08da03440ab8ce30222009a03acacb024e0a1a032ca4310f20abc16886f104be10f40da854f10021f52015c2071202057200cc2071592006401082d304ea026c49989570c4a16b45488aa10c020224133883f02be1254521826902420cb40f888cf0b8e232411a400582e634bc63885cd06062b5456481a3040e178c0cd86931d06383476184510b1a317c439802b126209d442380cb013624cc67180e51ade2ad407e86231cb6158423e8df907de16b44a987f51a8a022441f82ed00ea19fc67b83df051e290c346870f0ab21f8c185800500c900ae0cd8ad50ac205cc2c6820708a204544fa8e0d159237e428f87230d06317c7618c710d263a0c72d81ad0846391457c8953035e05cc69785cd060621cc70685d51ade2ad45068adf0fc625bc03d8e6315461fd409e802b03dd06be05b85ac835b114406085090216164a0d4c20703460ba422a875f110d066e565869883332b3c2ea8108832305fc0c84197910a220c4f941899cb61f8a075ccf701d5039662f8ce3159235bc0b98d2f12d2039434c40bd95920b0c0088189017a1b0c1c141918a262b2402184f9115610f4060812913161e720c3c96f0c6204b20b9c04b0ac203040b94183882e10b434183ce82f325bc096417382e6012c44f8190825b3b0c76a8559025905ce4228ad082e3391c72d841881ff2b3c6a280fe82d31f5c4b48ac11ade05c4345415b840e073201bc037159504ee56682c302761d72050cacd014224520aac27105b104b63a08505023d005e008801702e501b6004806c823f04b408f842e807b235c01e413982722b3a0a8c33715a9053e33e8ac8822b0454564410b82162b220a6c0710dd104de052862a801f003c1468ad6826706640c540e38336062a065c00f1365015602a81370266032c2d080e282872b4418c81ac81e734bc079413d99ee226c0a1412d825a0d1a029c0530f09003e0078ac88097012c564412d8c32001425b405780ae2b5a018c03115ad048e0d48ad680d301a456b406f800a01ba055c0ab15ad047e002843480f7001403d4109800a074206fc0df15ad04161af8ad681ef00144ca40ef800a0c5a071c55b15ad0376002854081b7001419240d9883a2b5a066c0ef15ad032608f8ad6817f1fac56b40b994922b5a05bc005017102ce0028978816319b456b40ad800a15e2052c9c515ad024e54b8ad681071e8456b407d94e62b5a03cc9c315ad01d600284ae80e3271c56b406b8f3e2b5a032cad10d0639147068ad7159631c457281cf031604f47318669086a0d1c08384b710ce11b454180710cf5018e3e0884280af202c0e28005800a2b52023ce630d0624f201ec2ad01060e9201dce5b0d062a7a01bc8d701c500ce03f8a45055900a65668183005100165678004806320f423c402f840e0ecc1d6807c805701542c6820708a22b24161850b0192051c1448b0680532b2456682c3016d) (ReplayFast.packedGroup 6 0x141c940c7800a0532061c00503b902e600280ce816f001409b40b5800a150a059c005099102c6002862e815b001417d8ad6814f001406c400f800a003a052c0050199027e002863e813700140644097800a033a049c005017102360028a4681070014344407d800a02c203dc00501862b5a03cc005075501ce002818c80df0014052406b800a1cea02ec0050125016e0028082808f001403e4045800a01e2019c005088500be0028974802f0014264400980d600160028acb0d3100160028ad515920024566813b0a260b0c021817f005e06f40e584f716aa2122004c047008a391456a800515922ba400b8007133238343418d6f00e637e428f8e5b00b600cc0048d2f1d062b3c10382e908ba194c083892502ba16b4671809f013606ac0cb830512921c8c181895515f2131c14f8ab500de01ec76a404795aa00145648acf009e0d64063846a808b2b540028ac9008a0d640278acf064611aa022cad5159201cc00280a70846011402385d100ba2b241918ace80bb2b3c0d440478b222b54002804f01660c8c567404595aa2b2400280a70122013c1d3804715aa00140398ac9009e0e9c168801700ba0b2c47c8ad5000e1c3c019804510d21cfc39e881d04c1011e0048a44802f2b2456a8005009e2b4400b8acf064611aa002c005159100e65688e4505f201da01bce5b012d00160028698805f2b5445580b7087900160028ad51ade17540848ace800b00e40398df900b60014566868d001233dc67185e5122e34bc19e8873156a1b3c1dc851f0dbe028c741804719ee31c462f8005159a338c34680090bca01cc6fc805b122e34bc19e8873156a1b3c1dc851f0dbe028c34186931d062b3c2f1818912de19546a280370012178c3468c710d2601cc6fc8d2f1a8a0e5401985f90d063a0c08480f7015a16bc08f846d02ae1bec0178e451cb61bd2023ced500ee25bc32a8063159e081c56a845d00e637e402d8e830076088472280db005e1d4201ccad115aa02d4567845d01b600bc3a84037872a0e6a017c07315aa14240d184230a4a00dc1d34005801201cc3cc8e4500b637e46978cf7067a31c44398ab505f2147c36f8ad10d060c0401c80d1159e00bc70685e30c1601fc62f8693039e001401985f900b601cc6fc87f519ca00246978cf7067a21cc55a82f90d063a0c72d807712de19546a281390a9a011c51285af011a032a068c03909da0024039879915a2391402d8df91a5e33dc19e8873156a0be428f86df0d060c047418ed501a200bc56740d19c1a1fd4551823d12de195401d806280732b3c56a851308ba0024161858d028e00e40ad40cb823e1bd40b6846c800b002403987991c8a016c6fc8d2f19ee0cf44398ab505f2147c36f8ad10d060c047418221047a25bc32a802f1d0600ec03180051da9028e0ef81708133195403140899a5e2b3c6a285e302d1016e02d8d6f0d3200246978ac918be05d407f407f8a222b2202dcacf15aa175434c8c711596002456482b119c60bdc6978acf1a8a178c09a87d700b501ce0398a9315a21e6404c4073816a01fc03985ad159d01fe34c8aca80e72b344cc889f00661c3c56a845d12fe22fc065889f13322a4c5688ad50012164407780c1159225fc21283d307a21a7434f840900660b2c10580e9011201fc1e583790c360ab41fe82d1014604ac03988a1105d032e0f386d313a604ba05ac207159d0286566870f05aa240c1f5841b008a035a017cad50a260d54004858d08a20344017852d01ee054407c80dc81331a645654097894e06543f1406395721d1428a811e80c3245c5498df880730c6c2618490802300443e080630aee20a43b486370ead00de2e880090b1a084409f85f50c2a13c44e44033801200cc5668ad508a22b2406880a0806700cc568803915aa00dc0038005159d00f611e8110806f00e40198ad10d3201ec564803315a201845498df90a3e35bc0048d2f19ee0cf43468ad50d06396c7228ec31d062b2c6388693006e21cc55a803d05f22be403b895312de025401d82210a22073a03dc005159d018601c8ad5110626640198ad10baa0e2c31286cd12a21c3c24a8804807300cc568803915aa001c297815908ba26640ce8df9012e06440048d2f0d2e0c0c6b78e0d15a21a0c72d8e451d863a0c43980fd156a2be45068953025a25bc3f182f915be0a4c07240399cb600cc56886831d063b0c7228ad5007217540048d2f19ee0cf434b894d1ade0da44398ab5007a2be44a9812d12de1f8c5648c5f00c200cc2b08ad080c337e417c80ed0d3225ea01ec6df152637e201cc109159d00de0198ad1000e00246b78c5f027900ce56a8451116604fc18f85090916163405a8ac90846024404c803300220d6c01c83890d32059401b403395aa1144459813f063e1424245858d016a2b24211809101320e9c03081670066005401e819a80672b242118ad508a222cc09f83a700660c7c2c680b50a120ab421e8ad508a20264004858d15922a4c186807b159d00ce564851915921a6400480cb0122026456583d107a600ca065cac90d322b2c04880990422032c03f83a681971464564409981320d2a056ce83007502660608ad50a1211442c6809906b20c5406580ad09261f4a065cad50a12114404c83150916163406580ef0d721262065c09915aa14242288315091613045648ad50a12))) (q (q (ReplayFast.packedGroup 6 0x3c43468acb0d26004c6a2800f002e1fec1048ad519ee338c572868b0882140427783c7071e1b9472d8e4700462b2434c80190042178c003800500da34bc63880f10d1a2b2c34980131a8a3b5400b87fb0012016c67b8ce315ca1a2c220850109de0f1c1c786e51cb6391c0a48029057235bc512844500b205c462f8341026600dc731802d038617a4039807b00f900b67238df9072a1bd42d98e8302c60262014cac915a2024406082f08047134c12689cb02f60ae4164827913ea35bc512844500b201d401184490006054c36d83eb0ec212e44ec815f0d65008e3f18c5f159231c4572868b144a2b2c3498341004604cc73140239daa1ddc32a80631d0624f200bcac91daa003c0038cf70d3231c4220850109de0064346802119c62b941e3800500da03c41c785e315961a4c00986e51a8a34bc72d8ad10122391c0698023040235bc075801718be1114016834100b22be43f181331cc600a2011cac9000a034c007800719ee1a6463884410a0213bc00c868d0042338c57283c700da03c41c785e315961a4c00986e51a8a34bc72d8ad10b3a024472380231286317c4fa85db088a016403a87ff1ade0d0409984a71cc600b401440239592001476a80230bc6008400c869915a2391c060801705722b24048869f0d3a01e405989e30fb6108c1b6402d9592209c40f805d1cde39c400180a9082628b421180a080533b543bb865500c63a0c49e402395920064002806d0bc6008434c8ad10b3a02447238959002e0ae40b084d2802f2b240038cf718e2110428084ef0d1a338c57283c700da03c41c78acb0d26004c3728d451a5e396c3878d6f01d6317c222869f0d3a0d0402c8e8300f2028c09980370166398c4b789e313d219540ff89ab0bce24f4031400f9592001c67b869918e2110428084ef00321a340108ce315ca0f1c002806d01e20e3c2f18acb0d26004c3728d451a5e1c3c568859d0122391c56a814504e623744ac82490412080415f82c90892032c0698d6f01d6205c34f869d1daa267c02e8c5f088a20c47418079125a063c1a08059016638340a5852b0146011c13680e2800b2b442ce800515aa112402640059592001c67b869918e2110428084ef00321a340108ce315ca0f1c1ea838f1a8a178c565869315a216740488e4715aa317c1b886e5000a2b2434c801915a2167456a8173001e030441f89ef029d00162ed844500b205c400b8023018e001400380190e1e266405684950506029200bc423002e2b2434985db1a5e0dc40c58133038e0d040748d6e802f08f400b402395921a645658693000e0064346802119c6317c6388cf70bb634bc1b88ec30bc6396c568859d0122391c41f8023000a3a0c4a980291592001434c8acb15a2167404884230c4a029c303841b128e0302014c18b0846189411e8e630c0e25bc20d891d1ade052c033809480472b2434c8c71000e33dc56586930042338c00c868d18be0dc472380230d322b442ce8ad501822b2441f8ad113de053a011c18b047a3a0c0c3402195922b4416186991596024426b4019959e2b2456a8ad1159a03342248699028e2b2c2ce809100ca05cc0288019011a00cc022826080332b2456682c3012218440be863d04aa09d42ff8029010d005e7418186800f2b3c0038acb0d31001e56480070046057456a852f002e2b442118091009e0ba4004820913320084130800110f6006400e80e5133e06944b140239592005c568842301220ba4003800900b6082451780050d3e02ac05885eb014e1684190848107fa1894047841305660086564801715a20244485401781822b2400b800715aa013c004805b0042001c0048ad5003a036413040218032042c2128a2f02510066564815d05d2082448883b7030a027402a82ac802f001c004800104c1001e5648ad5002e030434c869f0d3a2b2c0278007040a18f44c8801915922b5434c8acb009e001c31e80c101220c4c485811d042e0894070401995a202e400d8509062a106c00c822905e100661128227090d001e564800702ba1a6456582e915aa030400b844904d6190c13b85ff083607b4085804900321094080812903420b8a00fce450b6e00ac01c8186800f005c4cf88cb0b62169c2d080830a8a115c026801f15922b542a285090042267c0418457119616842d88007002e030434c838515960afc16482e9126626740b58433004610dc42a833901ea0cc200fc2b303da0066564803f018217dc4258891057e07ac0aa400780322b2456a800715a200b400f815d01821a6434f869d00a62b2c17480c30126117c31e860281272b542a288cb0b42053a016cac915aa001c5688091002e030434c890b01f5008606380b704c1005e56a852f02ba00740658ac90a8a246c00b84570846032456840179592246c21884570192005c2d0809307fa059c09584b2803b008400e831b0059029634f869d014903b6564863d0c3e021422982ac81d32b2415c80c10402060454240e39c8e038c552823d01aa139c04c40e78d3e0292047cad1011e26d2002c005088d015e0028056817f001405f4031800a00c202ac00500a90396002814280e300140384069800a01a206fc00502450376002856881b700140d340d9800a0b1c56b40ab800a02aa06bc00505cd034e00282a681a300140ed40cf800a037a066c0050209032e002856a8193) (ReplayFast.packedGroup 5 0x2c56a80050012003c1de800d0d3a1a7c6fc851f000e33dc00180af1a5e1824199833d10e6269412286df0f323a0c05c801b04ba007a009cacb0d310036564800f001a004c20d80430d3a009c212801505a228bc26a40159592003c56a850b000600240028799001a004c00a8df90a3e34bc0038cf7067a02bc439808b03ea0ccc0c986df0566002c741843d017a0ab418a80410112007a00acac9001a004c005800f00062b540178acf077a10f405e82ad00020c54501884d0d3e274405a40139592002c007800315aa007418d802f159e0ef421e8a03109a1a7c4e8886301690036564800f00862b54224800305861a7c34e88ed070a0314159822b01be025a005c00f00062b5400282cf0d322b2c34f800b01be025a005cac9010a11240a382c30a160c240058ac901762bba005c015001a03b4567400995920014697800719ee0cf40018ad5001e02bc439814705863a0c0058acf0bc61e6c7228d450fae09141c78009000202fc45387a50d3237e47618acb00fe010c36f808905f200ac4a98013010a009426a4013959237e4722814705863a0c3e081bb0d1a015c6b781cf044208f44b7803b01290026009809f00120982009c07100de0982007c69d00061a7c00780df012d003e564800719ee0014697800b067a338c1828acd0d1a248c439865901e60e3c08986e50d322b2c3498c7118be3a0c761801300ae35bc0758acf1a8a11142f18341001e028c4a980170032004c34e869f0006031c06d892b01490066722813301aa00f200bcac9000a001c566870f0006015c56785e30d3a1a7c03580d11a8a35bc34c8acb0d2631c462f868d19c634bc67b814b072a37e45218031013602040ce86f1132e237c53240139592001c67b80051a5e002c19e8ce3060a2b34346892310e61964079838f02261b9434c8acb0d2631c462f801311a22b3a009c003088a018400780a300ee3a0c0c3400f806a1332002c0031526012a001cacf0032001400180cf0196037402d89e701cd000e001899f002e0014004805b0d3e098403c855513ce035a001cac9002e002456a8449001e001434c8acb15a21674001841b021a043c18e84c3084621640958411097614ac49c806910120b242f084eb1101000e56480170012016c1048ed5001e001c00c868d000a01b46978cf70d3231c40108ce315ca351434584410a0213bc1e380f1071e178c565869300261b9472d8ad11c8e1fec011847b09a605ec15c89f51ade2894222805900ea317c1a08133006e398c014800307d627344f2869f0aa900a63bb865500c63a0c49e402395922b44048859d0d32006401085e3000e00140368d2f18e2)) (q (ReplayFast.packedGroup 1 0x40038cf700fe1a62000c013159e001c67b80af000a00340048ac900162b54002800f077a10f434f80c100e6200400080ed0022017a004c0891592) (ReplayFast.packedGroup 0 0x30ac2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000400088480000840800018000000000000a0044020000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000400088480000840800018000000000000a0044020000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000400088480000840800018000000000000a0044020000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 86, 90, 101, 103, 155, 156, 175, 182, 187, 207, 210, 215, 219, 234, 250] 0x4000400088480000840800018000000000000a0044020000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 77 ≠ false
    have hv : Q7.OrbitH7.ext p d 77 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j15.mp hpred)
  · change Q7.OrbitH7.ext p d 93 ≠ false
    have hv : Q7.OrbitH7.ext p d 93 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j12.mp hpred)

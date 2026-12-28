import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de37c6784f)) (.fork (leaf 0xee1cc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e2b45588b) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1b22844c889) (leaf 0x11562326a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x17e2ec578ab)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1ee3646b857)) (.fork (leaf 0x13e2444788b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xc758730c)) (leaf 0x1ce33c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x20220430841) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1da39462865)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11b806)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f636c6989b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xda1ac2684b)) (.fork (leaf 0x1722dc5a839) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1de33c5786f)) (.fork (leaf 0x15a2a4528a3) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xd65a5348)) (leaf 0x1a23346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 10 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e2344678c9)) (.fork (leaf 0x1f61ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x2023e47a8b9)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ce39471863)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1d239c728e3)) (leaf 0x17e2ec4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1c23646a859)) (.fork (leaf 0x1a224447889) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xea1941a825)) (.fork (leaf 0x17e2dc59837) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1822844e899) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe21b435865) (leaf 0xcf597242)) (leaf 0x19e3346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1ba3646a895)) (.fork (leaf 0x15623c45883) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x7506a)) (.fork (leaf 0x1822c456891) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d239c638a7)) (.fork (leaf 0x17e2844f897) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xc05792f0)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x110619268))) (.fork (.fork (leaf 0xc214427811) (leaf 0x17e2bc4f88f)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdcdb2362)) (leaf 0x1de344678cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 8 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a869) (leaf 0x128820))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17a2b4558a5) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846f8a1)) (.fork (leaf 0x1b62744d893) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1ee39c6b8c7)) (leaf 0x1822fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1f23646b8d5)) (.fork (leaf 0x13e23c4580f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xee15c1b817)) (.fork (leaf 0x1ea2d459835) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c72869)) (.fork (leaf 0x14227c4e821) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xcb58f240)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1e635c698c3)) (.fork (leaf 0x15224444809) (leaf 0x12c828))) (.fork (.fork (leaf 0xc611421803) (leaf 0x85)) (.fork (leaf 0x1622bc56831) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe619431823) (leaf 0xbc5712e0)) (leaf 0x1c632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x16a2744c895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf61cc35863)) (.fork (leaf 0x1f22e45b839) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12581a)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [91, 124, 28] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e234466891)) (.fork (leaf 0x2022043f87d) (leaf 0xeadce252))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2c45788f) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ca38c628a5)) (.fork (leaf 0x17a2744d895) (leaf 0x139842))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb355f2bc)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f637c6e8db)) (.fork (leaf 0x12e25449883) (leaf 0x107607262))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xea1cc1a833)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1da3345686d)) (.fork (leaf 0x14e29451883) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xd2d9e33a)) (leaf 0x1da344668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x19a2744688b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ce38c63867)) (.fork (leaf 0x1be2fc4f897) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xc3d802fe)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x10f1dd)) (.fork (leaf 0x13225c4a889) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ba36c4e89b)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1722a452889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xea1cc32835) (leaf 0xdfdb824c)) (leaf 0x1a233c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 7 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 5 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1762bc558a3) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c6789f)) (.fork (leaf 0x17627c4e89b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1ba354668c5)) (leaf 0x1822fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ee35c4b857)) (.fork (leaf 0x19e27c4888f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1e62ec59893) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x14227c4e899) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x120890)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e635469893)) (.fork (leaf 0x14624c41803) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc568a9) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13a2544681d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xb956b236)) (leaf 0x19631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16a2744a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8a9) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14167b284))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xd85a9248)) (leaf 0x1da3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 2 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 84, 124] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1a233c48851)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1298a2))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xb155b2b4)) (leaf 0x1fe2fc5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1f23646a859)) (.fork (leaf 0x16228448889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e29c4b837) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xd159b244)) (leaf 0x1b633c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3746a895)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x2402803004003004)) (.fork (leaf 0x1e22c456831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1de39c71867)) (.fork (leaf 0x1be2844f81f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11e88c)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ae27c4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x17e2dc4f897)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1622a453889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12689c)) (leaf 0x1de37c688cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 0 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 9 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1e2344678cd)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b62744d81b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ba36c6a8d3)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1f23646b8c9)) (.fork (leaf 0x19e27c4780f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1722dc59897) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1822844f891) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xcd593242)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1922a444809) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x5702e)) (.fork (leaf 0x1e22c457891) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1de3a473867)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x11d80a)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2744a815) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x2023fc4087f)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f63cc59873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1e61dc39863) (leaf 0xdbdb035e)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 91 [92, 89, 75] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 8 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 121] (by decide)),(prev h 12 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ae354698c3)) (.fork (leaf 0x2022043c871) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1422744a88d) (leaf 0x12263d272))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xb5563234)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1be36c698cb)) (.fork (leaf 0x16625c49883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x20230440841)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1662ac51883) (leaf 0x141852))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xd4da2246)) (leaf 0x1ba3346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2b44888d) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x12222408809)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x11f88e)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x1422644a889) (leaf 0x11462126a))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x17e2dc578a7)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1d22e454889) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0xe0dba24c)) (leaf 0x1de33c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 1 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 10 4 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de33c4784f)) (.fork (leaf 0xee1cc2b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x13e2744d893) (leaf 0x13683c))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ee3cc5b8b3)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee37c6b857)) (.fork (leaf 0x19e2444788b) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1e62dc59893) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x107169) (leaf 0xc8589310)) (leaf 0x1101c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1b635469853)) (.fork (leaf 0x14622c41803) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ca31452865)) (.fork (leaf 0x1ba2f45089d) (leaf 0x125643274))) (.fork (.fork (leaf 0xce19431843) (leaf 0xb8569236)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1a233c2884f)) (.fork (leaf 0x1822e45b899) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x2023c4688b1)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1de1bc3582f) (leaf 0x124898)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 6 7 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 2 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 23, 119] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c234467891)) (.fork (leaf 0x104a07) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023e46c8b9)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1e6394718a3)) (.fork (leaf 0x17627c4d81b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1ee3cc738e3)) (leaf 0x1fe2fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0x16224446889) (leaf 0x1318b2))) (.fork (.fork (leaf 0xda17426845) (leaf 0xde19c17827)) (.fork (leaf 0x16e2cc53837) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x140850))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x122894)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ea3646a895)) (.fork (leaf 0x15626c45883) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x2102202402803004)) (.fork (leaf 0x1e22c456891) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239c53867)) (.fork (leaf 0x1be2844f88f) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xc157b2f4)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1de33c5788f)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x146685508))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdd5b3364)) (leaf 0x1be344678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 91 [89, 83, 27] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a233c668c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1da2b45588d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846e8a1)) (.fork (leaf 0x1b62744d88b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1ba36c668cb)) (leaf 0x17e2ec5b8af)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1c22844f899) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x121812)) (leaf 0x1b234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1e636c698c3)) (.fork (leaf 0x15226444809) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x87)) (.fork (leaf 0x1e22c4578a9) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c718a7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10de14426))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x2023e440879)) (.fork (leaf 0x17e2f45d83b) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f63cc718b3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0xdb5af24a)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 93 [94, 95, 29] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 121 [125, 113, 89] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(inc h 12 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1a233448851)) (.fork (leaf 0x2022043f861) (leaf 0x12a824))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xb4561234)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1ba36c6589b)) (.fork (leaf 0x16625449883) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf61cc1d833)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x123896)) (leaf 0x1a23346584d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15a2744888d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14620c11803)) (.fork (leaf 0x1762d459893) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x17e27c4781f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0xc4d82302)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1722644b889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x1f636c5d89b)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1722c454889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf21d432835) (leaf 0xe05b924c)) (leaf 0x19e32c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 1 2 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 5 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x17a2c4568ab) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1be33c4f85f)) (.fork (leaf 0x13e2744d81b) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x1ea3946a8c5)) (leaf 0x1822fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbe15c0f817)) (.fork (leaf 0x1171b3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1d239c728c9)) (.fork (leaf 0x1822844f89d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xca58d240)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x18628c41803) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023f460881)) (.fork (leaf 0x1622bc56891) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x1ba2744a81d) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd619431823) (leaf 0xba56d236)) (leaf 0x1c631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xea1cc32863)) (.fork (leaf 0x1f22e45b899) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x1f63d479873)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0xd95ab248)) (leaf 0x1a23344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(bitC h 24 1 5 (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 7 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 2 7 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [91, 76, 124] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 11 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1c234466891)) (.fork (leaf 0x1021fc3783f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1622bc5388f) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1422744d895) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xb255d2b8)) (leaf 0x1fe2fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1a22c448889) (leaf 0x106605262))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1da3945686d)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xd1d9c336)) (leaf 0x3943a8670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19a2444688b) (leaf 0x12e82c))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16e2d4598a3) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1ee39c71867)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xc357f23c)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ee35c5b897)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1d22a453889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xf21d439835) (leaf 0xdf5b724c)) (leaf 0x1de3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 0 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 9 5 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 5 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 13 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1a233c66851)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023e47a8e9)) (.fork (leaf 0x17a2b45288d) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b627c4d893) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x1be36c6b8d3)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x14224447889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1422741081d)) (.fork (leaf 0x1722dc4b837) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x1d239454869)) (.fork (leaf 0x14227c48821) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xce595242)) (leaf 0x19e334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1aa34c62895)) (.fork (leaf 0x13623445883) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xca13424845) (leaf 0x6704e)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x14227c4d897) (leaf 0x13c848))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xbf57723a)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16e2644b893) (leaf 0x1348b8))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1ba3344e88d)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1e638c59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0xdc5b1360)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 8 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ae35469893)) (.fork (leaf 0x2022043c841) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d239452865)) (.fork (leaf 0x1ba2844e895) (leaf 0x12363f272))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xb6565234)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f637c6d8cb)) (.fork (leaf 0x16626c49883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbe15c27847)) (.fork (leaf 0x1722dc5a899) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1de39c6786f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xd5da4246)) (leaf 0x1ba344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1b235c63857)) (.fork (leaf 0x15a2744680d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x15222414809)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xc6d8623e)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1b22644a889) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x1ee39c5b8a7)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x15e2b4558a3) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x12781e)) (leaf 0x1de33c6384f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 1 6 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [111, 101, 125] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 10 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be33c4784f)) (.fork (leaf 0xee1cc33837) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x15e2b45582b) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22e44c889) (leaf 0x115623444))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x1722dc5a8b3)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1be35c63857)) (.fork (leaf 0x15e2444788b) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x13a2340e80d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xc7d8830e)) (leaf 0x38c358670c818e30843046))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1b635469893)) (.fork (leaf 0x12622c41803) (leaf 0x12b826))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea394628a5)) (.fork (leaf 0x1422744681d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xb7d68236)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f636c6589b)) (.fork (leaf 0x13a2644a893) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xde1ac2784b)) (.fork (leaf 0x1822e45b8a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1de1bc3584f) (leaf 0x124818)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(prev h 6 6 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 2 2 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 119] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1a233c64851)) (.fork (leaf 0x1f61ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x2023e4748d9)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x138840))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc728e3)) (leaf 0x17e2dc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f23646a8c9)) (.fork (leaf 0x14224446889) (leaf 0x131832))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x7e0dc17827)) (.fork (leaf 0x16e2cc53897) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c22844e899) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x122814)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1b235462895)) (.fork (leaf 0x19623c45883) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x79072)) (.fork (leaf 0x1822c456831) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1d239c63867)) (.fork (leaf 0x17e2844f88f) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xc0d7a2f2)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x110619430))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1be33c4f88f)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x146685286))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b324a)) (leaf 0x1a233c6584f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e43a859) (leaf 0x1288a0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2f4568ab) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x2023846e8d1)) (.fork (leaf 0x1762744d88b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1a233c668cb)) (leaf 0x1822fc5789f)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ea2d44a835) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1822844f899) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xcbd9031e)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e635c69893)) (.fork (leaf 0x19224444809) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x7)) (.fork (leaf 0x1822c4578a9) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x128649276))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xbcd722e2)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14266))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1ca2b452825) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x12589a)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [85, 94, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 7 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e234466851)) (.fork (leaf 0x2022043f879) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x15e2ac5388f) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1ba2744d895) (leaf 0x1398c2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11a804)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x1f63746d8cb)) (.fork (leaf 0x13625449883) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16629451883) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x123816)) (leaf 0x1a23346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x19a2b44688b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x109147) (leaf 0x12620c09803)) (.fork (leaf 0x1762d4598a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ce38c53867)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0xc4581300)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1422644b889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x1be36c4f89b)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1d22a452889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0xdfdb836e)) (leaf 0x19e32c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 5 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 13] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 5 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x1da394668c5)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2bc4888f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x3643c85d0b416628849032) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1f23a4738e5)) (.fork (leaf 0x14227c4e891) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf61b435863) (leaf 0xc9d8c240)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1b635c698c3)) (.fork (leaf 0x18624c41803) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c4578ad) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x17a2744a81d) (leaf 0x126645274))) (.fork (.fork (leaf 0xd619431843) (leaf 0xb9d6c236)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xda1ac32863)) (.fork (leaf 0x1722dc54839) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1f63d4798b3)) (.fork (leaf 0x16a2b4548a5) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xd8daa248)) (leaf 0x1da3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 89 [90, 93, 81, 73, 121, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 7 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 92 [91, 84, 28] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 11 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3b83f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1e639c718a3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xb1d5c2b6)) (leaf 0x17e2dc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b23544c859)) (.fork (leaf 0x1a228448889) (leaf 0x105e04406))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf61ac1d82b)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x1da3946686d)) (.fork (leaf 0x14227448821) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xd1d9c244)) (leaf 0x1b633c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1ea35462895)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ee39c718c7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xc2d7e23c)) (leaf 0x1ca35462845)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ba3546685d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1be35c4f897)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1722a453889) (leaf 0x148689288))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdedb624c)) (leaf 0x1be3446788f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 0 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 9 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 106 [98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 3 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x1a233c66891)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1da2f4588ad) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1e639c728e3)) (.fork (leaf 0x17627c4d893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ea3cc6a8d3)) (leaf 0x17e2ec5789f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1f23646b899)) (.fork (leaf 0x12223c46889) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xda14426845) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1722dc59837) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1d239464869)) (.fork (leaf 0x1c22844f891) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xcdd94242)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e23445883) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xca13422843) (leaf 0x6604c)) (.fork (leaf 0x1822c4568a9) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11d88a)) (leaf 0x1ca324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x13e2644b893) (leaf 0x134838))) (.fork (.fork (leaf 0xc214427849) (leaf 0x17a2b44e88d)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1e638c69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x145683286))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0xdc5b124a)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 4 (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 8 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(inc h 12 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x2022043c861) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x3f43f87e0fb1e43a85d07a)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394628a5)) (.fork (leaf 0x17a2844e895) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xb5d64234)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xda19426845)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x1de39c678af)) (.fork (leaf 0x1c62ac51883) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xd55a3246)) (leaf 0x19a32c4684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1be3646b857)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1322240c809)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xc658523e)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1722644a889) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1de39c578a7)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xf21dc39857) (leaf 0xe0dba372)) (leaf 0x19e32c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(low h 125 [126, 127, 121, 117, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 1 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 10 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 6 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762b45588b) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be36c4f85f)) (.fork (leaf 0x13e2744d88b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x1f63cc5d8b3)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ae31c4b857)) (.fork (leaf 0x15e27c4888f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xde13c1780f)) (.fork (leaf 0x1e62ec598a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13466127c))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x120810)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e6354698c3)) (.fork (leaf 0x18622c41803) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1ba2844e81d) (leaf 0x125643484))) (.fork (.fork (leaf 0xce19431823) (leaf 0xb8d6a236)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1aa2644a893) (leaf 0x133836))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822e45b839) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x142854))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xd7da8248)) (leaf 0x1ba3446684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 2 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 92 [91, 96, 28] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 11 3 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e234467891)) (.fork (leaf 0x1021f43a86d) (leaf 0x129822))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e639471863)) (.fork (leaf 0x1b627c4d81b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0xb0d5a2b2)) (leaf 0x17e2dc5783f)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a899)) (.fork (leaf 0x1a224446889) (leaf 0x105603262))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1822844e891) (leaf 0x1408d0))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xd0d9a244)) (leaf 0x1b633c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ba35462895)) (.fork (leaf 0x1962ac45883) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x610a212422843084)) (.fork (leaf 0x1622b448831) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1de39c718a7)) (.fork (leaf 0x1be2fc5089f) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x11e80c)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x16e27c4b893) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1ba3544e895)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x15229c52889) (leaf 0x144858))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12681c)) (leaf 0x1a233c6388f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1c2344678cd)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x17a2c4568a5) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1378be))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1be36c678cb)) (leaf 0x17e2ec5b89f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1c23646b899)) (.fork (leaf 0x15e27c4780f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1722dc598a7) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14227c4c821) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x121892)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1e636c69893)) (.fork (leaf 0x19226444809) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x4e01c)) (.fork (leaf 0x1822c457891) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1de3a4738c7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xbdd742e6)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1c23746d89d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2ec5983b) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f63cc71873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1e61d439853) (leaf 0xdbdb024a)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 93 [94, 89, 29] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(inc h 12 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x2022043f841) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1da3a472865)) (.fork (leaf 0x17a2744d81d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb4d62234)) (leaf 0x2023045e8b1)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0x1f63746d89b)) (.fork (leaf 0x1a625449883) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1722dc1c837)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15629c51883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xd45a1246)) (leaf 0x1da334658c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19a2744888d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa212423809) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee39c63867)) (.fork (leaf 0x1be27c4781f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x11f80e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1b22644b889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x1da394568a5)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1d22c454889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0xe05b9370)) (leaf 0x1de33c6588f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 1 3 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 10 3 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43b839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1da2c4568ab) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x2023846f8d1)) (.fork (leaf 0x1762744d893) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0x1de39c678c7)) (leaf 0x1822fc5b8af)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x130830))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x13e25c0f817)) (.fork (leaf 0x1722d459835) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1c22844f89d) (leaf 0x13f84e))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xcad8e240)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b635c69893)) (.fork (leaf 0x13224444809) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xa611421803) (leaf 0x5)) (.fork (leaf 0x1e22c4578ad) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13b846))) (.fork (.fork (leaf 0xe619431843) (leaf 0xbbd702de)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xde1ac33863)) (.fork (leaf 0x1722dc4c839) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f63dc79873)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14267d284))) (.fork (.fork (leaf 0x108a0f) (leaf 0xd9dac248)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 112 [111, 104, 128] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 7 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 92 [91, 76, 28] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1c234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1de2fc588af) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1da394718c5)) (.fork (leaf 0x13a26c4a88d) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb2d5e2ba)) (leaf 0x17e2bc4f83f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d8cb)) (.fork (leaf 0x340580a012223846010) (leaf 0x106e06262))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1101a1) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xd259d338)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x15a2744688b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2d459893) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13e25c4781f) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xc357f2fc)) (leaf 0x1ae324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x16e27c4b817) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x14227c4e89b)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1622a452889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xfa1d439835) (leaf 0xdf5b736c)) (leaf 0x1de3446784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 0 6 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 5 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1c2344678c9)) (.fork (leaf 0xf61cc3583b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ce394718a3)) (.fork (leaf 0x17627c4d88b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1f63cc6d8d3)) (leaf 0x1fe2fc5d89f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646a899)) (.fork (leaf 0x16224447889) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x14227c1081f)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844f821) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xced96242)) (leaf 0x1b633c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ea35469895)) (.fork (leaf 0x15623445883) (leaf 0x12d82a))) (.fork (.fork (leaf 0xae12423843) (leaf 0x6a054)) (.fork (leaf 0x1622b454831) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1ee3a473867)) (.fork (leaf 0x14227c4b88f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xbfd782ee)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ae2644b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1da3345688d)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb224a)) (leaf 0x3b06e0d019a3286208c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 8 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b6354698c3)) (.fork (leaf 0x20220438841) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1181fb)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3b472865)) (.fork (leaf 0x1422744a81d) (leaf 0x13a844))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xb6d66234)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a62cc49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xde19c27847)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1de39c5786f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0xd5da4346)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2b44680d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xb214424809) (leaf 0x19222424809)) (.fork (leaf 0x1762dc59893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xc758723e)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1722844c889) (leaf 0x114e22442))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x1622bc568ab)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1762bc568ab) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(bitC h 60 1 5 (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 1 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(prev h 10 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118a233c8db11a629ba232c45110e6118e44982be88c3156452b445f851a0a0a22ec5df125616fa22dca590c8a2bec31f436186920d84502845688b310141ef44578ece26344a5445587be114e17a82f30505114652f886f04aa21ca227c8371195113616882d70531112e7638ed6877f0efc69e4449877e34ea223c3bf1a7111161df8d3688870efc69a4345868a3172220c34518b510fe1a28c58887b0d1462b443b868a31521b9c373189d10e61b98c4c886f0dcc625443586e63122219c373188d0dfe1bf8c3288630dfc618442d86fe30ba215c37f1859109e1bf8c2a884b002c611442387222f32210c3911795107e1c88bc8883b0e445e3441b86f22eaa1c1c383173510661c18b98870b0e145c64399870a2e2a1b3cb7d07320d9c5b7441787322daa20aca550f05104e4fd84d70d291046144839c881f148c51a86ea8817295c02080c887bb29641e183d78bb2190a1e9ca5d076e09b416143d18b32166c53743cf8eca26344a643cd8eca26343cd405f80be0a0a1e5c2eb099a210c26043c59a9e3544137c26f14b90efe69880011a650eee416883114dd0ed60b68a58847f08dc11f8a590bc61ab21d2c62715b618921c4cba3174a0e0626c8a5e86ff309c1768c2886e7310c2f28c44868f317c630814d829a180c52c434598a20bc46294313982630445f38a9d17d1035606a8bfc8017002c6068bfd064a002c1c58391181a0c4c5de8bcd17be002c1c88379181a0c4c6078bf517ee2f9c5f48bdb17960e945dd432597a22a6c5e9431397fa2ecc5478bb480170ed41a28391179e0e2c5e0838917620e0c5d08381064a0d1c1b9837f0626002c76a8ed31661002e0058b3e86270c4c5a6437f86fe2d5a1b9c37316c90d1e1a38b74864b0c945c2438187022e4a1a2c39107160de41c1838517c62f945e98bcd177a2efc5da8bad17362e341dd8367068a2db45b78b6916ba04dc5ad43bb96fa15ac5bc43b587220e2c1bc8bf917f62f9c5f483a117be2f345df83a597562e8c5458ba487432fa45f38bd1152e2f4a1ccc39916b20b045ad4399868a2d721c8cbc305de2f121c5c37907122eba1bcc38b07220de41b3834516fe2e045bc8b6d16de2da45ae813516b50e461c28b8e87170e0c5ce438987120e141c08b9087130e0c5cf4385970e000c5c44383972a0bac5cb4381864a0de45c14325868e0c945b9434786e60d1c5b1437386fe0dcc5aa437f86fe0e047698ed1165d0e060058b3c86ff0c4c5a54379864a0d9c5b84325868e0c945b0434786e60d1c5a9437386e60de47688ecf16590de60058b3a86e70c4c5a44367864a0d145af4325868e0c945a84347868e0d9c7678ecd16550d9e0058b38868f0c4c5a34345864a2d3c1a283471d963b24593434780162cd21a2c31316850c9619283451d9a3b2c594434580162cda192cb450627294c5a0400b949e2cca004c00915b2002a187c00915ae002a186c00915aa002a184c00915a6002a182c0091592002a003c0091572002a002c00514fe001a178c00514fa001a177c00514f6001a001c00514f2001a000c00114ee000a176c00114ea000a175c00114e6000a160c00114e2000a15fca5514a229aa14cca53149e29a214bca5114aa299a141ca4f14a62992140c00b149a002213fc00b1496002213eca45001509ee512800a84f3288c00542779386002a13ac799000d09ce3cb800684e31e5400342658f26001a12ac791000d094e3c6800684a31e2c003424f8f12001a126c787000d09263a88002848f1d2c00142418e92000a11dc7430005082e3a08002840f1ce400542018bf2001a0fec5f7000d07de2fa800683ab17cc00341cf8be2001a0e5c5ef000d07262f68006838f17ac00341c58bd2001a0e1c5bd000506f62d980028357140c00341a98a02001a0d1c4ff000d068627e8006833b13ec003419789f2001a0bac4f7000d05ce27a800682e313cc003416b89e2001a0b3c4bf0005059625c800282c712d40014161895a001a0afc4ab000d0566254800682af129400341558946001a0a1c4a1000d050624f8006827f1274003413d8936001a09dc467000504e62318002826f1174001413588b6000a099c00708b20012098c00708ae0012096c00708aa0012093c00708a60012092c00708a2001208cc007089e001208bc003089a000208ac00308960002089c00308920002088c003088e0002087c003088a0002074c00308860002073c0090882002a06bc009087e002a062c0090872002a05bc009086e002a05ac009086a002a059c0090866002a058c0090862002a04dc42d001102662138008812f09fc002409584f60012049c2770009024613a8004811f094c000408d84a20002045c24f000102261268000810f091c004406b82860012034c13f0009019609e800480c704e40024061826e001202fc1170001017608a800080b704440004059821e000202bc09b0009015604b800480870254002403b8126001201bc091000900ce047800480630234002402f80d60002016c069000100ae032800480530174002402780b20012012c0310001008e0028027000d00860028025000d007e0028023000d00760028021000d006e002801f000d0066002801d000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x278453143e187c2298a216c2eb0981107e004842e870b076c0f586b4814b10b40528c1b183a304c6088313070a029460d8c110b22304a1c2ca5701f22ff46008bed070a0c965e8852717a5029638c841f17fa0c9420f8bfd0e7a1c64052838517de2f5420e8697071210641cc86e9082e2d9c5418b688e7b107c5fe871914ae2fa45f680a507090c965f38bed064a0e12052cbd1014a2f4a39dc17d0466086239cc29105260a0a31bca6314221a0431b473794ae11ec29d4735918a2c544654733991e19446484731869a0a0a397c009085d1cb652c864907ad1ca652c845b0c8e193415f4727913e229c53746e98dd22dea20fc41f18091a963528e9a8e431a9474c4719883e301a1c4c389174d1a5e34b8bb68c7b18f452c43c7836a2a840dc43b3878e0ecc53647118ed221da387cda505b2369a360ccdb0d823372386cde7112a37a2363ccdb0d8e337211dc8c7047616a22aecd170e563452296cce919b62adc66e44a3914229ba234c4ef01061aaa212ca5701922a4c06343c387862972210c2bd15020ae21cdc3b907270e6c56083928837119c46543e99122223453740cd94ae034454080cc874313b4251419983360664141439189da15ea1c5c3e914c50dfe52c85e30bd90de62e981b286e7125c164c2c914b90d16160846885d3210c41f829681ab36941748da68173232458c88c480171c34387834506e60e0c620837f0842106c005837907160e446118c11184a2f441d080d517a62f446098c1117462e9405c852d14ad03565d58bbf01aa2f4c609855d176903565e68bbb17962f845fa80d51811106e20d8bdb084a0c4c5f84421884a0c4c2108bf51816002c612470f868e31aa386cc6d18f510c61a38c68870710c4386841f18160e0c2108bf68e1b308420f8c0517fa307c6098a9f1821107e1c18bf317e20e841c2c36717ad0e0e1b3841b17b90d9e20f870d0e1e0e0c1c286e906cd1c3e1c48ba88e1b1a5c5dc46e994ba1ba45bc849716ed1ba652c8b7900a62dda36ecd23000e349236dcd5d000a357a36acd6b052a35b2357ce1306763852354ce6b135a39b2352ce9707e63a52351ceb7061e3ae2211cebf00123b02210c41b17c2108c34b838b1779106e21086a30712106a351c69717750e265d1838914ae01dc5d2469f8bc61c5435941f199b607c466e4697976613bc5da45a59822304c2d585a5057d05be237855082db29640b6806102dd1a36133829104ad1a2e53188410c551a263b388768cf711d431446798bb21902332c253049a251a283c50708de11a22b0c56108fd198e4a68b0d129d19860ba81a90af919764368a5e8c8f29642f681c50c7d18ee6f38de91152297a31bca6313be2c6c4f3441194c20edc20843e587ca298a319ca5d0672013416143f393f20fcc531462f8afe05c4316c58b057d18ae4fa891b13d118761d183a914d9155e2ab8a5682ff0604036411d83b605fc08e81b88c37029c05482828c270d7c1ae82828c1f297419d82cc8c1b297c3b488d9108227d42d4429594c20a5452e460394be21cc586887482e315fc0b8857a8bf3113415b45a990de297a2d3c1dd0531168e2d385a914dd16864c7898b1312263415f85a10b4629ba2fbce511322394a2fac8a511560afa2f9ca5f057e131c23188748be3233457a88ce8bdf195c53741b383662a240db45ed8c7629622f5ca6107362b0c1ca45e98cca198453745e78cc619a4537409394b229742a383c1091e0b0c0b6809300c20a62255c8570955175633f867d0b831e8c14b45bd90aa1e8c46345bb8d921b0c53745b98c862b8432045b78d9a29ba2dac993132e29ba163c2c714b914fe482853e8b67325465441e199b6078466e45b194c20d4c1db856a8b5f21dc52f45ad937e15b22cfc72309ce1a1427844c38c9217f42e08624895b130c256459b8b1a196c39f45998c0a15c62e385be8a7f1cb429f456d94c20e4c565839687bb0f041ee456b872629822b3ce7f06123a022b1cab3041d12ee37b84ba8ab3278c58389e88aab370c6e9454f9c3e0c1471045459d4215122a6c35307bd151e52e83c1058d13ee27d8eaa8a8b13ec754454393162624537433b867629722a0c50b0aa512862fe85df094114fe5178a4887d30fa455883de8a7314e42c0453d84222abc106453b94ae1bdc28485528a732b842c145378ed2297a299c5050981147e2e682be8a1b29741e082c88a07060c1f245018ce616fa26fca1909bd13fe2ff870b0c96190a247ca590782123a27ec64b0c9e29ba27dcea5061a3a9a27cc5e312f513de318862f09b113d63448687052d13ce24489de89e3284426fc5e30d5513662bd8aef0af913463428683052d133e52b86f70a121542262c5110aa112fe2f18a58897b065410644bb8e0e062410744b98346073c15f44b78c762bfc31e44b583520afa259c62115fe187a253ca570dee129a258c76913ea2522232c46514bd12b642b86850a221302255c855052d12a652e82cb157e0b1a165c2cb14b9085e11b821687c70f8c53144a794ae238c28b8550894b0a2c143828288bf0a3c22f44a394261aaa250c2ed0cf217142df449f93f6278224eca57043e01cc066449b8cb619842314499843e0624109449582fa085a249c5fd08b9123e0b78a588917298c4f38b1f13c51226494892b052d12165078a6288ff155452b4463911e) (ReplayFast.packedGroup 6 0x1aca409c4ef010215ea408c6f3101f17fc375480d87861d32405ca63080a0e2a085c10d021629b22b0ca5709961584299480993ea298c1f9818307c9201e27085890b0d11c62388344900b182c30482969007295c29f87e708ea154a400ca6f0a8626844a647ff846208623fec6070c0a0a5a362c4e10d8a1ab23fdc47306891fe60b981a30b011fde30285708feb297c3b487d68fe7295c269858908fd1fc62918a5711ba134c2c486f708fd1fbe2e782be8fdb247448f82968fd71d7c3aa47e98d6a2bf435847e7931a263c15f44db89b613021c0c38114ad1f961ca8aa90e951cc61a5873084d709ac12b47e380e60322091c12302350d6e1ad8359050505fe041807302fd1f8601e814f0e9d146e28d842c8fbb248c49282968fb7237c52f4249848209244bd47d99be6376c6e38dca8faf297c46c85a8888b38bc70584448fab37ac6fd47939b9237723c8cdc91bb11e3e6d48dbc878b0f146ca478d9afe365236acd7f1b3515762ae86d48f17338467a478999c233ea3c2c59b19951aa665b8cca888732dc668443b887632a221acc7119110d1e1a38c82883331c464143c5878a106421a84431a8d0f161e28d8088331aa420c87931a191aa6352879119ed1a96351878f19c51a8e2cd878d1999166e2cd878b1971166e21d8789195510ee219843b192d10ce1a3843319090d1e213834718e500d6007800d0582013425280348b331bfc003859a8a03182448f82ed0bbe172428044ad85d61374256444185da24943438598881b28f43c2412f881a04ba1b3c36708810e661b38c0107321aa460c442786ce109c3518c028acf159c35246dd8dba1a923cac5670f291f4e36e87948fa3393472e47cf9c9e396a3e4ce4d1cb51f1671a8e428f8738d472047bf9c0611223decde51bed1ee66f18df68f6f37946fa47b39bc637d23d8cdc31ba91eae6d08db48f53368c6db47a7887e362a1dfcd01077d1e8668183be8f3f3364676479d99ae33b23cdccd919dd1e666588cc28017002c65044419802109a1b3c44106ce2f62220cbd517dd108e757842288733ab421144319d5e3aca20bcead1d6502960528c8a801702940058c8c8707105c63a40a58f3210c42208439014a0e0c61f4799882e31e23cbc41718ed108e758842289f73a8c27d46a59d261a923cace910d491c8674787208dd33a3439045679cd2159a36ece670acd1b6e73286e88d5f398c37446979cc21a5a224ce110891111e70784468a9f38342a786af1c31153e2a78e24887f353421f443d9a9610f221bcd49086d1b566a28434878b110c36a86db1a860f146a946db8db6358236ac6d51add0efe68983be88573444215441d9a1e10722aecd0b0831110e3c984430dba34242ae8d188dbb1b74693479399e61e4666f878f99921e3665a878b994e1e26649843b990210ce1a38c6e884f305c1cc43478d520d1c21d8433187230542134347868e318a354cbff0d472f545f5438996d20e22225cb670711108e22584230d463af2211c4231d89112e22586a90d463aea354c4231d85159e2b38e7d0d5239ca2b3c5671d0d1ba63748e7b0d5239c2374c5671d091a5e34b8e790d5239ba34bc5671d05112622486af1c3911262a78e28888f111c3578e1a888f153c7134445888a1abc70b44458a9e388a21fc43f088a0f146ad44458db635a221fc6d51aed10f621e843f078a356221fc6db1acd10f636a8d74886f10dc21e83c51aad10f636d8d64886f1b546b94435886a10dc1e28d54886f1b6c6b144358daa35c21dfc3bf086a157469044358dba34ba215c4490856157468f442b8dba34b220ec447083a157468e441d8dba34aa20cc4450832157468d44198dba34a220bc417087e029461e8436882f0d1c6334399873210f421a842b18750e661a38c648713107434b838908320e6420b86e888fb11f40208a568bdf39d41e18e76898f382470388df14bd1156448888d0bde118a111c21f044605ba1ceca63080211521cbca63080a115202fca61072e0e740a9805e8947379c6f4863b0945130617584c709811e1e52f889d0d1119e652c86490cf101b6175807300d91a36000868c8cf7193433d45078582141a315ca5f0ed627d4438457185da15c22d1c2eb010601b20bfc2eb02fd16863158a628a7f26244c585a30b410026004853e8a670bac299423f846608fa121c72b04850bde53182f708b1125610f8494879b00141e6445d85da1172249c2ed09250e4e1c98a608f070c84546831a8aa7295c2a98ae708c11e064638af3119d1dfe1078aa70425128649584a089ff13fc52c409d85de027231fc63f14b119163228a5887cf0f9c53143df87be298a39fc0070e7d19063208a588c87190c52c475580021d523bdc309138d1de61868a26885300143cd430f861e10a22a8c55114ad1dd62a98a568ee721d452f476d90e2297a095c5e514a604aa12bc00104ad1d5e4398a5e895f000c2574753860a246208dc2ed02350cfe182833e8bf70bc42fd475185d601b2063c0c714ad03460688a568193032452b40cb8196295a067c0cf14ad1d3e1608034850b001414240678006019a1cac39514c11d361cb8a608b7f0bb42df424b800e092a162c2c514b91d2e1ce8a608e930c3c52142cd859a29723a3c2c314b91d164f18a628e870024524474193be298a39ec9e914c51c664f28a62885f))) (q (q (ReplayFast.packedGroup 6 0x29ce42784eb0859296e0a9800d051e00f452d452d99d614b46638cce92d3297414483d28b7b236442089690b7a0a5a538c215152a0832535c91b14d31f9c4c14a6794ba0b2455e82c694cb02bc3a74a5b8506186c3a748e591ca220415f4a558c02141a529c0ad14a117e61d385f894a302043a84a4f865e29b2526c8f70a85292e4e38e3c876b0f041da49338b7a231c3d284f4866b0e8c30e8933065e0cd419f4a4989a60afa523c52b0a520a5a522c0770fad290e2f2811a948309bc3c14a3f899628f63b0829694770a2452e431b863a2af418d454780a2151a51cc26f04da28de4c28afb12fd00ae52e8a5900920f04163802b091d0e064fa891b144901de03b838094630b1c16583c304de25ea513c8cb0c1d28964a58af712a1288e3408a1113d528860018329053117e614485f8943f229415f4a1d823e06c24feca5f0ec227d42d749f98efa1d523f5c9230fd527be28b88e3118d1fae3d187ea93d30b9453649e7845206c2488c2970fba244207ac0f50495129e52b847b094d23be50887408e27296438988ee88b3298c0ca84588c5b162431649e58afe2ba42c14065836201940da493381ea03dc53649098ba226b431048478e36204241ac9ad0e9a0a22029c05314b917be39582330b0113ce5318a1109e503e6189842701f22ff2159c2b315820aea263c2f1057d0d1e52f89090ed901062f78c7d14ae01045f4834714b21ccc2d9444b8896131c4998db31b8236b442347bf889620d236ec44b0db91e5e26387be888b24cc26384448d2f112c34b454f898e153a352c5ef0f2d1576435855c886f21ac21b43898bde0e243528cfa887b21ac21e47a790d61e9a1c1c5ef070502962f780a4878b0e242f7886b07891e162f783890f091a8e2f783890d45278e1c485ef068d277e1c485ef0d4a33d221dc5ef071210ea219c5ef071210ca213c5ef0712109a189c5ef07120c4a2cdc5ef0712166c668479980161e623e9c44b0fa5159e22585668f2b112c3ca46db88961b6a357c44b0d5d1f1649987c48f8724cc3e14447898e111a224c4c71c0a11224e8c9331c61271e4998e32938b143c2898296829305140a48282938305440a982828c5f049c243862e915b22c4456873c8cf719ec23a864d1381092633e867f14b21c542f18249052e201409c837e9387284447ac9f511e918a631489c195ee188a4deca610782053c2b5490b91ba242a4ddccdb03de33724dbc2d7007e0aea4d9ca630d02284c3a049b1843e1dfa281ca63080a140a4d5ca110bc61aca4d1cc130b2230424cfc5d30ba206e24ceca590e3619124cdc91b0fce253a4ccc7dd12720a5a4cbc14b046208524cac767057d245e72889171ca5264e11980a3042525e61c485ef086616cc21d873318fd25ce46e8515118d0ade15b897185a60b54536496d80ee16a24b4c7a511b2231a065ca5701962a240674481890211ac1a2496794ba36c4387492f89f61ba42a2892e92bf0fc40c481b292bb1ab458186aa92af1c5c33f836692ab0cec3a3494384de183a49cc9f5125b1d844a4400b8bde31b4496800a926738ac4908e2c8bdf30d42e98c36889717bc5304389871211f4225492f9d6a108a496c3830149209e4138a5e92571474273842c924f0edc1cf49198a4212343fd40459156197201cc04500721d3a48bc99d13360afa48ac33b11fe0c82489c521091a0d1207ccc1301f23042129c253130524463af8948826f14742908296826b04dc09a857a921f160409f857a921b16342c78a6e905320a452b490b89ae16a2484cae70b5d241e2c484e10b01240e27385329203052c11b853c91d726a42e884b289b309a412b44b789da136203dc4b714b101be03d806e84a7094c4bd45958b2a164c537466191d6198247dca590c92175c32248479b7e37446ef884691eb246c3a242df85be0a6242cc23110b123ce0b981a30af923c632482be91df192c31f47598eb21d52475c19702d615f20bccc8f02f23242472ccdb0d9633721ccc73318fe10621b3c4e70d550c4e1b38313073101062258041071123866d688d79b06366232fcc8f0cbe3242209c5cb0e02104a46acde7065a37a222ac4550ea629ba468ca590bb2260c0fe8642919f38e472348c18d9e0afa45bc777057d21c652c837f0bc621c2453cccf113f32cc65d489787e20faa440ccdb0d9e33722facde70bea37a243fc1ab033a1d5a082c105053121de2d781a10b5121d60c88193050521ce0c281870505071e50984ed0742071c35848718282190a423c7bd0fb21efc6ff87c3088e211a35fc6b90d7d19863308756902b1aec40a410998263044081c10302120a62437c5bf052d1afe35f8a6e82c3377c6f8414382c2050c322406f80de1d42436cdf11bfd21ae69f876b1a81216e11b885982960832429c3b70e9512f611984bc90a318840ab8626908f1f2471988351c7a20e67248e56906b1f4c35784fb0dd2105c2a284388d7b1af415f4833847229b2417c5fd0c020a5a416ccbb199d1f963f28a60877329841dc882083ab25240ea895088db11b41a2482b84020724359482988ee162c2ab482788c60afc3b18772904b16242718580903f207c530482394ae135c3808550904329840a5856a903f052c1e0856a903b087411582129037178c2768a190d55206637b880e902f1bcc3fe86ea8ed71dac52f48158bb6) (ReplayFast.packedGroup 6 0x2d7e45f88b30b5d2d765258e4896b726344a84b598466125c1094b5786662a123c5c78b0ab917e614c803f0bf12d56141861b08a6168a5a9c28912e229b41d782cc96a31cc44e08394952326345124321863e2a44190424f849e09cc51b4b4f84a209d451b4b4d87561d325a5ca5d067201445a34b49852e213c3aa4b4794ba0f041448746968b0c945fe89a30865109e192842714ed09961268265146d2d0e46c82e90f0129264df8d9c8ceb1b94678467381060c5a254c6730cea0a5a205c5e304a612a45a18a37049a102c531818914c629845248a6307e22892524ca7d06922892489c3490f3d079622681e512e1197652f865d16321db2205c251049a1dc45308a5d0262049c268818b14be21042d783470eda01dc1448a490e96289452b821f0fb60b045308b3d0e62258405387c51166102c0a68912884f268c2134b43824e04c43f34b4194be23642d749198f4a246259fc4ed11152cf653083a706921d2a59dc14b0ffd2ce603b876c947f297c1a38a3f0c052c464c08b111305206e391881a898f0ca445284c6966f10746728cf8966b1b0c2fd486b91ba135c43c441d90d610722aec86b0ab910ae435842a8f4321ac3d043bf90d60efa1e2c86b078927b64f6890c8bab173c31644c7898e0a6212fc25f04ad025e0c4821f153100de19d8915006e025a017c7a50ba900b6016802f062d00de1908037062d2cce4648b1f11992cc61e0856c893f298c420849e965f142437a86ea965b063c17a808100d92a563868dd6913f33a429686c1113d11c62468470928f265c54a885890c7218c590897a8ccf323c3338c908a630eac1d3894683fb21440fe86268a5f14c4297862892fb0fbc187486390ca218c4a3497b90ca218c4a442df92f62c844be40d59b4a369c06a82de96571914321805307861d1a413c1270262209a594c6ef0df229ba232c46514bd2c9e00282be963728d433b884694930eac1d3899488cb29242324b17891a2b7a571ca5f111e2b8a584c10f022617f42e385dd1611143652e844d0a192c4e51a8a22950b077c0ec8a6c859329741668a850591172e2e586bb161f19242fd43c994ba0f24028874693a3295c10f8a5701e22742527c331149d2c2e2f085be8aaf295c2ab8adb0fe521ae68382291a09029643580a5155a321a052c0a519392ab66478c9118fe2ab463e45139b7636e44228a5e88e3144c2384b098fba21ba583c5d10ed22c164a3859d964225222cbc5970b3a0afa581c4a90ad52c061e183b71305214e276890e88db298c48d8960813b1e94236404386a6214a01dc4cb085900c601d8043006202722b1c56304212bee50b87428ebb1d741748754902b284433888150d7a1aca3ffc17d0ffd2be638b85090b011ac639582310d612bc628486ea95df153c576cded1bde1c346eb879095d3087c30d820e95cf1924572c5cd0c4d27f61058a5f13fa27d41288a490b512b8e3b383468923124416345578aae295a56fca590e460dfa2abc4d30b12155a4cac9f50fce266c1c085cd13292ade4208ab695b3336c0f58cdc95af0fcc0d84a99841e2a6410a4ab793ea25823cfca6307e229f23cdc79f0f36336c66e8cd3156e331a56ac61307bd2b4e3ba81970aa12b4610f81890431271e0ca899292c3298c2178b050e791f1651a820e856f187415b47c392b6150c3f389610d891e5e3cb87c4889311243e2443788921f0a20ec41d086d21ae0528c9e8f8b271c3e2443f938e38fa21ec43d10d610fc6c64a31887a36224dfc43d1b0d111e70084468e0f297c2fa86590cae128a254c3c314c108a6114870714ad0b0e2548a30812729744c1897f137e09bc161402b8056024a1adc01506b52a263b88a8892672c1c4994acf86762b2a48cc601123118be092862e91eb23d453149c39386298a4f0ca6313ea246c4f047e1851e1f8252ac48d14a91fae42a87ea959b0fcc4e683e4886b1a9421a4acb91ba142c46546fd8a8614fc37e847e9593283c39e4ac593f61c62509ca130e312b061aa835705052afe1d783bd09b12af63098256957727d45314ab98a2e2ad638a868110311466531883b141e23d2055c8cd0be2084428c80ab14ad2ac6530845f155f0e9c1ca4aab9bfe111a554c04f0e9d1366110821b14d90d6e1ad84d8954f17242df4aa5931a1ddc4bf4aa384a60afa299c4cb0a65280e5018748827f056409f86449543062454fc21f0369033e0678a95018d0d461a783510505113e46e844e892f02b4057828285cf1e5c3e142e385c60b9c536405380a6125c52c4a9d91ba297a54dc8dd119500c601880330369274652b80750199179e6f6854f93a237f42a7417b991e179c6484055991e05ec64840438086015c0da403b807601540da4a9794ae11fc56d855691e319344784a938e2e1baa547c67f0cfa0a5a0fec1fd057d2a3650087489517377c436c86d088d0b9e6d282e71b4d2a263f6875b0ea91f563b0875485c7369c6d282e314b90b9e1738a5c888b1f542224a83860e375a53fc0b914bd27be4f785c18f4a170253eca6307c22b1c1f343b594b2052c1da40f981f214645e9831317fa268c0518be7084d03e652b8be90a4e2f4c07c4a7b88f61c1c3104097812e0a6253cccc70d82333c6724a7794ae2fa407c490b9216297a2d3c1db0b4d0cd64b8833494eb296432485d70c85213e425884f052d)) (q (ReplayFast.packedGroup 6 0x2e665fb8dca9703304c0858c1087f30fe45d34b2f8cd62cba589c91b1625019e0238066925f2d4c4974b7f996632ec2218be48abb37846f841e599661a8c3c581c30ab9078e0f281e312e12df6096811908c9143e2878b9896e7336c66e81f116e52d562e785fa8c7f121c31f4b098c3629dc52b475d8f46045c3ae4a89822e1a0c5844a5b8222045454447a18022003c52d443d8f4210f21dfc3bf08791e9e3d087a689f70efc3d3443189f610c220bc4fb082d1ec65be87b096a72df46e84b5196fa373a052c0a5170110ae67f842a965b326c5bf4b1b96a6297219ac3a9066923460c188d095ab21d45aa4ab796a2298201bc8ff006d27f612389fc954f2b5453148ed9752298a413cba314ad1fde5538a5e87fb0ff453147ad8266209a238c60b08e1010e0218a608e07148c58d435b80220d6a33ecab714c5178614a87ac899b1c0c476410590861332050c91f020900d60508034813f027c59644eb8cfa247c2f087f6882b09bc20a44df8cfe13ac38a84de9407121c2bf49df831e1d4e03981b08213304c6088bf3021107be29f87530a8501e652b853f0fce134c0f7407180f201c22aec9df0ab91bc637d86f10a8523b64768a02942b19ac375471d942a1c72602cce50f11300e6f0886c97f3118c3f38bf9057d2bae2e981b0883b049c575438987121072288c5110a2a0a5a600c7b31bbe0b9c6f88bff95561efe7228e370bee1efa5fdc5b3088521ae502886a8dfb1bf452b4885891a17b2441c88511060b7a5fcc7770ece10a24aeca1909da1c8c2f1895c970736bc5c14bf79b062fb25ddc6c119c923864708bba97af304c6088bd702112fd622684208ce70ce433940fd982203ec07e403b80760a5a5f9c0050b2d2fc631782be8fdf1fbc331466d887e3922082c66d02092fbe6bd8a5d1b221c3c3a1415582aa15425f6cd9917b12fae117887304312f9653c81e119c92f8e6f38de906570c9c1958a6c96d32da45314be199fa10aa4c8c1891531131e72889911ca50cb619684c697bf32645bf4bdd894a2f6a5e7c3ed07d519ce17a8bce8cdf0bd4339407f80fe075a266c4cd0cdd2f6e229835b05052f666d68b8297af0bc42cb44dd89ba13025eac3d10fcd2f4e20c85b280af06340c78282806700cc02b831a97a3114c5d4466f8cde24aa5e7c081062d2f3633f8902979716cc65e494197fa268c2cd493f928224fc2d44bc98b661aa2390cde71bd2235426345458e421512468c40511a12f1e6c28d98898f22ac2634bc589a622ac3014bc389de16125e0cd99177f376c5decdad17772e0c6e54bb990e220e25dbc7e713012ed652e826105a20b2a5d9c12f000a23925bacbfd0aee2b7a53cccbd198e29e46678b74976333e420e4baf8b6632f4667407180e21d425d6cbe714ae2ff44d18784925f377c3de87d905ce2aac3e48a4b1c92395c357892e81fb03f45364bab84ce095a5d4c3fb07da0f92551c8e1170523461a888969073234455147bf8f92292c41c87be954f1da44fa88768fc319242e68624820b1784553404b809602843f040ff81fe04125c2cb85050500d601e803492fb00f43a7478f88a6225a113c227066225f239dc0a3043e1cea04ec48301390f161e2878f0e1d0ff61fe8ba787da0f9a3a1c78d0f1d0ad6128824d0b5d02f6336866f052d02ee05e80bb05691c7638e8742974b047c08d4a439486190a5d1c4750b16154a3acc7710eb116fe2ee85be8e531cb452c82bf090e1ca25d0c22d043608525ccc67f173107164c785cd162207141d24b9f8c9a11d43114b9d857e1f9c0e5866282ab055423f48e19b2229746bd870f11c109ae531840104d606641ef4b9b91ba15425ccc4eb00752e5e23184d30c052e561158218972717942e9811a972305f44cb43299bce0ca46f44a219bce37a446a8a210be9240e2658902971f046c0dd81b696b71d9c5ad4b8d95c61192022c4d30089091624382be8487123414b412f99b607ac66e412b848604ac097824495d718b4317848715d616125c5c62d08fd2e26228862c90ff114443f82be970f379c1938de892171d84485415782ae18f25c2c4530d191ba6374854496cf237441b8b6696d70ef44b84b678a1623fc4664a77906e23fc565451384ae00b41414325864a29da225c51316d6112a020c32516ce01024bccb67064a25e23dfcb6b0f7d1e3e289878e87130c945b383888f63144c3d845558a2615521e2c32516ce0f123c2c32516ce1e12351c32516ce1a8a4f1c32513c5277e1928b6713bd10ee1928b67087510ce192843286270c9418945b396ce16ca2cdcb67064a166a3cccb670f31002e5b3800b1962331227dcb6b09f515165b585449707144c6df4b8196ce32ba5bfcb6719592df62898dc096f717644c78b108d7b1aec35e492f96d61e5449741c383c2331a0deca5f0ed206f414b82e902c61fd20dec1bd038625225bcc76b08412dbe1048a5d16de29841db839296ef046c2e9886296eb339c65986a896df2dbc5304b7383ce29b25b8c6a90f131e2420e42bb8532113412c82ba883f0cdc20f4b6f86ae0d5430d4b6d8ed22d02562ca6310822b125b5ce9d14363a7a56eccd50a59151e2a38a5c88c3201438d86ea83df11fc56e846083d707bc0f5829896d306243cf4b679946062c652416782ce058c3b64b658b4e0f1a5b1c3bd075e2a125b0c075078d) (ReplayFast.packedGroup 6 0x1c5c2758c0b09da0a5c54784c1121e04d453940d39bae12043b08a5b1b22034c32a87ab12f22dfc21589bf1b3a36c43d8844b1b32360c0a5821f0c362b443a687ff04720e8c66386a90f1207c462a44818e2e13ac14b8a8f09ce24ac4338c50826b21a45094057946a298c630834909d6248457a883f10860ba43fe848100ae314c37985d1140a0d8442e8c0880af318451a8a63069213ac17482c10c26210c41f87fd12422bd42408591013e28d46308a630782052c3a683a9108620fc3fe8af509d60ba4422835d0582015c476861306be01cc36c813509de186c0a741358e2e298c16080570782313409a86210ba6299c10f861b15a206e411c81e282b3210c41f87fd05d22c6452b86f702b211bc281885d0aa116463f88591142507a60f481e298c713546044c6185120f044104c5599b62dcc09781e30666312e13082cc912320dc4ff889116d9311e48e8c0a96e31934312418d91220632583c3ab0e95107e502841e94271f9c4a78b5b0a3d127e5318677146a127a20fc9a9160d101e203841e8063169c018829892c3298c4fa8960812302445098c3695e31bdc5784a2b9352171c49284b09427024451a8a6293e7298c3408a12820f169c0838a8482ef05dc14c48e791ce27ca080c101020e0a620c6c88d08c611e40c649f3945627cc3a449e7944a262c100459d8b3a14c248bc8ff0a461cd20f6c6f313cd07a60f681e90531217e309839e87f30d4c1fc480198da0e623cfce5f0d5d166637b8a050ba20d8426b8c088a072374174846f15a615443f3885f1449056623a855302b218a21f0c8030a7e134c54b418d8bd2188a0a7c18f00d902466238091029e022c1a4879f05ea06344de414f87e20d240c483e081230244144808b07820bd44de8613029e013c3a68c4a81a717344c7894c81230a2406983c1188e31546208e451bf2295c28486f7104e1fc448b8e3713462f9c745876b0e2e13ac40f8921144a314c1f989ff140216446598503179a331c3878c6111fe23dc4828091009204bc2cc84270d4a029465f8cd319d236446eb833b00161e6c45e85c11af6397c636839919761e9c66787ab19ca052c215874d137e0a6c6ce85471b622ff43d8892f12f22dc441545998a0e0afc2e68599100131863b58a5709d631045128591179a2f9c2848c53196637e437b88270fe2245c71b89a3078202546bd8c610b9a25340a5883498c3364438784270d4a02940058cbf0f36334c1e08c6d0732227c3d387ab1976333c0248e5f057e00140978ce5085626fc6ce8db10f6231746eb844b1b32052c6c1874d0f120a6c3548a6712f201445fe45998d861662283ca570a121bdc2834c5d89da118c3bb8a19111531561a984010715141e52d87fd052e11bc28385650aa5164652b88dd05d2217c23784ce806301d401842019002269c4008a01129107260e482010d59034e1e0828918ba148c62a872b06be052c0c48237043e07fc3a682a505360aa45338053009e184c22980730ea2032406984ef0b2216125e8c2270512299c3d08bd112e1317e1ff8a6c98bb0a2440f4c5b86160c1c3a34c5598aa02341af8c2e98b31fec62bc05314cd315614483c11041314e1e08a050ba2052c41a894898a3136c28d890f10d21f9c5124bd59312262c5ea4c4f87fe107a626c05300a215ea0c6c18d031e1ce2625c29b14cd025646c85c11199024604880950c1d089e1d48226873310d45ef83991659312638b8390988f21045894c2f829630ba61dc0a3187531164d6874a987b076c61e4c3f829a15aa4dec3c1137a30fc2b540498092310e16b8a669883295c28b86f70fe2209c3f34c3f828e0a0a61ec121036530ee0a5823715a130e638c8b25085d30de531891b0c6d30d6672842a98671b2c59381ea95fb261457e8980974f26fc5d34775931e073c33140a181420a5a2e7c1250b9e302223bca5708ee162c3ba4b17884e2c5a5b8cb711b0530a66ed8d85185130c61f983e4985f186c5684ac594c628d456243c3878629823ecce371bae377c3de87d8985b36c43d843e38f161b040f2434394c60d0c20083e28f0b07943c286c10f152c5e21a8bde93572c5c52c47df8ed21f7a278c91b09e1094e35582530d6513c65088a590bc613c44d5887104a705cc129486d8bea21b25f9c247052d2fb65f98df0905729746c8870f17d9094e4c1825310560afa615c87315d12f066c18bc0985336645de49618fba2582613c78b08632394001812e884710c4211426b88a609aa1f5c40508a60faa612cdc716a103f607e8c1298471b043c44c21885610f220ec1250839111e6f68446910b296438d8884983f28c46ce4c1d9bde111a41cca590bc621c460b8a0b107129461af861308a629425c2c6131709306e17586128caf121c32b863c9833296438a860b091a0dfa437c80510dd2bee519890515f52c4e4fa8b12982f29642f188710c86194c15f407994ae1bc403c4c1589a6224c43c4c0f95a60afa600cb530f623002606c3f313ea29f2605c76113f1302633586bd0d29301e1c58a1b0bc60b7a5ffc3f313ea0f8221cc5e304a5105e20b84388fb30b9c3ec8bfe97ef0c4c2138bfd17ce012e04f804b0c2519be202866e97e72e8c6ef4be5899616a2588cb7b11fe2c4420e88250fcd195660985971821194e329865514dd2ea61898418974f36745d1cdb116a1)))) (q (q (ReplayFast.packedGroup 6 0x2b2e48782be90071bfc4014abd938215aa554cc3914c52a361a58ab084bf096412f4a8785360b32539c2290dee084a2e4c5d30b9206da513c2291721266e2e6899a8b0718b415f84e30b05285619d873493f31bdc2ff867a93e717fc57349ef94c628d44d9c84d13e62c8c4d9414794c2051c1af83928fcb29841d383490fc927a655e828293cf0a2452e44938b8e124a4dec0170022114c20283169327297419d860f150e0b2a0a2ca6107560e52091c17d028a047c0914943829a0e52495cc7d14b231b43998bd2922f11d431286210e0a17a23afc75f13f123be1e18b3c91cf1a1449548b394c619c4508848a88bb1a1c22e486997762dfa35fc6bf1761219e6f7854e90bb113416142db85b62a12419c5df10dd204e4d383888ffb0d7434647fb82922aa23e1ccbb19aa227a23fca5709ae237423f4775852e04dc3fd475180a60f4a35fc4270d4a321c5ef8cbd0b362eec0e1466f9c6e300231bc90d15f10ec61d8874c8be31a8c61142c594ba0b1456182ca8b670a540218a5c82f3297c036875114ae01dc46e860282ef323c648873314b205e40bb459994c61a044774591830e26c22b4c18b1361154650884e10d6d151e10f817d13250e2646d8a8c8387109c3528c8717be10642d98b7f19661a8c1c481c30f1114b64e0873a8a3f11e4314450795b20422025c04b0511140e19c83d28097012c02b881f124218da068c07301a100c661e8030899f1c6c40c44c196e60b6c15b449d91b217043c0449197de1e42025c04b0692207a239c489161510a638b8a148607214450941e38ece2a420acc7170d022bc2086c62d152d012e0258057186d042e1688c4a809704341a9804b18821fc452b88dd1bf2248402b810b0a2e1bdc41389a31bae2f9c21386a5014a002c38783c109d616641168cb3197e1e6c0f184eb14ae015c0ac8ace83c7397c636815907322b2c5e68cbb1b2201244f78cd50a5a1c846bd87a70f56078c0a58979106a2ff40bd8a131696151c2b482bf161a09bc16c8a9710ca10a2116c841162504d62aa87b2821b0f04410410b80ae012c53b8a56812320d44cc404f96ae0b32025c0570a46062438b822701220f04260833b103e0d741af804b09d6043445c88af1626052c30d8c2f045a08e45e88053009e184c22982eb029e23b42e084ef12e21d3416a8585144e1874085830308e5043640f835d06be012c1e080570a46062438b82270122127440f835d06be13ac02583c109820cec29181890e2e089c04888451082210c41f8b1905d223b43fe82c10c26052c30d8c2f106a053c1168239026a13bc4b882d50c1e124453683030b0a0cbc086449d96261e0446c88dd0fb60b5430d8c2f045a08e45e88053009e184c229849d029e23b40858bc2821b043419f42d587460b5421044c18e2e015c29184c106ba0d7c27584cf0a06013c62684530c2613bc30d814e8a0730bc5898189078208b411c8bd0899f148c05c835f06ba1c5c42282e9058204e430988130c36053a260c3c1029615aa240c5c7123e252223ec9b516510d160098017068907a616882d703d111ce197833e868b0d7c4de42e18b4e0b8454242b799b633740f8812f03ce0b844f44201906e245a0fec6f911cd063e32f8667057d05ee2e6898f0cc5015e14483c100ae052c41a40d3840227fc4f34057946a298c630805717ee1a94052800b18da0e64660879b0e1e22cc45e88bf12420d241a980d309d6397c57a8a33145a37e40bd8717146a298c6308057117a13ac1af835d15ea07f417585c10782298c0c782f511da0adc53380531026186c0a741fd946a298c6308613009e1e820bdca5717ce31043f886f7179a268c33188270b8217442fa8a13057e35ec6c88cb3161a27fc62e8cbb1bae335429687a70f56078c4bc8bfd06722d2c2a3826f05b210a4432889d099e2a5c0bd8619121a16cc3bd8419136a31fa0f1ce371d162dfc21589bf1b3a36c43d887b305ce1efc5558df1184a377a069c125025a04cc2e6898f0bb61dd45ce85fa80af015c45d8a3514c631841a484eb12422bd447b80d3146a298c6308349124228cc51686f30ba228143358361020a314c331876113121ff435f847303f9034e2408a3514c6318402582270782015c47b88ff0e2e22c445d833b069213ac1af835d12422bd45198a2d0122034c17582f5031e23b41a2818f05ea0cec1e087610eaa09bc4a18b470cde0b4c02981e3131626242a187c307a2001c2c28b1b09de0ffc18b41e38cc628941f98acd06f20ffc0f143458ffa0a5c09a82b7084212441c683a3068a11f4159832f0c36112c568448194ae31043f886f7179a198c41385070a3d11ce26a8694889708b441942b794c6089c1e082d30296186c568874d045a08e414e82a1056d04d662c847305b21f7a069ca630c26013c3d04057946a298c6308349124228cc51680570be2234c06986f30ba228143358c530cc6219c4c4813481a728d45318c6106ba034c160835f08a6015c2f888dd14ae184c03987db15ea112c277861b029d112e38b8a5707823134533814b043e186c3a682a1019104d635f869481a7015c2f888d91af628d45318c6117ee1a94052800b11ba295c04887db18da0e64660879b196632ec66a852d0f4e012c5fe82270e1e26dc5f48353069217dc71b8e4506be0d744908e5f1d162bd46fc83c101a6) (q (ReplayFast.packedGroup 6 0xa24387874d18da0eac2ff86f712f22c4c65e8add0f4e1eac20786fb0baa297a37dce8b0e1e37e471b8b7f1b8e10ac2aa89bf1b3a36c45a88ddf0f7a0b9c3df886d14bd103e4e9840e8c43295c37b85ff11d6188425387650ba601dc56b8a908c7328b437d463197ce295c38d862f0afe178c4c083c30c7218c431a8c7d17222504471873692832ff418986a5014a268c4008cc1197a2b746488df91c8a2974005879b1cbe29842fb8e371af60a243d3874d18da0eac4a083a5162621a42e8842b0386371c35785f514bd315652b871b0a4a241a629cc4714c6149452b8a35156931464218bcc988f297c619ca6114b2012c52e4159946a166427581590c0e12aa5eac5250146295c53080af141202b43098a63146a297c54dc84115350df649085e506fa25fa57ec9070b271f9c57e42818502164c5ea4337866e29b2607c2ef02e2113462b4b1d89b62652588c28914c115362a68a6294132974504474994c60f7c2f18748947b298c5884a0994c20824504820503fe14940fa839318020f0c1db8a590e2a0dfc27585e30c8613fc16f864f143628445058a1707be29f452f884507e6106c2338a2d0dca02ac27e81390f0e23c426e8a3d10ed280e3f38bd51405282652e8a5f00962982464c84312050f3641b8a5e849f1ddc5a7824f07991b8602982c48d5f36445188d9d0f52259c2aa8b511bbe1ef417387c91be22aac5258e491cae1abc2b384170a8a1a5c72a8e471c72153c6f688c91bb513a652e8a5f0dc2028c52b88dd106e28245308b1d14be08142748c0c963b2e34445c04b13f22962370ca5f106e1b8450481ff0a4a1c5c27688ff1892243c02984631432222c3bb8acb14ba1adc5e88a609623298414485b0959713b438b8aca9613295c4fc86f708f6303a565c3b311fe068c56546e194be297427482090dc2286458446e1906e1b84274820914c20a242b5881f188e0f0c4d58a8e96131a0453182950ad6207c2d883c3049128262748209072629742748a61158626ce1e18a61103e300452c871b0e59213e2f583ab07260f04427488996f62962427cb1314b120ce1d5804b13e62962397c2970b821cba274ca5d14c220cc274835d06be186c52b8a5f00ae29da419ca63146a26cc53145c38c5a2bea299c355092d13a652c89210a4a298458e8b090dca1b7c6198a6306ba0d7c30d849714ae107447f8a2d146620942748113022e177c4198b110b8626d415f8aa5141224344448afa89d328645308c3314c60d7c1ae84970a4a296458486df0c36295c20e88ff104a1f9c4908b1d0dce1b9451b877d0eee3144246884f091a0a5c274853314bd314652c88f108b530ce51a8b0994c230cc53089b306ba0d7c5848a5e9867298c1ae835f1612297a58ec35314c628d44d948f98b1e23e42c048c99b0630ca463c8c9163a231a625c3c11069310638d841c8bab28145ad85d50cc530ce4158dca965f2cbc5bf4c0b981630cc1a48a6086cb0d8c1b281b0986730cc3408a62987f04bc3c44c39804a299a61bca1b063530ce1048c0b14c20d2c1a6861b14ae0d245318a35099e29645988a5c9817302c52e828914c1249e1d38926985f0e9c1e0839e984b133c52c462188f61882611c26713252abe5578a609817302c53083a6981708241ca4c01851217fc52c83c1187d2ffe0a6856a97ef05c42bf815f057d16fe41785be97d70f043a64b3185122cc24f0c84113c12c2e43b85af11460afa1a8c3510506114c359c25b1755098e010802314ba0a242268263076e0b222a6c4010a9905ce35981730d5527c635a89f10d5916764d6859c91d711ec4754a9387e60fc452f88411551120e52c864d09061902418ca59090e193422d46599062196458546bf94c21ce440f403d815200f435f43b389da23fc38b85230b0102de3408a92816b02dc05a83b3189d0896112830e8e5f213c3af433d867a1cba1e4ca5d067209b41e44bd396fe27dc459499b93360afa5e8c5e50bc60ed243ac875128d2f0e0be8c3c81872fa40618be6864709b419c832296d323a423d89a90fbd2696531834916d11d2650d840105bd1bee4748a01134a1bec3a44bbb809629825ceca6106ae15aa5c9c3fb18bd24a652b88dd099604323aec26f12521d725c8c42712552e3e1368b8e82eb06ac0ba86ac96fb04c409686548ab7142426988e90b1211ec37b855a95f7142c47f853895670294636838283e72acc0f947758b821dd22f8c5f1038520ce08788328ff7086c5f546bf80221fea239c10f08e510ee21d86be8b9f04cc2e74a278dee289a3afc91d0ebd042e0858a5c8a07140c52e4345868a298216ac28905a9133e28484ce87f30fe453140498092297238fc71f15f51c764dc871c965f1c5c5974b6d82622df2304cb6d14bd15662ac8a6288bb182422e49af85ea066c053806e91cf215c47347fd85e61ff20fec9af03f922464488a5e8d9f1b3c619450f907a143a3aec1110eb92b265648a62803b007400c8176803f008c00f8176971f102418c4029859a00a43a34b578fce0afc3bb8a36968f1dac52f85a903122ffa58cc3a70e952c4e37b89f2961b253c5c98982961726d43bd4af99372243225fca610ad6207c25f8b0095e31dac4b649f18316286c4e983de83e707cc0fc8b8e93db27c44f64acf8b9a0e92566c9ff140229ba02ec08f00ba0a0a1f0c3e114ad) (ReplayFast.packedGroup 6 0x1ef455182e708ee1efc5558df10c7617d432983d680f3199431b8a6314c20d741af861b092e2ff405588f7120a248460585250d2601e452f88dd094e1bd426684d708fe1bf42ea44a7934629645f38c7d0e6631b40e140798cca2acc005863714c629841ae835f0c362f9c213880119821e6c5c88cbd15ba149410284e91816009452c823b085610f40558d9111ee24146fc8e5f1d1624842fb8e451c6e375c0fa8a310b9636744b387b1125e297c55188dd0bc218e41f98a0500f2198c2e981b100ee129a349c63714c629841ae835f092e1c3c3328c7d0c362f9c5fe8b9109d2302c0128a591bf2397c74585f71c8a38dc6eb8c6d0d2508ee5bf8b2f14be1404502810509ae182c46e82e904760a5a349cab30016109c4d1880119821e6c65e8add1b221ccc2ff84cf13522cbc6bd842b0f4e26fc3d58d9d1b621ec44978aa30cd6070a348cacd03c5055e52c871b131e263437883910fe61f9c243815680f3295c03c86f108ed1996530804b14bd18de1168a5e8bc3302c3b4895116b602ac292861b14ae0d6447b89050de10dee5a68a6086b3295c47487690fe611dc0ea82be805b005c0088a6306b20e72012ca61004a082458883b70ad50096274826d01560cec1bd802d004a29822ebcb070ba22c122e7c46f0c51172e3d48d911b3916be02883c10e8d166e19c808504ce26f220cc4270831150637a84d7140a173a29bc0f100fa03ba27fcc8717bd13d63488693085912fe21384af8a162fa212bc28d04ad11c64908353146d10561e18bfe881f1c54407440d80ee18321e9cb9b14ad0e4652b862d0a810d5e115823514d90936490891b08b1091e48e892c848b062c34082148483297c41b85ae84170a2449341ff8ede1d6c5a441cb8c9a12ba0dbccd319d1059e2eb85ca82b335ec15140e98e460e42012ca5d06ae2b0439c802507a502ae530840f0fd6298c0b3835f06ba125c30d8c5514ba056420787eb14c6059c1af835d092e186c52b80ab141625d450b84eb01d208241448beb0512103c2ff87eb14c6059c1ae835f0c36295c24b85250e3618bc60587e712420564104820503fe07d41d583870752313c415824d129a28942e985d1143629741f989c907ca06dc22981e9187103a62ff85e30e36306432187290c9e1dc45478297099e139c516863681571fac531816706a6103c2f1835d06be186c52b84970a4a1c6c3178c0b0fce397c5fe83130d4a029400589a317ce2004660879b124205642748dd70412260c52e8d910786072c0b387eb14c6103c1ae835f0c36295c0ac820903fe07d427580ab0cfe03a452f41cb9af60a24387874d18da0eac2ff8979162620ac65e824d15ba25343d385d10f561bea074c0e905d2240a055c8e30b8211c45f980aa82cf218410284e90fd629f41f9840f02b2302c104852514ba17ac1d5820b052a207c58184bf0152028c38d81670e360a54581824114fa0fcc58a84f5048e0bdc1cb87350c121fd415a8a5f16ee1b9c43181a10bca190c2f681cb0489059e6008167048204c40b88415091a10343d785e082cf297c418872914260944126866512de221432187ed0c2e2d7c0b386ea897f297410582950412103c5818159040a1fac6058a57052a207c53e83f30e363004504872904a20934548896f110a1fb452f84cb0cb9091e3d2871b005e178c0b98957100a1fb45dc420b84122974207815903fe07d4436820509d21fac10480f91816218420781591bae07fc29281f501461c6c5fe8a7d14ba17ac04c8e5f0d4a02940058df90bee391471b85e304160bdc29b894114fe02ac52f8dc71af62fa43738a2d1466012c14488d307260e8c4d9880118fa24ac5818c6d077a330465e89ab10e2190c39984ff09fa1e6c56e85f50a860c3450587a7170212fc2cd87ed10d2041421581c30d5d082e2f1871b0bd60eac1f9820b0cfe255c273896b12b614e448786b512a2253c12684b88417178c38d83f30bfe13ac144881f160626ac14b87ed048e082c3b888c5144a1ca4372895b02e521b652b85eb0756300437b8a09173e21b2504c7f114bd21b638a8c01051220ac40f8b030ee226ac275886d052d250617b8a9d015521b60898a5f11ba0ba405548618fd6082451e8a5c90570afc4788b1307ba20d23f5c7eb1082297a3f5ca351236288c4fa8a5e8a6f29f41f982f701561fd4304886114bd13d64ad896b0a6e2542207ca5f1865056652e81591776297a0acca6102b22fa420780a91412029c3098a63146a3a242748b6f1c8a37e45ea8c470e362ff418986a5014a002c72f8c0b0bee24846eb8e370a4a31f44008cc10f3636444158a63146a1fac27a8734905735ec3878c6d125617fc3998703106232f45e98add08561e9c4df87ab1b3a36c43d8892f1056360c0e18b7d0fce284451b463191b6234c27e44f5923213d424984aa82b32824530840f0152029c3098a6312420562207cbd5188e1c6c5308a091242302c10482050a4a07d452b862f14ba31542078d7b051218c452b8c5314c228241a98c4712422f5438d85250c5e0f0c57e46318e9a0eac5898621057d103e2928a0912422f546238a6114ae314c1a9871b0c5e103c1e18afc881f295c5ea85250412302c2748dd7141224846238a6118a60d4c38d862f1cbe31543f38631146e364452e8bfd06261a94052800b17ce268c4008cc10f36))) (q (q (ReplayFast.packedGroup 6 0xc4c5fe85468deb0294378c00b19821e6a138ccc119a6227a015ca5d06262ff452c8051067209c401546b58de20a2c35a46f186262ff402687a114c11b8e663800b0f3a1e6c3608cb3197d1ad635280a500160034636839919821e6c3d38add007a24ac65e46a387f62f3a1f1c6a307c51abe314813d08b511062ef84408b5f060c61e44698b5e2972036c46900d901ae03581b28d2723c4595466f8f262bb2332c76114bd0bde42082f68cc7008400c821f0b4e01d40be83c68c8f0a042a146398dc624ca31bc0a31201189e52b847b15a516fe14b85c50b7d188e5308abc8c43298c3388841138518665c18d910f1917c63c5801d803a199c5d945e194c2054c2d843a18e4617741d0434394c60fc41a145d591fe03a22e4c6851205169650c8b3e8af30a240a58c2e893f298c24f8b25158915966118a5c8a8326a40bd45378096309209dc13b0272116a292cde7114237a21daca5900a20ed226acd9114ba1eac38744cd93120fa2254c5770af217b2077c0f3008e03ba253c2dd05b511de25584f284ef21cc036420594ba099c1024271884e2f9c189853717f907d60fa8a6084771c8c4034209863e1e0c2778a1b0d550816148874683eb0e642138be706262ff41c186f7014624040abca5918fa1ccc27f411d8f862f8205fc89f19a61cec6634079935a1042020c83714bd00960208025146a02642928ab4804b01e40128c0114c1009607c86a5014a002c01280990e2a178c0ab8a5f0ece081403c8a7d07e6010410486f509ae29842f583930096222c48483c30c8618646044025996632fc3cd80990e2a00942f181571816297c3b48d7b0ece371c3b58a631bf2010403c85f71c8a38dc055833b09d2375c10481f514c2397c1c9884f0512012c3fe888b07861694495882b100231f45ba85ed0bea23943998b7f05de1f0c029842b0f4e2ed411d86af17ce030c3c480bf0c3626dc3548299023a331a0abca5f02ae35ec387820509d201e453e83f31d1603e435280a5001637e40208025181638dc6eb820914c2397c2f5884f0756012c445892b10022c142fa85d1197a2dfc6608add08561e6c3d389bf1b8e172c2aa87b305ce1efc5558df11bbe2d446d88d9d1b21055e102807914fa0fcc04c80411816082405588e314c217ac42783ab180227e437b847b0902188c325864f14be18e448288f7123229bc1748b0a81332964530804b14bd01065308079041217ac1d5820502ae29f41f98a6314ae02ac47b8905014e02a46058a5f0096296438d85ff1062026451688b1117601043b48b050ba617345858393055613f41e18a43170901060558099117622c451686d914c2297c0258a590bfe1c6c418873318fa371c03c82090bd60eac102815714fa0fcc4828c0b008220cc2e88627160a192c3278767057e135439386028133298452f804b14b217fc38d8079041217ac1d5820502ae29f41f98c0b0a4a02642e88847048e12a41c9848d07860dfa04cc02514c2297c0258a590bfe295c051871b10621ccc63e8dc700f208242f583ab040a13a40ab8a7d07e602ac47b890517fa2fa460585f71c8a38dc6eb8525094e247448f8b2100821da446c8919013224640de4099960a0ba437585cd0c2e0a245a08b0b04ee2c0c138809884ef297c2fa8cb3084e31f44008a590e66371c6fc8655057e2e445bf827708ee08ea253ccb3084e31f44008a590e66371c52f8df90bee38dc0f1817b142619542fa8b9116fe09dc11d8769123212045a140998ef62ca2020c15714c60814274807914fa0fb46598be9084e200410485eb0132298452b80a317fa37e460580250bee391471b8dd707260a241d183bd094e295c1e083bd075e2e0402044a797022dfc11d89b30be911de48c8b428477109c35280a500162004660879b0f8610ac21e8e5f1af608ea13bc4270d4a0294005880119821e6c3e1842b087a371c52f8e5f117222bc43b87691af608ee3578c6d0be1055e1168a5e80f318dc53182770cca2acc0058a590c6e298c055852514c20d741af861b17ce109c5c88801197a330456e879b14be01e446e8b7f04761bd450284d708fe22ec2a08b8880f310ac03c8d7b02ad01e621e8a5f00f20f0c31b8a6314c20d741af84971b22268c6fc8bfd0c362f9c72f866518fa29647458921004a302c2748dd7041226fc2e58d9d0e1e0a240ab8db106f631b44fc8b130e661fc42fa8a130cde28140e18aa284ef295c05480a70c2629820abc63714c629841ae835f11c601e41e1861b0cca29644908c0b041208140fa852505120dec3108b13161101e6332863714c629841ae835f0c362f9c2138801172202ac52c871b1bf2397c490802509d2302c29280790dce1b6451688b1117609dc055863714c629841ae835f00f222ec45888bd145a1b6437386e50cca186c5f3842710022e4447b890514b21c6c4908025067608140fa852514be1fcc0ab847f0aca2b7a0abccb316fe11dc52c871b0bc6306456f8bcd1072055c4c08053000a296c13782b5058a0a5c43783f305ae169c2e44477998e178c56f88390d52055c4c08053000a30fc13782c505ad09de52f88f7120a1fcc23b84d708fe055437e85650baa116c3238277057e24343b388a310d511de559800b19821e6c65e8add1b2229647458e371bae2dfc2158dc7087a28c42e58d9d0aaa259c5a88ddf0fb2) (ReplayFast.packedGroup 6 0x1c3c5d3439b94c20d4c1cd45458676014c3b945378a8a397c34b416f804a33c2087c10f022205ba28fc84113d513e66638671114d13761a98bb6893f2e8c387444183c22cda0c8c1910a9d0cf64d48ae711e2147c15f432f8e1a375c6ed4319895632cc3e1427f9b0616fa101c0530bd907f618c8ac7063d06ee48e894a8337066c4e041b39b0a1b520c9ca1109f106463378a5e83031c5c42941498302168a038c0ad030e01c2091c70f14b9035606a8a5c822f03ac3a340d18e662ea45e440598d4a36446cc4031806201640ca8a630e0601640c981910e72080c52c83c10ad9016601887bf00b203441a681230dfa2962068c7bf0cee06cc24f8a5e80b300c43df8677146a009402c8a570a6e297a02cc011001a05243818a588063297c400802514ae087c3df8a3502fa210402c88d90c722a4c08b8031051200e40dd880114ae1efc51a884100b2236431c8a9302fa087c0128b3b14b2148c0fe833d0e6a241447b828901a21d8c2da89a9123627d42068aeb12a506ee10c815104fe06ce1a484050f1d045e4008a57004a087c59d8a590bc61efc4008a57043e009459d8a5900b2210446c863904c2148c51a8289022e285400285ff0e2a13743494117946a11042de40d19082236431c8a590bfe28d439581fb0b5a148c39484db022e16f202cc3a705121efc4008a570cc6087c51a817d004a016434087be80b32a4c5e1844d0842097412d80310bf200e401f832f06620344398828313822e9402c8219037606ca37dc2d10df5034652b821f02fa01cc06883c7004e2d8c533480587861d2a400ca5f1002012c52c480187321efa3ffca5f10922f923b9c26105891d662e08759052d09965a782650ee51a1e52c871b0bfe1ca2230c72b0e36083222ec72b0e51045e52c85ff022e177c22e86870c86185c230403982a600e23f9c50b11c62cca3f8c341076e0a2458c439f86920e7a3f5ca5d05a60ccc16647d982160a62068ca57043e03423dfca6303060a02281c0530a051ef652f82e90c05109e2138bdf165a2ab420c41498292087c3ff47b18f1605dc5e447af97f62cdc28e87a983c21c2a3d1cbfd1346278a3c6cc6d06251e2663684ce8bdb01442f643b594b208dc1da4783880209b4339460b94b2182c442416f938a1bdc0b7475f8dbe1b9435542e594ba1d7c530891b12420a245308a63031229742f0856b02a20e72170c8ff18990b6e16d82e50b4d0b6e16d82e08e4f1c9c47847798ef2226c44c82be8edf10645e441ab833a06ac32e475f94c20edc52e475b8d9617ea385ccc717911bc62e68b0e8cb7263c32d8b3486270c4c5ef8b2d155a2ea2371c1f502ad1ad66368733162d04763cc811c8baf175c53046b3981e2972354c84916391a966d98b508cff36cc5a946059b661ec22e5ca310b9517265188d9e8b8b26fc2e545bf937e367a215cce7085514766738bb08a372acc65f44fb95663302005cab3001502960528cbe89eb029466044f3814a002a221c9790885133e4bc86a8886b25e465e4427884e10d225fc4270d490c4e189843486430eac1e1874a8117022c0468b4684130c8410441ff83fe0a5a05ac0bd0b7d02c605880b4892b2c2c52f4351894a0d42239c51d12510e6651a8ab8867b17fc38586ef0dd50a1e14386b2864b2cc4530428b847a0cf2140c91314c500f6145803c84ff278453140cf819e295a108c0530e5603ac2bf41139092172204cc4e70cfe146a02bc27f050100ae04c86d9017e35ec6368383014a015c0ab86f10226026436c8057017e35ec52c8c6d0706055c192802b14c6062405f8d7b14ba0844530828914c60d24557815302a20e5a192ca791256109c4758be882273084089892b064a23ac52c405781322974530805714bd084620f8a5e813319ac04c871b0a46204204cc09914b903e63d1884b0ebd00ae1088a5914c200ac52e804b14bd00ae530821114b2052c1cc8801062603e45fe8a5d046e0a2401543998422298452c8cf115661bc466083bf17c212ac0be894684e3246c459421184222ff418986a5014a11cc3718cc718da1c0c1cc8cf104e104763cd811c88e72974530821117fa0c4c35280a510021bc4239802519e20efc5f0811302fa151c4a38bfd062624aa239ca6104222ff4189870319e21a940528c6d07321bc41df8be1022624ac118814b0929084605f8d7b14c21bf423984bf0146052c11b821118da08a41cc88eb064912fe0ab8c6d070511ce5598cf10de233041df8be10a8e12aa214c7311561047608e83be84e30efc1388be083eb0c4c3524113998232f456e40bf94ba13ec6368383014a13cc52e84fb004a31b41c180a5001607d427d8c6d0706029452e86b50226298461d8a5902ae1c0c3788cc10f4e09c405f8cc702a210a20faccb3197e1e6c3d387c30732109c25f8be903ea133c0528cb3197e1f0c2398a60899f298c51a8681016e055c267814d046e2984144802a89e72ff418983990de233043d387c315ba32cc65e84ab043e2ff4189802514c22cec49544ab998e1b040db44739876055a214c189080a027c2298aa6822713ec5318a350de619ac29181130e2e10a430384730956139c27a8aa888e7298c2918a350cd6205c42a84f2822719ac08986050b8a11ca37eca35081f1bcc3358523081d1bee12e842089f731b41c180a519e213ec37886e30732)) (q (ReplayFast.packedGroup 6 0x157c03d49c99bf224b459b87f0938b0a24482ca610296312c482881e937f2fb449649bd96ba242a4d9cc7d1bae2f9c5fe87a3086616f42aa82e70f921bf420b867f12162d7455587b182c21d8c3d88c288017260400549ad8a36002a4c0c80709f523f63c684fa8e172f043b146ed96ba1bb234bc8d7088316d4220870b0a3900860108697025d228e6eb85e710ce2354194879102ee228a38ec8fd0e3912466eb85e710ce1ec424845158a2a1a524bcccc7105916e62dc8a5892eb16242714619836618621a7c34f05e60a1a086ca570a1604323dbc7b7152a18124b7ca5708a22e2a3dfcd9111ad19e633c8ae10e591bb648586ed0f7d25ae0d986191bb5259e52b8701104d256e4b882ce92a71c8c285882b104a24be4788acf057d22ee4978a5e8827295c3808413117524b655584490f921bf449684168db7395436d43d387a6295a4a5c5b50f5115c654785709283041434a80b49253297c15f8767125124ce5e28a5e925f1d9c4528346925b2d74485867e925735ec5cc44c9823213220e5c4750395205e0938133102d1e7e72c879e8db7396436d47039cae1c0a376ce570dd9159e72b85669217395c3cf48af9c76391a2e4cd850b911bf672f86fc8e0f397c38346dd9cbe1b723b2cc2d0ec9181630287648aab15543b247b3985a1eca3dbc6050f6d10d621a8adc91132f2c56e486997b237320b4c72b02d222ba1e2c3c514b917e64348a5e841b0834530425d84ba17e2431c3b71111208e4318a60816308f405846bb8296298234ac82314ad131650280bd94ae297c46e84d70e02174441f80bd0d2a1aec43f84750cf6131441748958dee19ec4f98b8c90d721ac52f45718ae20a5a191c081064622540bc483f94be281441f890a9253297c46e865d008a287a01dc9c50075104e33886bb082503a624680e88397121c0e5482388de208a393c64b0c9e1c9a493c355077124963b084d090772abc71b474194ba121c23a862f0396264a03fcc6d196631fc52c83e30be201fc329439188ea0e422eec44318f913c61e183c109e115c62ee85708b33298c49287408ab31664531453394c6283c48d89f510761562106c863041a14cc2b5492596461c62388ca5f13ea1c420e5c58b05b2072a23bc26d00510f4e26b83d2862f11dc53141d394c621044fd891b0e8907460e881d3062d244e205848a84e3298c4fb8270899304c433884c88647100404083228aa308e462744c98bc61c8c2a844c594ae13242624045808a297a487cc7d0831242650d8c3091830ba45e640ab81562cea38fc9b90e3d1b2e36588c0904b23fc412488987860f0444449059242284a45ec9bb1179240e1ae835f120517c66598c6d198e133c2f881e492072704475c4970979226e11486f715311ebe52b85090dee209a24dc34b155d110e24b89008463126c1f441dd823e061408d41298436226a03fc40902fa08c409481dd00fd10ce6598c6d084e32ec22184330f5d238e192814b14c11ebe59b89bb19661ebc59b88bd9102194a45dc827057d22e66ed8697177922c666d8cdd0d8e239436883ba8af3239459b42bd869215e212ec3a70512097416882bc915f014c322420b8efa28da027c20b009d094e52c87230bc601ec2438252914f17fc0a6853c89c7138c29c48a383ca2fba429c8531061227e4188853173d226e110897087431a0c1d0488b9b2216f23b7cc7d0ede2962442c229104d1e8e5f387a314ad0f5e52c85f501aa0f5a436c86d14bd1ec665988d506521ec4436c02315b22882435cb97057d1ea661a87a908551dbe63687330edd21a647487f70679218e0a88b9c90c308bc1094855945228bc53748538e5629ca2ccc91b0b311e6671d8798909f23c42fd484b8bee1e52424ca89095a0a5a423c4bf02ad20e637484168b2329545f4425584aa298452e803d0512207c30980a70b210ec653083a3076120ce0398ad4905723fc429481791fe20dc62e42178146085a407c9db13ae2494491813711890c265f18309094520361e882be900f31b421348018e4205823f8c5bd02c11fbe53087d382960e6a3e7cb9305151efe33f84168f73376c0918bbc8f3b31b4189479b8dd2105a3c7ce390f1d10fe21f87ce8f3310fc725479594961f3a3c7ca4b1c951dce6f08df28ecb377c3dc47639bbe37ca3acc7990f3913ce279879a8017002c3cd47098f321e6a383ce890fa51c0e74487948dd33a2437446fd9d161f4a376ce8b0f2919fe74586e8885b01dc216459d946a298a26ec92109b9129e08c867e86830e9c2ce42db877a101a105c4a705b502ce1a0820a816302cc058410f821e295a01cc2930071176e2e685da8dab1fc45304443886a110a01ec00d00791af60a6880c8b7b16f452e4435884e10d2037c06f0505032e15880ca8c3f1f9c30f82be8d7315543db46a5924215aa33fc13118c5154635e85508cb728145ad87e70fdd176e2ed865a8ca7197c333867e81ab18ec29280d48b57304c2d58c1081ab194c383402399ba1b2c66d40218046008406a46978032006c06a467f964e05da12aca5f177629720a0c2550b4904f60a0813d0c5119de37687090d721cfa337c4e113e118e617487588c3f1d944a946198c32372a2f6ca050ec228922dfcbd90cfd16f660f849e80b3360c02c45b597962fea2bac141027a187a2b6c57517f901662e480588a9f) (ReplayFast.packedGroup 6 0x2e8453083c10aa20a241d8874d07522f8c1cd8e450ad61c3c6c8850b0bee38dc6eb89670866307c6fc87b300660f6c05a40339bae00ec52e8bbb0d762e8453083c10aa20a241d8874d07522f8c5f384bf14ae268c5fe879d09ea31b421a86f519e22f8421e84d50e1e364428589670866307c3d9856b104e37e45138cc719661e24114821511ba20d4490817b024e043403b858b073639142fb8e37017a012452e83d907aa01940da803303d20a6453382611326084205ec92d11da058453685bf0fd62f1c1308c26816b371c4df403b94be31f43d18a5917ce12fc52b89a317fa1e7437a84f50a1617dc71b8dd714c2237401d8cc706321ccc2ab8a5d1b222ebc38782f705ea37e46e380b507321ebc3f380bd12420d4c30985611c8a32cc3d48c6d087a070c26a83d3136615540b7892d0072200205eca57016a31443d78a5905ee0bcc17a8a6114ba0a2446e850b0aae178c60689c11606051430587ed142502d617b8dc71bf20bd452e870f1b22295c5f389a317fa1e7425f84f500760c646638a590dea17dc71b8a6119e22f8421e84d5017a24841a983db0c26391416089b3020a20fc05a40bd97ce295c4d18bfd0f3a12fc27a803b063233c45f086f5087a135417b82f305ea29844e08dc71bf2211452e82890e1e36446638a590e46178c2fb8e37181a1854581807b091a16c472280bd13650bde52b82f718a200ec6638c7d0f462f9c4d18bfd0f3a29643998baf097e13d418c8c6d175a10ac37a843d09aa29841cc854d1c8a237428585570f5e1f9c2ff871f14ba1c3c6c88dd708a224841e289b50ac2070c60f853b0ae21d8451289ff1402243439b8d7b11ae16fc302892114ae237428585f71c6e375c3b08a2513fe28044868a9710ca37a40b08df91259114601d8cc718fa1e8c5f38a5713462ff43ce8a590e662ebc25f84f5063231b45d6842b0dea10f426a8a6105ee0e642a68e450bfe1ebc28585e30e46237452e82890e1e36442ab85f71c6e375c606838b1436371c4ab85670fda1a5452a81391232070c47d8d7b0b7a17d446b855502c211422b3ca610826284a29dc5ff14ae1bdc23785cf0a76192c478858f0d21158652b88dd0a1617b44a043c58f5e13ac52b88dd0a16155c52c85e30c1623041e24451977a10dc6ed87c9088e1bb2209c32114d10f164908a590bfe178c530860b0d0e13743b8857085ef295c52c8a5d0e1e36443998be713462ff43ce84bf09ea00ec18c8cc718fa1bd46eb8a6119e22f8421e84d505ee15347228c6d08761e1460f8bc70b7e18146e38d9114ae268c5f38bfd08762f1c52e870f0bee38dc6eb8bbd1bb61dcc21b87c90dfa105c33f890b16ba111c60e886d0f222fbc2b083c485ef2f9c52b89a317fa1e7425f84f500760c646788be10dea10f426a850b14b2178c39188dd14c22974144870f1b22155c63e85f71c6e375c48d89f50226185454481e306a60d642098e451af610cc63685f11492235c3a185bf0c0a21a46ed8773086e1f246fc85668077295c46e8c7d0f46296439185e317ce12fc4d18bfd0f3a1bd427a850b0bee38dc6eb8a6103c21a3c6e387330aae2974444828900760bd44228df905ee13ac38f87af0bfe2f343f3845112420d4c3098e4505820a5c41f8761196628942da8a01186a10f426a8c6d03860f4c2aa82e70f921bf420b867f12162d7455581611bce035417c82fb1655114601d884505e60bd453089c108a10bde01d8df9108a0bcc17a8a6114ba1c3c63e87a317ce295c4d18bfd0f3a12fc27a8a590e6622246c8868f1b8e1bd42fb8e371bae33c417b89c117c210cc21e85cb07a6155422883531c8a31b40f28bc7177a376c3b9892c88a3298452e828914ae2374285855714b21c8c2f18c0d028a2c0c03d8487091a284c3f387ed099623242d48451021a1a6c498884e8077295c46e850b0aae1a3c2028a590bc60f7c404892103c623c434e84eb0f5e17fc50987e7057e267457b8a25091a17ec3b082e90d3600ea34eca5914ae1a3c530854d1c8a29743878c7d0f462f9c4d18bfd0f3a12fc27a8733111236446e386f50bee38dc6eb8cf105ee2f84219843d0b9616f42aa8c6d03ca2f1c5de8ddb0ee637e4496403b8d3a00ea347ca5711ba31f43d18a590e46178c5f384bf13462ff43ce86f509ea142c2fb8e371bae298448d89f5045a044c4f38cf10e66155c54481e314ba364444484130e1e2f846368433196610f41f185cb183e2f1c2df86050c2a0d4c72283591bf20b9c3e4856686b3246c4fa81e314ae2374285855714b211ec4d48919122217043ef8359133618440a145679bae2fbc4348ddb0ee62aac5ae890b0ace105c29b8e55119e371c451461594ae142c46e891b13ea078c52c855711e229841e5814d0c8620c41908a128ac3107c659455f926622ec15f447f94c227121e9c5bd1b210f2e48d81e314ae142c46e855714c20a2452c8b03028a05ec5098473104e1ebc11482150e561ca4417861112710bde52c85d114ae1c042858a6114be2374502882708fe0f4c2ab87e705ee24841b08a130c5a23c44d389a10c2a17645aa86790da62be217bca5f14ae142c46e85570e02209c3f38a0509ae296453082f712de279c32485d916aa1a3c1e5814d0cf20c8457343cb94b2176452b8a6111ba279c28586950e0211fc1c98145078605ec3f683cb0ac2))))) (q (q (q (ReplayFast.packedGroup 6 0x237441a8393125e24841ae81e3016a0fcc52983e500ee286c0878b4f0f79002e6e38be718fa002c4c08a590e66211c52e870f1b2200cc2fb8e371bae29846788c6d083222245f0843d09aa00ec17a82f31bf2270454c82210436039401d82f514c20bcc4e08a5d13ea0f6c1e540e581ca0edc1d783bd1c8a2f8c09a80df02c224b2072c2f505e602d206fc5bd174611045248cb3083e35ea05aca611382297414483930e9a01161af8613092e01343a782a114cd00ee52c873317ce211c63e898114c200cc63684191112002c6788be1087a13546e385e314ba0ce41448d9114ae23742fb8e371bae00ec2a688ed1c8a01140a685fd0c022a641748221043602d41e183af077a2dac5f1813501be24841ae835f11d6125c66388a7175e1cac03d80530586286c1f2819f035d037e54c821b0442297419c8a610512295c6068749147e09bc19582cb01be0c7a05ac21b044205345308a5d05122ffc3a680e507462e1c3e78be2808b298401d88ed14b200cc6e38a5d06720a2405a83c3077a0694490874904de011409482cb00a62b7a022ca61006629646e38cf10e662f9c4238c7d130231b420c888917c2002c21e84d5007623b42a68e45016a0f0c52e83af077a06944908a7d07de1d24137824d198e2ebc0d3815102a603f460682890e1e364452b88dd1bae06a40738b73166e16f42aa886114b21ccc5f3884718fa260420c888917c2371c2de826f0bc617dc71b8a6114ae02b46fc89e90ed624b40b087631bce37a46ed804504a22ef44788bc70c8619042b687848353298452e83c306720a245b581a9059506965308a5d016a0ef41d783c30a9a23b452c80330bc60ce41448a5711ba06941ae835f071e125c54c889b0a7a04a426c867b0e560c1439682030c860b0c165864f0c96285c1378acd0b26078c269810c834b298452e80b5077a0ebc1e1854d1c8a29643998be7108e31f40198c6d0832178c6068a7d10160f7c0f183ef198e286c5d789831312263c0d28a5914ae17d45f188710cf6001c3928705094506965f3884718fa260420c8889001633c45f0843d09aa375c09a8a6114ba0f0c19c82891b2217dc71b81a9176a10c459b85bd02c206920d7ccdb139106a60298ade834f33c46c885f71c6e375c54c821b033e2f8c66d8135166e16f40b081a59bf224b205aca610a9a39146788a590e662f9c4238c7d130200cc636841911122f8452e83390512364408580bd025e088c0a881a71242093453e83df0e96331c1f783ff07460bdc5d789c1092e2cdc52985bd034a06bc1098cb3045e2f8c05a41a794c2088c0a881530066297414480bd0a9a39144768a590e662f9c4238c7d130231b420c8889001633c45f0843d09aa364452b85f71c6e375c18d835d071a184c529829f0452069c33d8cb30e42110409a85bd02c206a214fc033092e298452e8289017a0ce4085812f14b21ccc5f3884718fa260463684191112002c6788be1087a13546c88dd716b2084c663822f047a2ebc59b85bd0aaa0c7452e870f1b2217dc71b897107de0c3c14f8df91af61c2c496431d81d6299a18dca61044600cc52e82890672295c46e8c0d188a2d6c0bd874b05ee270452980770219088e0198a6114ba0a2405e854d1c8a296452b889b0cf61c841c980e594b21ccc5f3884718fa26045308c6d083222240058cf117c210f426a8dd7026a297414480bd0672042c0978d910bee38dc1ae835f11d6331c5d78b370b7a05846fc892c807729640198a5d067229841448a5711ba246c4fa8841151200ec0a68601153216c451f8221043603941e183af077a064c195826f14820c7c1fd812901be0b2a072c14d14c229741448bff0e9a0d741af83d90746125c145832b114e0c6c04080e50c26299c1508a64807727d448d81e314b22a245088a610066178c52e8a57063a0f0c1db8b010326263c137803b071e298448d8b01131e0edc1e1884113ea295c46e86a304460004346876b0ffe21dc14b848314d5088e530815102a60ce424b828304460204395817903fa084c1938abe863b00cc52c89f51082246c0f18a1114c2178c52e83390512295c46e810b017a0e641ae835f06a60f6424b83b102a627045288071010219cc03b8299063a05e41378a390b520bc42af88a11152064c49d89351372245a1d8c49714ae0dec44d88eb0a7a05ec33d872b057e134c0ba8602873300cc52c89f51082246c0f18a8914c2178c52e833905121d2c1c98c4502f60bdc391822281bf039406f853c80772a2446e8a99113619ec15f89fd09a612b4288803a85ef298452e828904ce2a1c346422394c2054452b88dd1382125c529808102f201dc2d487610a222a5c09f84b48423297419c878304da2a1c5ee41a9886e1f2437e84170cfe242c5ae8df9155502f652e8047188502d66eb8d9114ba1c3c5f384bf09ea04743d585550bee38dc0b084370f921bf420b867f12162d746fc8aaa8093295c28b88dd09a6043c54b81a90f7900ee11182968067297c01d8be7097e295c4d18bfd0f3a1bd427a850b0bee38dc6eb8a6111ba155c52e8d910e1e0a241e08bbb0d7620d41d8856b0e9a31b4678839b174224841d484350aa239145f18be1087a135401989950cb610cc60f87b31bf202d2019cbe7097e295c4d18bfd0f3a13d401d8a5d18da10d437a8bbb19e22f8421e84d50d76) (q (ReplayFast.packedGroup 6 0x235c6e387630f7109565d4844084a339142fb892c849b17541d08136849723dc50141a599e20692119c47916e1088e391882a84430edc13682c884371c8c1b341a5834a2cda106c14d0e51074e41882be835f1c8c33741a79bae16fc3b280bd15561d8c6e38bbe834b1b8c63e8a5918da1ccc5d48bae817b0b9c05e41778aba0cbc3b9416784aa09c2072ca5914be03940058837098903f640289aa810b263c0b3407f86922aba005ca5d14be02145dd8a5d00fe0ce45308289010a11a41378051078208141e48a5f0016298c52b814b046e28445e881a512021a9422188dd145e28a4293897f030a226c1f0408594be002c042822d14c5021652c85e30016298c5088a61010a0e9c5f38c7d1302211c6e38a5f00fe2974144870f1b22375c52b8cf1034e32cc3e1811d123627d45f087ab11ba210424586d50d06102c7228c6d0e66106422085bd0aaa37e40d78a6100fe002c5318a5f034a27d448d8a110916062c0428a5d0daa29642058a29145e210452b88dd0bc60e9c19c828904661a8407e8177177223c42d68805165605441a58a39092e24f449b87e714e621420d7ccc70ede067c555844900e206bc530807f0016298c52f81a513ea246c508848b0316021452e86d514b2102c5148a2f1082295c46e85e3074e0ce41448adb113605340a8817711e206a458080930e9605a41a5849714e506be0d7860101fa1af451f872b130601ec0ba893d126e15d43f341af9b8e297c6eb867b0bf223946bd84910f1625aa0d4c93d126e18920d3c00b14c6297c508867103a506960058a6314221a2a042cbe718fa26044238a591b8e297c03f8a6114ba0a243878d910016298c6eb8a571c6e17dc48d89f5108208b413889c319e232cc3428683023a1f0c3d58be118da1ccc0f184190882037c2aa81a51bae364452e870f17ce211c63e8981001609c46598a6314be08b4678811d0f56371c52c884113861ccc3e18be118da106406f855508821a0c34285e30bee38dc3508df905ce069c03f800b14c6297c11682331082270c3508085123627d4530818b03c629642f18a5711ba297419c8289076e09b45c7820d1266053434941a79c8a02f455587631bb60d6449541a5998e1dbc0cf84371bf22aac05e87951c8a1c1c13183b704da105c21882c90dd21e2c16c890b178e1e3c5de8ddb092217045b4419f9b8e1ec452f411394b2379c6f4863b0a4a128c45588a5136a305a05bc9c10ac501fe03f800b14c628d452b86f70a1202dc531407f94ba044c4718dd71b22371c52b89a317fa2f9c25f879d09ea31b421a8cf117c2002c52f8621086616f437a843d09aa29743878c1f0eca298c5088a610226052c1e089f5123617dc1448e370a16237433e848b0aae28bc514874d031624141d48ba1104e08a437f82450e5608e41848161086e37e455587950e0e105c374890b16ba1e3c72285e704da376c3a08bbd00fe2f1a089c00b14c6297c4fa891b14c229741448a5714b2044c1d38a110bc61c8c28588dd0cfa122c2ab8a2f14521b54205819f11e20afc3f38a6b0bb617342fd89b50d321b244868a6f11ee16020cfca5914c220c424386bd00f5044e6eb8d911b8e295c4d18bfd17ce12fc3ce84f518da10d46788be114b21ccc63e843b0b7a1bd421e84d514ba1c3c60f876514be002c53185f71c6e18840898a890bc61c8c0f28bc7177a376c3b1843706b22fbc3c88c1d0f2a1c1c20b86e912161e3c6fc8866816f02dc34084eb0ab2181c42b8316817b2d743ca80bc82ef297c09884d310ee24fc30189450e4e0e9207eca61074e05344a188a701fa0d3424b413994ae142c530828913ea23742ab8905144e209a087c761070103f6530849a81f715546ed816100930b9c2f384470f1e0122072ca5711ba145205ec90b0e0620e2024c5f7009102d65308017151900265068008809310fc02440718cda1f4438384170dd217dc48540498e0e242c3cd403b8bee3952019cdd714922e8c2aa82e70f921bf4211867f12162d7455581610ec623541948ddb02ee1a5c5de400b94be298452e800b057a06245308a5d0512002c1a483a714b2295c14088050bc628444a188dd12361d2c36a8b01087224f449b898f074a23c4269810c80170624005401d966e0074220400b94be00cc5308a5d0512002c5a5804b04ce0d14221400b94b2178c52e8a5711ba2984005851709d61bdc38a85ff009201c405e803b07861cb403d8643057e02d417a884501ca303449084dd0c2609443b882c10c06132c2b840e589d6012415f87670fce178c52b88dd144a16a415a84950f0e132c16f87ed142e04e427e8a2d12e502d652c800b0e2a178c2ff803b0786190c32884eb0092295c28b86f700e21cb415f803314ba080c05e87e7045a02d449088ed14c229741de83c306720a2452b88dd181a29f460383ef04de0ad416582e916d604a40f4846f045e092c07d8552816b2984580890903c500ee019803b05ea0bcc05a403b94b200ec00540bd94c20b941a98079181a284a038ca5708ea04fc2a9403b845a29842a6803314ba0a2405e8339021613ac0248a5711ba00944fc803b02a60394490861314a201c404080770532043c3de82f105d20cb415f8c3704c9039652e833914c20a24606874b188a284c17b89c105d6294c3f68077021d00ee52b8a5d13f229842a680490bfe) (ReplayFast.packedGroup 6 0xcb442089f5043e151c0048a1108da270c39185e312261f1451486a716020e545388527131e26244c5805b038206540dc8581081a02ec4568af086b3331c508846d0bc6244c3e28a2f14522c0454c8a71156e149c5fe872b1c6e1b8c3e1811d105a36445f084d5069a23643fb87e70cae092a1a6ca591af61c3c524807b0122121c2bc88d686831dac1c0432f94c61a045088841146a1662196ca6314be2104196868114c50cb65318a3514221662194c9a910622652193c289002e004c02f416394be18340b1849c863f0544007801310bd0c7601580e4863735ec38780bf0f550b764398a1d05050ade26082dd056d0c5e4368160860729843a5835500bd09561898a5918fa1ccc12a406f90e601ba180ca350c6d008e011850685ef32cc61a88bd0f510af665981f5014a1b8c3e18c7d14b231b43998ba9129509fe5f481e484e3109c416802b196501ae3958715042501a6034806a8263297c005883714ae2374096813110d5082e0058a1909be206c52b850904fe23fc17b80e90fce1fb41058a8e84d709ac52b40e581ca29720aac21509da1ac2072ca570a16295c52f84d70e0209c4530800b11ba20dc0aa80e5057a28145b6847e85ff002c52b88ff0b050bde0058a570e362092147c72b105509fe0058a570a123102135c1270721098e5ab800a8273238c09c424b8496150a129cbc70b7e1c3a018cc7d00622962123ca6107261d341478612843b28cc38e41ff8dba14dc20b41d39bae098a07ac22f01e906b65e3870f1779069e0ff8596834b08745ca407f80fe29820b3c6010bfa2662042ca6107460eb43a5402b8056021451a8167081e29620cac59510190416179825b06b502f653080a7015210a2042c02b14be27ec48d8085116502466e38ba3017a297a042c16700562964264802b1236297c4fd85d1034a115c048816714b21c8c04281d28123297c0d2802b02ce296425085d114c2180404883ab020a2662048c091032a05345308a5d0512250c1ae835f15d10696015891b14be27ec0d288b280e3371c52f87930ee62aac3cb8aef00e10696530809114ba0e9c0ca83490bd6054c0a883f107d502f63db8bbd034e02f43868c02827f0bcc12d8256812300ac52f816714ba18844fd8671020a17440488a590e4604fc2e88a590e4627ec48d85e31062115c40a413f94c20a2436a84f116790246530828914b22a24300882f0fba1d8409f86d5076e024209fca1106821af41294091829a180404840d188d61f7a01dc4450f3222bc3e8879f0dba105c01d8536809b025c04f89c0806b01343d0403198da0342015ca5d006a2984144816714be298c0158031034a0f0c09f41a594c200ac01a8a5d14be0a242e886f302ce29642ff8a0514c629840ca8715094e02141bf8871057e014c1b087670f420d041cb8151072904fe2e886f314b217fc5028a610e2a129c042813d06c21d9c2eb413d94b20afc47886ae82470bd4311402b94c2298c0158353006a1bcc52f8a050ba2129c0b38a590bfe0b9452e81a500f20c0a015c16714b225743608cc702ce31b41c1815709f606dc531803514c206b461a86f314be28142e884a714b20214091802b1b221eac2ff87150cd6371c6fc8dd7034a38dc20f813d1af620445248a2d14662e8c1238a590bc61c5408985f501aa04fc33b42478aaa058412841ad94b2021428086f314be28142e884a718da0e0c0ab85ff0e661c5463e8baf083204144188be9057e1f9c41f83610ece14c414b8199183104f652c8a050de617fc29585290fda078c15f88f1027a116a0d2c9a514c1066651d8804806b00d4530417f94b2193431f40f389ca1ab2050c2f502fd00fe079803e80cf375c6e38a5f02c21d8c45c8720806b29743878a6301420d4c52f8921069228140f1816714b202143998dc71c6e06646bd80bf19e237e463e803518da0e0c0ab84fb035a1c346c887ab00ce0694531406797fa13b432a8ba911122f8406f86b904a215740338bbc835b059c63e8a63014200d4636838302ae13ec52e870f06a6297c4908349140a078c52c80850e66371c71b81991af602fc6788df91bae069439181050caa2ff46c88ba90f5622245f080df0aaa09440b082630bea10ec4188be9107e20ba033c8d70876170c5f4403582ce29644ae8a5d0e1e298c050835314be0d240b38a59010a1b046e385f71c8a0d741af8e37033235ec05f8cf11bf2375c636838302ae13ec2558be10b8a1c8c6c8806714922ff45d180350aaa09440b085f51062053457441a5843e271a033c16711fa371c6788cc7095606945f0827f11ae01642e282630c0a24b201fc03f05ae019a050c24714c6028453e81ad05ee116417982f5138229c41358ae885ef059c4ae8a5884d7073408d42478312298a0cdc5f7121502860b38df919e206646bd8a5d14c60a2452c80a1029a054c0a8845308b231b41c1815709f60c645f089a50ba2297c5028e37017e17142f18dc70e1e375c2fb8085033639146c88a491746155449681611bce17d40c4864d07be0bfc18087231655066e1448a63008609ac3b58340814329741448a5f07262abc0a283c3140a1744123816714b2297c2f18723020a01ec417848d0141066617b8a5e806b06640cd8034861f121c03d42f7934a107a135c26b14c50ad63288642853f150c32c42658246069a131cdc700b2))) (q (q (ReplayFast.packedGroup 6 0xa3c0c7821f14c228d41d2805508be081c5088c8f0cce0d446158301163e007c1258527017a0e840c58245070e056c0ae839306f6023c4aa8a5f132a1aca1d0c8f514bd092e2b488f514bd081e3998a5880ab063c0098394807b063c53083a5043e0a3c6488c8f0312089c01e8013014e01cc4d782f50b46053c1ca824b15a21f1447684ef145a28cc37287e9040e0e8402a844b0cd2194c18285b687431ccc52c403d831e298452e83a10c2600f43998a5887432984144881f07410e96530814b07431ccc52c4351831e323c054897d02b614f21a2c7c514c50c060c7828f18760bfe1808a62831f002c17f8a57068a063c426834b94be27d457143458cce04c217fca6114ba0a2452b850b068a0bfc00588ff0cbe199c52f8463106e169217fc73314b2197c333800b14c2007c1378777031e0bfc17780530a190d1652e873314b229845318289078220841ae83450886012c52f428f851e1ccc52c43378bc61c8c27086ac801326e400443038312298c0c58a110b310a3e1478a6085ef213453142cb92362a42147ca5f051e295c53b800a851f323c1478a6314221a2a147c14b03120a3c0c4814b06ba0d7c574804b14b90a3e147804b14b90a3e538815d10420a2452e42579422095a13ec3c102960d142b5835d15d1085e10f821684af134438c424186660cda111c04b13610716573813c835305342ff820e816b0bdc265882e813b23fc24384ed0b0d022e28582228093297c41b801514ae073446e808b14c6283c4fa891b15c6095c4788049016a0d2c1d3814d0e96218c5c684750352178c580404994ae297c41b808b14c627d457181cd04ae23c448d8519000209f4147808b14c6095c52b80010606012454485108093295c52f81cd01161464531891b106e27d4571825704fa063c0c5853319e21c3c46e80e517ce00040928241009207145fe81cb01c6038413382ca809332cc6368383084e13d43e18be1023a31f420c84410b9616ac71b8a6314be1c346e381e50b922e8c35c84d114be1c346e3809d1b222fbc0d687931bf21574024430394be07340458a631236295c41b89f515c638dc0c780e5196631b41c18be7084e13d43e1853319e22f8408e85f70e1e237400a899508ca24141d589a910c631f46bd8303083217147228d910882307c46b8df901210a3e2e784d084fb00040a6882f06c211ca12bc1cd14ae297c53189f50a6614640c58a5902960c94482850b104e09060a5850b0452226c147408b802e004400a8613074209f40c48011002a184c52f8a5711ba073441b80170002114c1338b8506a230343b5808b15c6090426588f110fa20bc2978749145228bc1c0880304ad0e8635f8a5884af0bcc48d8a5f13ea004400a861314ae237409f82570ed62894266824084fb039400880150c260f0c4108a59136a1054190827d0312297c52b88dd039a20dc00b83a10cf6193411487050dfe0e941f485d30c0601dc0d883f304821dac5c243a194be24bc6068ae2873320945f840238a3a2cdc01184ce872b003400a8c2a8723149c291820e871b0a2401e8613103d0e1e395871714e10dfe2938523136102ae10f80ab128d0d9e5fc82d914b90d860bd886310690d661ae89c110690d363618acc865b0c844f943278e561c6c24c42f78a92152c31442dd8fce23c415f85d90eb50b1e44f8a58838b002c52b8837038a119215bca570a0a132c005883d0ed223a43d688290be50ace0bd8921103d0a3e147821484f30fcc44a42758fce29841318b01106a2b9a125c72b0dbe126211cc5b505ed07ae60285bc839b046409841c594ae214c0b141658fce002c52b8985038a22da0b1c12504d5057e48c872e82170edc5ce40038006297202dc1650bdd000e02d832714c6246c0e68a6314be21044fa82ed02c600ac0c28151065a29c43958a6314be073410f820f0a4e103411c884113ea182430683ab12f6174c0dc876903aa23643fb895104ea0afc13c805b14c628a4517800314be23641d5884113ea0bb450887450d0a170404a833b11ee0a24151810b0bd211e416382cd03d61f7c029875d0776057c3ba86110e7d058e0b1842e8473005c007801306da0b720e6c02b196631b41c180a5074e38dc6bd80bf07521c3c14481510756016c5318a5f030a0cb44208df919e227d400b800f043e246c2fb817b16b60d843e28a2f14522a644118a710a4e2ff4722872b0caa0c4c1a687c317c2171404881cd11ea0d6443a823909f2092c1c0876b1b22235c2198b3717d2030c15b80c105650d865318a5f108227d4236435984aa1efa125cbfd062613e41ac8bfd062632cc00e8b3717521b1c440824b18fd0d6646b8d90869b33c46598c6d0706029418987c317c229246c841cd9422298a02dca6314be05440c2832d10820f0c1e0805b07560e1c538834d0e56296453182ed1386178c0e6868502362e942e9807b091a26621a6c32d19e200ac65983c10a36061410f815100b62a645fe86e30f862f8408e8a590786298c1db8a710e560e1c2fb891b1c8a2b0c52f8df913ea331c50885e3105a244c5808d9109aa0d6441d834c86b3296452f884111b21fdc18787e680b700ac65983c10a360edc2fb8a63123629647228ac30786297c0a88185065a21046fc8cf113ea005c0078013043e0d6453183b712360f0452c8ac30786297c0a8802b030a) (ReplayFast.packedGroup 6 0x2402d85e30b7100ee082811b0076297c0518227043e021c0c488d914ba0a24012881f14b2015c48c835105b60004179825f050e1ff44fa8a2b0ed60ab415582a7081a26a414b80890ffe1d2c06781b9075e041a01dcd7b017e297c0438cb301462ff40fa80a5014e02a4293818900860bcc146825f11a227d471b8a5d123605bc01287fd128e1dac52c86e300ae078c51287c314e22f5c5f08c6d029a171401d8723106100ee0438cb317fa07d405286e30f862f846bd8dc704aa01644c78a59001231f452e87fd0ed6297c4208df9003e391415f85f510ee1ae446e88db11a60b9c5f4864707c606ac0d98bef0c32375c03387930f222aac451803a8237028c10f8189128e046a082c02514b9028605380a0810f00ac0724063935212c2021ca5f006f29740958063006e002c01a83b7052a208c0218210806f04c452c87230256002c01b8063052a010c1db835317fe04c452c826d010e01e44fa8841106226540a7837305360a743fe81050a16241a0a7c661116a05c2098c063052a0d4c1dc412b86a627d41db8063052a210409581190262224c10f819514b21784411804308a6053c3fe876b0c560a94154887716720d1c0cb88b5084a06aa0a7c61b0c4606840a7809f0622178c391875111fe23cc0d7412b80c60a541a983b914b204ac3fe816711fe0edc031829504da0d4c03c85e117fe208c021862308a6074418882cd0ea21c8c14e84b7020a295a0e8ca5911fe21040e88527014e295c1a5892f0e4618ba0e8ca590312053c0bc8a57111e0b1c49741ab91fe138a0d0c8330c45065614a83b882cf09b41db8063052a06241a988410c66208c3118453092e0c8a095c26d076e018c14a804305360b24031829506a627d4021829b0fa629641db8bff04da21041b985e30baa1c8c45a8645051e23c208fca89026e175208dc05706a102262e98b04810f018c2d983a680db0fc4015815b0cc616bc5fa4063832a297404d8167064e0624095821f076e0a240d480891062002408d811f139e1f142f0882300da0054031805b12b225942dc406d83122704043806c823f047c05c880f13ea210408d84930a3e04dc4bb87d4832b29640a5839a82cf047c1a98401031204ac44b880f13ea026c42085270152029c46680b914ba236c4698a2f076e09b41448411071a208c5ff8bdb0ed60a6c51283730a862564389412b823e026c10f818905e60bd44e08391017228d44c887c506a21f4c02b411f813600de47f833b14ba0a240d083b704da183c200818906a621041dc874b0bc2208c5ff83ab05360a7422989f51756245401b8513020a0bc446e82c70abd046e04d8353108227643c087db11ba046c52e8289076e09b4307874b0bc2208c082829b08a60d6a08dc09b13b22774200821f03120d4c42080b9072205440a98453112e046c332875512c60e0208dc52109a1041610f874b1046188c150861b0fc5026e52b8b67001502260a5839a810f0edc14483531042178c52c406385e604141a0835a80b7297c420834f170a1dac4fa838113161f9c318887680af29740fc82890b620a2405480a70c2607e4581891b00ae06241d2808915d231b43878527005633c402d83a707e2047c4af839f03ba07cc0438063013604aa02dce4514be1cac39688310bea32cc5fe81f5014a1b8c3e18be1023a09542e58dc71bf2007c71b83a113ea17dc6bd81e300b21ae46c882e711ae1f245de817715562d7402d865518fa29645fe8ddb0f26375c5f788ff073209fa02dc5e7119e395436d81fe80af06241d281f901122ba41768c6d051202a405386130a4e297c4208a59044e00ac678872b15fe250c5ff8601082a246c2d8807f028a0e8c04d800913ea016c52f817b13ea078c32a85f71c6e39146598bfd03ea029437187c317c2047412a85cb18fa371c52c8df9003e167c1158be300ae23fc6c88dd70b7a04d40b082e715561f245ae890b03fe395446785e71bb606b40f2868511922fa202bc9f503c605ec00488410e56015c4e989cf140e1aa426d88cb090e236c5fb857f14061dec1e8405b82ce0a5c2e986110ec2046c1c085e51312262c03d8487132a06ac43b88db08ce165439f40578b3e27d400488410e56062458683b1131626244fa88410836147c02b805a81130a2405480a70c2607e429382f30482246c03f81451756297c4fa81e314b20004417859f02f62bfc179872b0ed602241c089490c22065419d88ff03a1065652f89f5001221041d8898b1312297c1c4841b140606540d5873e848302a4053861303f209041e1839284830eb405480a7044e1cac0bf8a5f074e27d41d183ab05e6005c309884114b206240048995170a099c351876b05360e0443b89891316119c003871304821b821d8ca2913b2136c50143ad8152029c30981f90bd50e9652f8375946a0dd21d0c84111b21fdc194437593ea2844340891b0a3d0d461098a7102a2186a180c8ff14ae142c22742e585ca05ea0c6cae503190a3e52f888f0d11092e5318489159102de10f80b6848b081c2918cf0840f29643998c6d0706055c63e8441095e10620b5c16b10f1068652e83b708ed063e50d838b013e184a0aeca5908fa1a1a0adc21f06e20dd412d88730ea60a0a05ec289136d015663e838309fe29642208591083100f61f987f50342182200fc18f14c200f4001803d14c6)) (q (ReplayFast.packedGroup 6 0x29d432485fb160a26d44dc834c85f710f43d542b59416106a152c453029d00fe328803e8337375c1db83bd04fa2f8c54540299bce1c842fa82fb005219241ee418f8f1e212c0cd818e81a70de406940898342298200cca5d008e00640058089007e0f0c15a4221844229720bbc17714bd007618e8cb3003904ce09985cd05b90a7e52f88d9043a20dc3b489a9112218241478877160a223419e85cd0df21bbc594829f08c5086e3be82a48207184c14181410002286c547821b052d00160028102804f006c013808886030e9c37d411782fa265c53040ff81da045a063c0ff018d0bb602c86b885b716fc3db42cf8d961ab20f4c44d03d22d82166c555152a1ae2065c2af019500960128a5c859738dc555843704fb391471b85f704f90b1e636890e803b31b4213841900390ade52c85e317710ab663e801f09fd0aae2da8c3484f3301400f8bc8811329741448088826309e40984291945a0e2213ec7c9137a063a00ec82d0039010e52e804280930a44024427794c2062413e4257814e005413b41f380260e520c7c25703e61c1a01bc211006e063a154c99b14c50a9e01b892c854b17fc2b8409d8e4602720adc02b02b501be30d806e8217042c53040ab82fa02aa0d2c17d03490a8633c8a58829f06240a7429d856e297a07ac21f01e90a1e0c1803707f90a060158a9e84ff00ac550425384a629720d6c1ad14b909d60158cb30a3508e6659823884d7047426a42638d960cda12acc6d04a9095e12b841681cb0c74659851a805700ac072425f81ca32cc5f384bf0149095e37480370cfd015e02b8a6284a30b2c531424190aa298a031c06314c508b612b8a62823f047c53142119422298a0ffc03704a107e648d8a62801300245314033806e00ca0f9c0370df907763888a6283a3212453141c78fe6298a0dcc037068506ce01b83e4835f1034531402d806e00b20d5c0370a99068e01b8280834300dc4d2419593da298a0c9c8e714c505fe01b83f882e300dc47641678fee298a0aaca8914c5053e01b8aa6829300dc53e4147806e202a0a0c037071504fe2cf8a62827313445314137806e0e72098c03707cd04ae01b83de8253248c531411b93aa298a087c9cb14c504363418a62820f1a145314105806e0e5a07bc84114c5022e48d8a62810728bc531406d9452298a02bc91b13ea26a43fb81e3133500ee5de88d71b2100de5308a5f045a00dc0c4803b001626c4053838d14b900ee02b806d13b200ec01b81890296020c1c381c706fe20ac47f8a11043e05543fc82bf102e297a041c06d13ae273402b88ff109a13b401b814b14ae142c4f387e5011629741e0837b12a2253c2e680cf0c5a1604395806d139a00dc0458a5d13ae213452b808313ce1f940a583c106f6253c2e68189042a08a41358b8c819f1ddc0a0408b806e01b40a58057109a295c041850b139a28bc51488ff09da062429f898d131e16043958215045209ac232408394ae237452f406d806e213447f806d14ae29dc52f406d83120dfc4628a5d052a09f202bca5d00ae00dc1e0806d14ba00dc0258a5e80db051c2214057806e29741ae82f307820a4419c805104ce0b3c02b804b14bd015e1e08189029615443518129153100de01b8a5e808b0a241e18b030e9a0d7402240378076296401b800b0602276440d4037806e0a2452e4037845a087c01b891b0312296401d8a891422015c1a483a711de250c21c819304de04fc02683510116117202bc22d00ae089c10f803b14b2178c0c489f51082284403680a3009a084c035808314ba0d7413387fd045e08f40ba83390d461dac59c8b1b068e03dc066406d806e27d448d81e3007629642f18a8914221c8c045806d010602a40538613019e105418740cf9236104c4cd408b8e46178c4fa8841142205d40458337026e06743b0876c81171c8c2f189f5142205cc19b817509c206740d185850cba12344924057843e062417982f5009a0d444e08057041d020e52c8189043e06a401d806b00db27d448d81e314b223c422d8a890b3e20c424687e7021e0a5a033c7e108c5016e1d3806c80870d64622403b808600ec48d800b141e213452b850b0312016c274806714ba0a240418a5f039a0d2c53b8049138201fc1b08263011622144c8408b801623fc52b850b04c60e643958885042902262268a66810700ec52e8a590272297a033ca5d0076019c52c813914bd019e02d80ad008600ec48d800b11fe283c52b850b001225d403380ad12ea0bac48d8a0f024a04cc2ec8b7b131e26d44bf877d110e20bc29c84f70b9a24bc2c785fb134e16ea033c08b04c5016e021803b1236002c507884d14ae062402d885914b2019c04182f514be0d2c0bc814911ba21f403b8a37131e0432033c03b0312016c42c8a5d05122964021891b001623fc507884d14ae142c044818910b2297452c800b11fe295c285835d120627044ba84bb08c2107413187e70bb22dec4bf82750c6a019a044ca5f069629dc02486231382218c25e84610731019e443857a80b700ec00588ff14ae142c51a8a9b14bd00ee01d835d06be186c05083a5016d00ee01d8a5f0112297c1ba821f00762cec00a82f30022297413381890d460a3400b8a59064e0024113820f093220740a6823512e220c402d806708b502260508375016d019e1b983c31382054c0bf815114b2) (ReplayFast.packedGroup 6 0x146c3e18dc7135a36440378bfd00322ecc01f8c3505f5010e00286d90bfe2974530864907ba010c4f9407d824a0464093813c80df364465989ad1bae0af4018843d09aa04d42aa886d03d500fe6eb806f14bd00ce5308a5d010e009c0058dd719e200bc10f803f1b22178c0198bfd1322297c0a68831003201be6e38721026900ce659851b0f862f846eb8255183e371c019403f99e2021c659851b04d500ce24f8554805f055c6368382804f297c5308a5d0512002c025827680371004530835302820bcc17a8a5d076e0a2431140058016006c0c48a61000a06ac01682f5138229745748289021500160438cb318da0e0c05284f3003629840c4800b043e33c4002835f06ba01341a88ae917fa1cac0a6814b04aa0af441883bf0b963644013400594c2006c52e8289010e32cc6368383014a0624678881f02ae1c8c0028831006605440a98105198e178c4168d9104d6009c12a8b37005e2ff2019c01b14c2297c52e8289103e1c8c002883119e2021c6598c6d070602940ab87c317c2047463e870f1b8e002c0d08e37003e375c6fc809716062ff41508255175217d42e5813503fe05846c880de805f00645d94027803633c40438cb318da0e0c05281570f862f846e38a5f14c2068471b8dd71bf200ba002c027123a247c391801b19e2021c6598c6d070602945308a5f14ba0a2440f81570f862f8408e8c7d0e1e06240a483f31b8e002c11385f71c8a068471b8005043e37e4300814d12862bfc20a8bff105e0ba404b814507462ff412a8ba90b96178c273807b1b2216f401982cd1af60564173876905620abc39a87d7148a06f42a2819b068202d406340278e46298452e8289103e00fc0a68aff082a009c24385e30c7900fe00d8a610342297c0c4814907e6078c6788087196631b41c180a514ba207c0ab87c317c2371c71b8dd71bf220c4013815102a6041466388e5105a36441358b37005f16f416681ff02c2074c1878d7a804f006c6788087196631b41c180a514c2297c52e881f02ae1f0c5f0811d1b8e068471b800b1bae37e404b814517fa05ec12a85f50b9604d46c887f103fd0016530801b0312149c005821f0426083c0a8815308a605c452e8227000a013419c822f047a099c4b88026800b006c005821f0a4e06243bf82130e56021c107815302a2114c0d58a5d0512001452f8dc705e21c3c659824504ea33c40a68c6d07060ab408e87c317c2172c63e81a11c6e007c6eb8df917fa20c45d485f51b22037c09a8248804f03ac16240058e1e006c0c485270016087c107815302a2114c002826104ce01344e0806f005e01cc14c850b071e033401340058e1e002c00d81890a4e087c107815302a2114c0a682130e561dfc01f85270312002c10f820f02a60544229814d04261cac3bf835d0c260e3c026806f00e6095c22684ef15e6142c1b980cd11f615f40028596807f05241f985e3005e013419c868d04b22cac3268649007e0a6417789d100fa14d449481fc805f006c29381890016087c107815102a6041466380871b8e297c659877f048a09d46788c6d07060ab408e87c317c2172c22981ab18fa068471b801f1bae37e45fe8ba91b22037c166819f03fd006e52e8a6100360a245308189076e0d4c2f08823026d006e52e8a5f017200bc5308323003617fc2f187150112364400c82b594c20624043800b013e00d43098c0d05121c3c11380251966146c71b8df905ce17fc38a8c6d0706055c41887c317660b24582876b056a1ff461a852d12f10b265308613031213ac2f181450642054460c8453020a040a15ac00b013e184c6e38df90ed61da43fe82d51af627043fd862314920a6e5d1819a849305840ff40b98e2a002c52f802f013e0c8c27585ff0bc62984291871f040a193c32586170dd602e429185ff0e2a1bac53083c304920b0414486130332188c179868d04ce0a6c164424994c22a3c0008044817312a460c80b905d20ad41244205867216e422d83c300a60814022402f8312002c10f8323003613ac2ff87330bc61c540448e371bae021c6fc8bfd0a4620c46c88a5f1b8e0c5c4d48919061e1da45a181ff05d200bc2e081611032136c273842d17d21f9c1a083430b9a04240e1431781120c8c38a85ff1062371c52f8d910e3e2ff45308e370036375c6bd870f05120c5c1a387150bfe20c40ae43479b22021c1a3816117460af452443479c6e37e42fb8e45054d070e63e8c6d057a070c2de4343960a25344908c0c8683021c032838506770fcc4cf8b0482bb379c6f485250c7617d445588a502ba27ca18bc6e318fa1ccc0058dd7010e32cc6fc89a703fe0cec1e1804318da0af40508ba91492331c2da8bc91746074c18b8c048677375c1eb8161057a2e9a191ca610096297a00dc01b14bd0c761e7826384c60b7200dc01b0016298438780871966012c63e851b135a13ac3998d9106361eac48c82e9093a31445f488470f8610f411c8c6d0831006e530804b0bfe178c38a8dd700362ff441880190e42371c09a401b94c2012c2ff8715063a0c8c38f8d910676379c6f485250c7617d445588a50bb6057440981128033006c00c433b9af61c3c0438dd70f660af4524432394c2012c2ff871510610c76530804b0bfe1c5441885ff0e2a02246eb830f1b8e04d2022c9c100890c3e4d487690bc614942fa898f0b9a)))) (q (q (ReplayFast.packedGroup 6 0x137c275872e804b027c0c1802d0a5900865948290800f01540198a611af62364003802112420d740228af50cea1b6436f86e7000a178c50c8aa5067a189c0128172808b001446c88370bc613ac52e800501f2298452388c70e6a170444182eb0089001e6bd8a5d0e1e36441c18c7d0e6617fc0ab80df08321c8c00340339b2229240198ba280ab29740bb803f0e1e2ef402a8a61013e00d430980211af6235c6c840558072295a01fc38318fa298400280871966007c0c48a5d09fe00e452b8be9013e00d420c86130b6a1c6c60088171062239413c8cc70a5a005c082403994ba00142748189106e1c5450c850f006e248401c82f5013e02040bc81cd10fa28dc4fc87e6807329841ae8921000a28642f18613008a0b0410d82de806f237453082890312001441b8c0d180227e45c686f7065a1cb2019c70f14b9009e3878ba314923642012c09f0a5900865308189000a29746008c0d053d006e1998101067d001639180048033101401c8a70800b001452f400797d220c40374005810e371c01f80210032035c0738b73000e01542ff8005146628b4659802718fa146c636838302ae1f0c6fc801b14c206240d18e3700660b9c13e8aab0016375c0128043198e20b46c88c3501122974530800b000a009402185e30dca17fc013809f067208bc568815102a6270422982670e7200dc34f8b2b03ce194407a408982262ff40b08ba904f216f203ecd7b0a9d01be62884eb0bfe26a448c87ed0c72156c4974043880a069401cc0a102a2054c15240219b8e01542ff80051466009c636838302ae37e400d8a61010e06240d18e3700660b9c13e8aab18fa29740058dd719660ef462783ff043e009436c8235051607ec03e8cc717fa20d4416815d057a2ea46c88ae702c216f413c888115b200845d988e50fce04245d180390ece0d0c04485d30292277c309403f94c2002c113401980aa37e400d8a610312068c71b803305ce09f45558dd7003203145f18161010e06240b882f514c20fb40a4861303e2371c659802718fa146c636838302ae1f0c6c8803f000a002c012818902e20bcc53082f513822b4427585e307da052430982c1061a17fc5198a2d03be09fc03b804302d218c427e87bd113a1c9a021c18902e2298417a83ed0292184c00587a0807f331c4168c350b7a00fc52e8a6100162ff401a403f975209e200ccdc714c22974005801906ba0d7c01f809f050600d201fc01b004e01542ff80050db201f41718a33145a37e45308189034638dc01982e704fa2aac6eb803f00aa00146c8801b09d6297453085e30e66009c636838302ae021c6598c7d17fa2ea42da82bd06be0d7449085ff0db201f40058025043e28cc6fc8189034638dc01982e704fa2aac6eb8a49183e35ec3b4830f1232058404b8279198e101405089c1054a08643d081c100a605a403d864b0786091c1d1861d17020c1404480d2807f2e8c04c40198036009c02a85ff000a1b6403e86e505c6371c6fc8a610312068c71b803305ce09f45558a5d0016375c606801902a2054c0fd810508a604ac2f184eb14361d7c0b9869f09de095c4e08739170a099c021876b0bea0afc0b08ba3007e015400286e51b22297453085e3004e17fc36c807d0016009410f80330312068c19c820901de2294367865d00ee267c15a403f80de03f40814019831200140a4801b004e01542ff86d900fa002c012821f05c6371c636838302ae37e45308087034638dc01982e704fa2aac52e8dd7196608642f580b502c22e8c037873b198e20b46c88a610bc617fc0438cb3004e146c1c181570f8606240d180dd003213ac6bd803f18a2032a00cca49186a2ecc00c409982c20c242ed85f4812f24845d988e50072306c31c408989d61ccc04382bd038629245f48d7b18a200fa037c189000a30340a480270bfe1b6403e800b004a087c530808703462ff415e84eb1b2229246bd88d90ed200fc15882af10860264265896d019101560438cb3004e31f428d8c6d0706055c3e18df9003629840c481a31c6e00cc173827d155629740058dd719e2087c5f08dc700aa05340d481f3012e29c40548bfd0c2609545d481490bd60fb40448235017208ac05a405594c229740058dc700de002c10f8a61010e06240d180271352031c0138a5d0e1e20c4002801b14c2021c0c481a30ed226a41f98b050b9a12046e38cb3004e146c636838302ae1f0c6788be11bf238dc01982e704fa2aac3998dd70bea058408588bf05d20154445410b93521da453080870312068c1f984811b8e32cc0138c7d0a3631b41c181570f8633c45f087330fae364406f841917d2132c01f40c7829224841ae835f15d22704418807305ea02844ef81b50366174c50d831c80df35ec113870f0512021c65980270a3631b41c181570f8633c45f08df9003629840c481a31c6e00cc173827d15562974005806f17fa013405182671b22126407f8a49045e0ebc14d40b982c216f46c840b5970e1872044cdc71966146c3e18be11bae331c6c885bd0e1e067a037ccb304aa016401d8176807f0fcc4d489190fda0ba401e8a12806700cc01385ff000a1b6403e80871966146c636838302ae1f0c6e38a5f14c22974144870f135a002c6eb85e31b2200fc66380a1008617d409a87ab087a0af45fe859b0a5900fe530883118da0e0c0ab8cb3105a) (q (ReplayFast.packedGroup 6 0x21c65989ad001e35ec28d802117ce211c3e187a714ba1c3c6c887ab000a1c345308dc7000e0d4c0098036800f00840e68dc7010e32cc4d6800f1af6146c5f388470f861e9c52e870f1b221eac0028a570e1a2984144800700260bb401386d500f20b9401a8220806f001c0078d7b05da009a01ac1cb06cd009e6fc8007001e35ec46b8bbd00b205dc555844914c2068413e402594c2295c0028a5f009229da010c0871966146c0038a61001e35ec0028df9017e089c0108cf10312028c01784990f8608bc11e80ed01d62f842e28a5f0e1a009c52e870f1b8e0164012803514c20a341db817f04d2256a01acd9111ae2ef40bb8aab0892068413e402780420134530402194be00840518026806700140c581831035008652e8c6d14c2003c6bd80bf000e0a2401a80210e76371c0a8805b006e01642e280808043298401a82890bfe001410e88370a461c6c47f881b09da205c50c85e30dca1b5c35688cb013e0b244698205038a1b34327802109f900763db8a5e800f29840078d7b003a00cc6e380390b8a001c722835314ba0a241db81890bc2208c09b4039801e35ec0438cb3017e2f9c12f87090f4e1ad43e14033800a1c3452f401d803a00cc01bc0871966001447f8a61015631f428d8041003e31b415e838317fa055c2a387c314be08e420c8be914ba00e452f88dd0bfe060c530800506a6100c03c81308067331c52e801d006631b401b803d14bd00de0438a6103122ff415e89b10096297a019c0a30065007652e801394c2021c659825f17ce1ad43e18be118da1ccc11c841918fa33c40258a5e800f004c00e8e370bee001a00ec1a114c1004e0438cb30a46142c6788a5703120dfc1034007800a29840078087196637e4009801d003e06241938c6d14be00dc52f8013003a31b40038cc7007900de5fe83130baa20ac52e803700a61ae41118c7d175216d41538161007e331c13c881711c900fe53087a114ba0a241138005080a0284021814f0c262a0c62d830b050e2dac162403d8706298461d8157010e32cc416821f031206a41938005004e205c41888e5166e00fc67840278312298452e8035013e184c0a483ed051200140d5802d01620edc09b82fd13820c7c3fd8334804b003c6bd86b914ba009a003c01d14be003c6bd80070d722974013400798da003c52e8a610e76054c144815100b6151c61d8025000d00de52e8d9100f900760098005006e178c50c8a5709da331c53089a317ce00743af8a7714bd00760438cf1086600745fe890118f900de52e8be714c2021c6598183003e1ad401e800514ae019c53085e3000a286439184ed14ae297c0e680410136237453b8c51102e2eec3f386e510d600dc35b892108e207dc0e7877d027621ba01eccf110b20b1c2204013807a029c52b8be7002a004c35a8087196629740b78a6118da1ccc220841900aa31f40258a5e80cf162c04e403d94ba00f40518a5d007a2f9c52e816f14c20a240438cb3003e02bc63686b50c26110420c881f18f900f60b7808717fa00cc52b8be7134610ca019cbfd000a13a40b78a610512021c659827704a900660968132801f00cc00c803d001e054c530400f8022003c0c48ae8807b0064007800d14ba129452b8a6102a600f448f807f00cd00f6037803d000901be00c8a6102a6001407c8a57058224841a48067052e297c2a0829c80cf11ec4d48033031200142e384c3096601bc29384ba80ab10642ee8b44803300640338097003229840448a5d0512053403380551352177c2e38233039a001415f87e70eee0f3c4778a19130d025e002829d02bd02260338055006600645308a5708f626a40c48005011217f42e38233096629ec44d84bb042a149c3958a5d00de209414488ef016628640b2408994c20014044861305d6057a044c019000a00f61e68a5701f214440c4803c80df11ec25983cf0452226c10a872b11fe0e62033c0550032298400280f914ae11ec4d487e1029a20bc1758a5d0c26218c1c940558032001449083cd14ae03e448f8511031200f652f8c0d0c121fd443d84cb012900665308a5f0ed22364002883703120064039896d0c26303200cca5f0ed2087c4d48189000a019c01e8527014601540198a5f031226a410f876900ce070400c40558bc628642ea872309da205c24382ce807b00cc0c489a9043e297c3b4806711b2001441b89b1041e12640d4872b007a06fc418806f0c1221dc0998462807b00cc24c872b043e06240d489b114be01540a48a5f0ed22364002883713520fcc1f8803d051e2c142e68831057d01be0a88a5f08a62022033c087036a0f1c19d4055800a28642f180f911b220dc4d48189010e24841a483530c26093c17580550ba6171c0d882970b820fcc01e8a130286034202ac0051432178c4d4823305ba1b2c079403394be17fc4d488d9000a20dc0378af5011223343dd87e10f6a28cc51688910066193c326864b046211545fc81970c0500ce46c8005106e01bc57a8089119a1e94019818300ce17fc14f83f30f7626a431486250dee174c52b805503d9022647f800481030b34003406f84020012033c1a114c1001e6fc8e37000d01564d485ff000a0874448876911b220dc03b896d0f5a180c500888d0e4e06343778b290a8626d43bd86590f9a019a003c2e704fa001c555404591be236412e4033800a) (ReplayFast.packedGroup 6 0x39142f185f700fa0b0c0a1878b01b20afc5e380cd182a020a05ac0b5018e031452e82d90441031e1448a5c816b02d41448a5c816b002c0588a590bc6027406287c10f9a1f2c3e3806d14be028c01b802b043e024405a814d005a01e402980350fc2102c0c5806b04260f1c0a186cb057e08fc0ba816a818b002c0588a5914be028c0488a5d051202cc05c85e3018a00d407880db01b2217201fc00b14b2178c0c58037043e024401f81a90eae05d45dc40c5801600f401c85c1043e01e45b480cc8173297c01b809100a502d6005809d03e61cc455740b38016027452f80a3043e084c0c580370122014a058c00b0146052c11b809d0a79026e005821f00560dbc1b681b080fb29640158cb30122331c3b78be900fa23dc2bb857308b608fc36884fc80db297c00581530582028c01b821f012201b402a818b00a501b6016803700da045404d40af8016087c0c28151041d02b601b83028157062c02a4037806e297a053c09d19e200ac65989ad077e1352044c111091a022204ec09d14bd0286005809f87ee0892021c043034d003e005800f0a8d00762df801c800b001407d4057800a015a04ec005065d018e002806280070014001409b800a08b204cc005023d025e002832914c502460028210811f001417f4071800a01c2045c00501210226002824d14c5021e00281f8801300140044083800a0992040c005122501fe00281dc80fb00140e34079800a06ba037c005032501b6002896080cf00140b3405d800a055202dc0050cf90156002834480a7001447a404d800a270a025c0050b4101260028138808700140944041800a046a01fc005021d00f6002810c807300140834037800a03da01ac005011500b60028aba804f00143a24025800a020a010c00500d9004e0028b1f14c5003e002859c8017002c14a809b14bd002e002802d0e562974530801314b20f0400589ef0296295c01a8021004a05b422682ef14be237410a800f0452058a010c00514ae142c013800b11fe014c4f280211576297a01ac0050016062c28c8a5e804f001452e8a61002629641e0800b13de00d40c381850d7e2404221808f004d00d652e8a6114b20ed401a402d800a29740098a5914ae142c00584ed05c212144f78a6111fe00b42c0823717a200cc1da803594ba0f0442d881f004e02bc056805c8067062c0be86aa805b00140108abb14bd009652e8a61002629641e08a668043001452b858b0b121f9c52e8a61002629641e0800b029623fc17b808b11c60dec4a880cf0551004e0028a5d001623fc52b850b05ee13b4045848514c21c8c2f180670012008401b8033006a00dc019800b0eee1df40128013005900d62d28a37130e1b544da8035000a002c004872311fe295c28582f709da044424680130b0e00b40ca80cf04a100d601c858d0b1e0654245873d006a1a6c12086f10ef100e629c85030b0d00de002808b0016121453085e314ba008458088ff14ae142c01b826f004a03fc0744037800a022c005848514c2178c52e80211602002452b850b00ce1c8c47f82f709da16944c38a39136a03fc57d88f901d216340ca848b0e7a00d434d82410de21de2019c005001627bc019808b090a29842f18a5d00422c04004872311fe295c28582f709da084c01b80050116002c2428a610bc629740108b0111fe295c285826f004a009c07440378b4a28dc4c38a39136a009c57d88f901d215ec2c6819506e61d4431a803508121cf416882d70622169c0eb824106fa22645838952806b001400582f7090a04fc356827b0482092a019c00b031605f440d402d94ae08a447886010b9d009e07080e30e8d0096002800b0efa04e428c8a5e8027002c47f8a570a1608ec24680128043002c52b850b00ce07343f34013800a074452b400f800a29840a58abb14ba0c9423f400594be2974007800517762962007c00514b2003c52e8a61051209da007c00514b229840a58a5d0782003c48080ad015e184c1c9400f99e2021c659800501ca31fc5f388070f862f8452c800b14be09ac6c8870d14ae371c00f800f1c6e37e45fe87a3134611043f785bd18da1ae40f281ff035a05da007c1a114c1001e1698356800b297c007840114ba29841db8007004a148c38d8289000a23fc0198013001e00140128a5d14c20edc1a980070a460a2447f8c4900a6316c0a340139036178c62483b3030213b450c881701d22a3c02986ad0ec2316c56584b9037206cc0e483f30375003e003800f14ba1c3c0438bfd0042001438680131b8e364418d82bd006d004e0038025001e2974387808719662ff40fa80a509e635ec01086e30f861e9c63e87a3041636440f087ab010e32cc0038bfd03ea02943e1801f0556004a012ca61001e2974144870f010e32cc0038bfd03ea02942798d7b00421b8c3e187a719e22f842e28027004a004c0c48353076e048c0d5402794c2003c52e870f010e32cc0038bfd03ea02942798d7b00421b8c3e187a719e22f842e2821f1b220a2401380050e1a371c01b402794c206240038005035600b418382f50ea227041c885d48043001c530800514ba0a241e081a10296312c0108a6114ba012c14482768043295c46e850b0566155c01a8a6700a61752003ca5f000e29840028a5d1696012c18a830b120202bc056814e8027001452f8dc70e1a364401b400794be))) (q (q (ReplayFast.packedGroup 6 0x1c16b8b648013002c002809d0046297c10f8117005a26a452c8919002600640008009037a0132004c0050016297413380110046004c52f88d900fe2984001802b00f20a240be821f00120f1c1d3815b077a0ebc0ed81d903be00cc5428081149e0cac00d828506d60da40d84019800a002c01a80230026297c46c8067005a298404e8003135200ac10f811714b2246403c817d06a200bc30d872b05d606a404b8831078e006415f861f0b8e18e2017c0050016298404e861b016d009e002800b0056087c0be828300e607041e3401f800a297400f804e804700d402d8a5e803f001411a8406800f002c0028a5f005a0274015817d043e0e9c00f8c3d07ee0fd41b882d5017610840038212803f002c1d3807500ee297c022844d16f216a2004c079001600140be821f00560d9404d874a800b298401a800500b6297a002c0050316007c52f40058016009c6bd80bf013a33c40158cb300122ff40fa80a5000a052c0f9803108be2ba4636831306322f842e2802f124e17dc722821f00aa38dc6fc8a5d1b221c3c35f8a49011a00dc0058cc7005632cc0048bfd062620b4013809d19e2008c59b8be9018626ec56c80c1017a0aea01bc8d7011500c6001800a805f00144718a5c804f002c002814b005e027401b8a5f000600b452e83c1004e07cc61587390e9a007c01e8039012a0a8c2b24027801600141e0814b013a02a41498569004d008e005809d19e200245fe802b1966331c1388022805f002c002809d0a4e087c3bf818b003e297a002ca5d14c20a2452c802f002a000400880310072012441780051c6e0e9c39880fc800b00245fe802b1966027467882551b8e07d405286e306322f8452c802f000200c402489191af6016401c882f0e46123447d80891bae297c38780a71bf220c401d85f5000900c652f80370122014a017c00b14be00b453080030512186c018800b14be00b40178a61004a29643918037043e02441e183b700a6178c01a818b08162c0403d81a90e52263c4c584870b720cdc0ce863110fd00c6018818b030e2704013403180162984001861b013a297c01b809115d2270403980530016087c52c81a9005e01040048bfd005632cc04e8cf104aa331c0188a5f005a371c37181f5014a0c645f080a714b21c8c6fc8037106236442de82cd007e1b5471b81e305ce23943c581ad02ee2aac0c7819117de236402b403f80160274678802b196600245fe81f5014a1b8c18c8be11b8e36442de8c1f14b21c8c41885f7005e010452f802d014e37e410f80911c8a102c472878b178e06b402f81b10502174c131402f94be00dc048804a804f00dc04886a5004d007e01b809100a5002652f800b0012298404e80a3006e087c04880530316084c07680eb12d1002600580090016007c5308a5d00a202740318cc7005632cc6788ad900c21e2c391876f17d2237401780a3006e02441d386d506c6066401a8053009600fc03e843909a60832004c01f14c22974028809d00c6331c0158cb319e22b64030878b0e461dbc5f488dd051200bc1f982f1014600dc10f80910bc600d4029804b001201f40f1818b00420534109883101da03ac15f82c3012605d436282d9149a07ba030c037012201840c5805280c3002c00f8a6114ba0144051821f00d602741098cc7005632cc56c875900c6146c0db8cf117c210f426a8d9118da0e0c0ab882d166e307c5e38253098e0a240178dc7035a37e401a807d029a017c72283b70155017e048803714ba1c3c16d803514c2022c0388e3717de0e9c36a836311b2066403382b6805f002c663802b1966007c56c875900be146c0db809d19e22f8421e84d51b22297452f8a61014600dc10f8091005e002c52f8a61003e028c01b802b043e0244090803500a601f40c5815300ca01a403989c10e62096c1d38376805f38dc263803500a601f40c58151042601940398079005e1ce46bd882d0e1e292459b8df911ae022c72283b70155017e530809d00c5014652c83b5046e052c0288061091d011e53083b700be0d543a5401f94c2002c04e801f0296023c05682168067002c198809e803f01b402383a714ba0a2400f81870e622964048874b0786178c39180330ade01ea00fc00b00da011c04e80a3043e084c11e8a5d0512007c1d380af0106002c00f806d008e0274051821f015e084c11e8a5d05120e9c54083310102056c15c4083814202040ad84208103002c015821f03d1011e0058a5d0512297c01680a3006e087c048809d00c62964041814d008e002c00f8d7b1b220274678802b1966297c52e8c6d07060294031815706322f845248cc7105a37e418d870f051200b40518037043e024416b82d1025e2cdc46b8087004e062c1098081076e02aa040ce371c8a17dc0454047806a011c52e82890441011e01380810316178c035821306720b0c0238169040623c41e182ef0fb102ae52e826d01fd020e0058a5f014600d403ec00b005a00dc10f8091004e02ac02d40638016028c0a582370a79007e52f80b1018a02d405980b9031600d40058079005a38dc3e087cb14b2028c10f806303aa25444cf82730352002c6c8809d19e200ac6598c7d0a36007c636838309fe0c645f08cc7105a016c010802511622cdc60f826b0e56297416c828900f200b46fc87c10f6a1f1c52c80a3006e087c04882210672) (ReplayFast.packedGroup 4 0x95460f80091af6235c2df8dc711c205dc135801d14b206a417588ff06a21cac14482cb0ea2175447d84b700ba13b404c852111860334021857c800f0014005809d043e05f4530800106a207040058005001235ec04e802b0046003c5fe821f022e32cc67882551b22146c3c687c317c229743878c1f11ae074c135801d14c237e455584491bae05f400083510e560a2452c8a5f1b8e000c470802f0c36376c03985a303520f1c71b818f0bce379c17c883100510006005800514ba1c3c6c8809d19e200ac659821f0046045c28d800f17fa1e343e18be104aa307c0048d7b11ae16fc135801d14c20a2452c8021004a00040038e3714be371c008801311c20edc1aa807702ee2ffc21b801500160014009807700020274011800f043e045c52c805d013201bc12140159bae376c6fc8aab0e460174037818f052e179c24680d508b5004e0058005006a008c530809d14ba0a2400a80070022011c1d48355010a0edc5ff8c4504d2297c0168001043e045c009817d003e267c4a7804d12b226ac02440118016001452e870f1b220274678802b1966087c01181170a36003c5fe878d0f862f8412a8c1f001235ec46b85bf1b8e23840bb826b003a37e416540078016001400b8011001229740118a610512004c0be821f00560e9c0ad83010842)) (q (ReplayFast.packedGroup 1 0x87c0be8351004e001400580070002008c530809d000600bc0be802b00e6186c2d1830714ba1c3c6c88cf11966087c08b851b001e2ff43c687c317c2) (ReplayFast.packedGroup 0 0x1bf20014005800114c20274001802f001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4a008004000008020008000000004000000049020000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4a008004000008020008000000004000000049020000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4a008004000008020008000000004000000049020000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 77, 84, 87, 90, 122, 159, 173, 183, 206, 219, 229, 231, 234] 0x4a008004000008020008000000004000000049020000820100000000000 hsat ?_ (by rfl)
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
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

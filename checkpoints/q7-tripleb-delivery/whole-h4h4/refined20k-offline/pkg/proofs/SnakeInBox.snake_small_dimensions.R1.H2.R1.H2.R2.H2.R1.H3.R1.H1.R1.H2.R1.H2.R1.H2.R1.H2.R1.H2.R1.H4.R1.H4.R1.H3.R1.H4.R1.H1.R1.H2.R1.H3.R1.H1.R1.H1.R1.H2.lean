import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x15b6af292)) (leaf 0x1da2b44682d)) (.fork (leaf 0xbe1642b817) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (leaf 0x1620c416829) (leaf 0x1aa34c62855)) (.fork (leaf 0x20220438861) (leaf 0x12c828)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1d61ac3184b) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1d239c72869)) (.fork (leaf 0x1ba2844e895) (leaf 0x125643484))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x184f022aa)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x1ba1742a81d) (leaf 0x17a2b44e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2644a893) (leaf 0x10c611266)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba344668c5)) (.fork (leaf 0x1e61cc31853) (leaf 0x12589a))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x13ee76282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x16c6d129c)) (leaf 0x1e22c457831)) (.fork (leaf 0xc21642a849) (leaf 0x620bc1682b))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1b235c6a899)) (.fork (leaf 0x19e2444788b) (leaf 0x130830)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ce33c638c3)) (.fork (leaf 0x10116f) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x13466127c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1822f45d8b5)) (.fork (leaf 0xde1a433827) (leaf 0x1ee39c6b8c7))) (.fork (.fork (leaf 0x10613f) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x1b22644a889) (leaf 0x1368bc)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1a233c66851)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1288a0))) (.fork (.fork (leaf 0xe615429813) (leaf 0x2023e4748b9)) (.fork (leaf 0x1d62bc568ab) (leaf 0x149e8c288)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 48 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨(up h 43 [44, 47, 11] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 60 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 53 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(bitC h 54 0 0 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x14c868)) (leaf 0x3b8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x7a0d40e815))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623445883) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21bc3384f) (leaf 0xc4581300))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce52278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2bb)) (leaf 0x17e2f45d83b)) (.fork (leaf 0x1021842f851) (leaf 0x1de39c578a7))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11161b268)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x19e32c4784f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x144e82286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1776e72a2)) (leaf 0x1e62dc59893)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xa213c2684b))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1be36c6585b)) (.fork (leaf 0x16224446889) (leaf 0x106605262)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b633c668cb)) (.fork (leaf 0x1e61ec3a873) (leaf 0x123816))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x1de33c5786f)) (.fork (leaf 0x14227c48821) (leaf 0x1408d0))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21a433829) (leaf 0x11a804))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1d239c53867)) (.fork (leaf 0x17627c4d893) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1e6354698c3)) (.fork (leaf 0x104a07) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x20238460881)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14785e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 51 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(start h 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(inc h 56 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x15eeb656a)) (leaf 0x15e2ac4782f)) (.fork (leaf 0xee17c2b817) (leaf 0x19222424809))) (.fork (.fork (leaf 0x760d419823) (leaf 0x1ea3746a895)) (.fork (leaf 0x15224444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xfa1b43582d) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x17a2744a81d) (leaf 0x128e4a276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1578fe)) (leaf 0x1822e45b8a9)) (.fork (leaf 0xfe17c2d84f) (leaf 0x1ee35c5b897))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10e615428)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x141e7c284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1508f0)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0x1b617c2d84b) (leaf 0xea1cc1a833))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f23646a859)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1035ff3fc)))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1a232463889)) (.fork (leaf 0x1021c437831) (leaf 0x122814))) (.fork (.fork (leaf 0xda14426845) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1822844f89d) (leaf 0x136e664ca))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fa2f45d8ad)) (.fork (leaf 0xee1bc33847) (leaf 0x1be36c6b8d3))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1ae354698c3)) (.fork (leaf 0xfe1ec3583b) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14d69328a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 49 7 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨(up h 43 [47, 59, 11] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(pinD h 62 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 45 [47, 37, 109] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 94 [93, 86, 126] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1686c929a)) (leaf 0x1622bc56831)) (.fork (leaf 0xc21642b849) (leaf 0x13a26c0e81b))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1ae34c63857)) (.fork (leaf 0x15a2444688b) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ca35462845)) (.fork (leaf 0x1de1bc3584f) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1be2844f81f) (leaf 0x130e5a27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1762ac4d83b)) (.fork (leaf 0xe619c31843) (leaf 0x17a2ec5a8b3))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x2023846f8d9)) (.fork (leaf 0x10d197) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xae15429843) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722a452889) (leaf 0x144858)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x17def42a6)) (leaf 0x1ee2e45b8b3)) (.fork (leaf 0x1ba1742d81d) (leaf 0x20238440861))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x16625c49883) (leaf 0x109e0c264)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1d633c658c3)) (.fork (leaf 0xee1cc31833) (leaf 0x124818))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1101a1) (leaf 0x13be70280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1d61bc35863) (leaf 0xb7d68236))) (.fork (.fork (leaf 0xae12423843) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1e636c698c3)) (.fork (leaf 0x1021fc3b83f) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x6704e)) (.fork (leaf 0x1da2c45688d) (leaf 0x1566a5290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(inc h 52 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 93 [85, 77, 29] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 58 6 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x15deb4566)) (leaf 0x1622bc5388f)) (.fork (leaf 0x1ae1dc2c857) (leaf 0x18620c21803))) (.fork (.fork (leaf 0x1620c416811) (leaf 0x1b235462895)) (.fork (leaf 0x14624c41803) (leaf 0xf4de2258)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x2023045e8b9)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11d88a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3b4758cb)) (.fork (leaf 0x1ba2f45089d) (leaf 0x126e4648a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1568fc)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0xc217c2b84f) (leaf 0x17a2d44e895))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1aa25449815) (leaf 0x10d613424)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ba3446688d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1ea3cc72875)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1428d4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x16f6d729e)) (leaf 0x16e2d459893)) (.fork (leaf 0xba16c2981b) (leaf 0xf61ac1d82b))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x1c23646a859)) (.fork (leaf 0x15e27c4788b) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x108a0f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13f84e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x17a2ec5a89d)) (.fork (leaf 0xde19c31847) (leaf 0x1be36c678cb))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1c234467891)) (.fork (leaf 0xfa1ec3583b) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xe615c29843) (leaf 0x2023f47a8bd)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14c69128a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 49 5 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 117 [118, 119, 101] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 61 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 54 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(up h 126 [128, 122, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1656c3584)) (leaf 0x1622bc568a9)) (.fork (leaf 0xb215c2a849) (leaf 0xbe15c0f817))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1b235c63857)) (.fork (leaf 0x15626c45883) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1ca31461845)) (.fork (leaf 0x1de1bc35867) (leaf 0xc658523e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4b88f) (leaf 0x13d8ca))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x1da3ac568ab))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13583a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1be33c4784f)) (.fork (leaf 0xfe1dc39867) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1622a453889) (leaf 0x145e84286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x17a6ed2a4)) (leaf 0x17a2d452895)) (.fork (leaf 0xfa1742d855) (leaf 0xb215c2a853))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1b632c4d85b)) (.fork (leaf 0x1a22c448889) (leaf 0x1328b4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d636c668cb)) (.fork (leaf 0xf61dc39863) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023c4688b1)) (.fork (leaf 0x1822844e891) (leaf 0x13ae6e280))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1822fc5d8b7)) (.fork (leaf 0xf61b435863) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1ee39c63867)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0x1b635c69893)) (.fork (leaf 0x1021fc3d877) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x87)) (.fork (leaf 0x17a2c4568a5) (leaf 0x153ea028e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(prev h 51 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 98 [97, 114, 34] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 28 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 57 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 95 [96, 93, 91] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 115 [123, 99, 51] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x161ebc296)) (leaf 0x1de2bc4782f)) (.fork (leaf 0x1ae15c23817) (leaf 0xda1341680d))) (.fork (.fork (leaf 0xe60d419823) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1a631c61883)) (.fork (leaf 0xfa1b42682d) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ba2744681d) (leaf 0x13c848))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x2b3)) (leaf 0x1722dc54839)) (.fork (leaf 0x1be17c2b84f) (leaf 0x1be36c4f89b))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x13e2644b893) (leaf 0x110619268)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x19e32c6384f)) (.fork (leaf 0xfa1d439835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x142e7e284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x151872)) (leaf 0x1762dc59893)) (.fork (leaf 0x1b616c2981b) (leaf 0xba15426845))) (.fork (.fork (leaf 0x105139) (leaf 0x1ba36c6589b)) (.fork (leaf 0x14224447889) (leaf 0x1318b2)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1d232462889)) (.fork (leaf 0xee1d439863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19a1442680d) (leaf 0x1de39c678af)) (.fork (leaf 0x1c22844f899) (leaf 0x137e684ce))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1822f45689d)) (.fork (leaf 0x1ce1dc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1762744d88b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1b6354698c3)) (.fork (leaf 0xf61ac2d83b) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x2023fc60881)) (.fork (leaf 0x1d62bc5588b) (leaf 0x14f69728c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 50 6 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨(up h 43 [35, 11, 107] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 57] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(start h 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(pinD h 56 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩⟩,⟨⟨(bitC h 27 0 2 (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 6, 102] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 51 [59, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1696cb594)) (leaf 0x1822c457891)) (.fork (leaf 0x1b21642b849) (leaf 0x1422741081d))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x15a2744888d) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ce324638c3)) (.fork (leaf 0xfe1bc2782f) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1be27c4b81f) (leaf 0x13365f27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0x2c4388350660c818c21022) (leaf 0x1ba354668c5))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1722644b889) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1021e434859) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0xb615429843) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x148e8a288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1816fb2a8)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xfa1742a84d) (leaf 0x2023c440871))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1a62cc49883) (leaf 0x10ae0e264)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1d633c6584b)) (.fork (leaf 0xf61cc31853) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x15629c51883) (leaf 0x13d673282))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x17e2ec5789f)) (.fork (leaf 0x1d61bc3584b) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1e23a4738e5)) (.fork (leaf 0x13a26c4a81d) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x2022043f87d) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x610a212422843084)) (.fork (leaf 0x17a2b45282d) (leaf 0x1498e2)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 52 7 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(low h 49 [50, 51, 53, 33, 17, 113] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(inc h 59 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 62, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x15d6b3294)) (leaf 0x17e2c4578ab)) (.fork (leaf 0xb215c23817) (leaf 0x12620c09803))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1ea35469855)) (.fork (leaf 0x14622c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x1d61ec3582b) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f23a4738a9)) (.fork (leaf 0x17a2844e88d) (leaf 0x126645274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x185703604)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0xc217c2d857) (leaf 0x17e2bc4f88f))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2744a893) (leaf 0x10ce12422)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1a23346284d)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13f6774ec)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x14f86e)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xf21642a819) (leaf 0x7e0ec1782b))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1c23646a8c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x101dfc260)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1ce35c678c7)) (.fork (leaf 0x10616f) (leaf 0x121892))) (.fork (.fork (leaf 0xda1742684b) (leaf 0x1e23bc758af)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x134e6227c))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1822f45d89d)) (.fork (leaf 0x1ce1dc34867) (leaf 0x1ba36c668cb))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x1b22844c889) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e2344678c9)) (.fork (leaf 0xfa1ec3983b) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x10ea1b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x14585a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 49 4 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(prev h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 102 [104, 98, 38] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(pinD h 54 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 54] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 51 [52, 59, 115] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x164ec2298)) (leaf 0x2f8580af1542984702e)) (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13a2540e815))) (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be3646b8c7)) (.fork (leaf 0x15623c45883) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1ca334628c3)) (.fork (leaf 0xde1ac3384f) (leaf 0x11f80e))) (.fork (.fork (leaf 0xd613425843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12de54278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2bf)) (leaf 0x17a2ec5983b)) (.fork (leaf 0x1021842c851) (leaf 0x1622bc568ab))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x16e27c4b893) (leaf 0x111e1c268)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21dc39857) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ce2bc53827) (leaf 0x145683286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x152874)) (leaf 0x1e62ec59893)) (.fork (leaf 0xc21742d81d) (leaf 0xde1ac2784b))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1b634c6585b)) (.fork (leaf 0x16228448889) (leaf 0x107607262)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x19e3346588b)) (.fork (leaf 0x1e61d439863) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1c22844e899) (leaf 0x13a66d280))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3783f0600bd1682b04e03c)) (.fork (leaf 0xf61bc3686b) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1de39c63867)) (.fork (leaf 0x17627c4d88b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1b635c698c3)) (.fork (leaf 0x1021f43a86d) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x85)) (.fork (leaf 0x15a2ac5288d) (leaf 0x152e9e28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 51 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨(up h 26 [25, 30, 90] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(start h 7 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 57 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 94 [96, 90, 86, 78, 126, 30] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1616bb296)) (leaf 0x15e29c4782f)) (.fork (leaf 0x1ae17c2b817) (leaf 0xba1340e80d))) (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3544a855)) (.fork (leaf 0x15226444809) (leaf 0xf7de825a)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x19631461883)) (.fork (leaf 0x1da1b43584d) (leaf 0x11e80c))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x129e4c276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x18c7112ae)) (leaf 0x1822e45b839)) (.fork (leaf 0xfe17c2b84f) (leaf 0x17a2ec4e89b))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1348b8)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1a233c4784f)) (.fork (leaf 0xf21d439835) (leaf 0x12681c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14267d284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1736df2a0)) (leaf 0x1e62d459893)) (.fork (leaf 0x1b617c2d81b) (leaf 0x17e2ec1f83b))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1be3746d8cb)) (.fork (leaf 0x19e27c4780f) (leaf 0x103e003fe)))) (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1d232463889)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x14227c4e821) (leaf 0x1376674cc))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1762744d893) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1ae35469893)) (.fork (leaf 0xf61cc3583b) (leaf 0x129822))) (.fork (.fork (leaf 0xea15429845) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62ec578ab) (leaf 0x14685c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 50 5 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 62 7 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 55 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 45 [47, 13, 109] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 109 [110, 111, 101] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x168eca592)) (leaf 0x1e22c4578a9)) (.fork (leaf 0x1b21842c857) (leaf 0x13e26c0f81b))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1be35c63857)) (.fork (leaf 0x19a2744688b) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x10f1c5)) (.fork (leaf 0xde19c2782f) (leaf 0x120810))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13e8cc))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0xe61ac31843) (leaf 0x17e2ec5b8b3))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023846e8a1)) (.fork (leaf 0x13225c4a889) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1021e43a859) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0xae15429813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1d22c454889) (leaf 0x148689288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x154878)) (leaf 0x16e2cc53897)) (.fork (leaf 0xc21742a81d) (leaf 0xee1cc33863))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x16626c49883) (leaf 0x10a60d264)))) (.fork (.fork (.fork (leaf 0x24c2983303605c0a013806) (leaf 0x1b633c6588b)) (.fork (leaf 0x1e61dc39853) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x15629451883) (leaf 0x141852))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xf61bc3582b) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x17a2744d895) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e636c69853)) (.fork (leaf 0x1021fc2f83f) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x79072)) (.fork (leaf 0x17a2b45288d) (leaf 0x1576a7290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 52 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 59 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 23, 27, 3, 51, 83] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 105 [109, 121, 41] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x15e6b5568)) (leaf 0x1de2fc588af)) (.fork (leaf 0x1ae17c2b853) (leaf 0x1322240c809))) (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x1ba35462895)) (.fork (leaf 0x18628c41803) (leaf 0xf5de4258)))) (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2023045e8a1)) (.fork (leaf 0xe21b43582d) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13b8c6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x188f0a2ac)) (leaf 0x1f22e45b8b5)) (.fork (leaf 0xbe16c2b84f) (leaf 0x17e2dc4f897))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x10de14426)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14167b284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1706d929e)) (leaf 0x1762d4598a3)) (.fork (leaf 0x1b61ec2e85b) (leaf 0x1622bc1882f))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1b235464859)) (.fork (leaf 0x13e23c4580f) (leaf 0x102dfe3fa)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1131c7)) (.fork (leaf 0x1021c43786d) (leaf 0xced96242))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x1de3ac738af)) (.fork (leaf 0x14227c4e899) (leaf 0x13666527e))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x17a2ec5a83d)) (.fork (leaf 0x1ce1dc33863) (leaf 0x1ba36c6a8d3))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13e2744d88b) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1a233c48851)) (.fork (leaf 0xfe1ec3985b) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1d62b45588b) (leaf 0x14ce9228a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(prev h 49 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 96 [94, 80, 128] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 61 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 54 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 45 [46, 61, 109] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(bitC h 34 1 3 (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 38 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 94 [93, 90, 30] (by decide))⟩,⟨(up h 51 [49, 59, 115] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x165ec4586)) (leaf 0x1622bc56891)) (.fork (leaf 0xb215c2a819) (leaf 0x4207c0e81b))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1be35c698c7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ca354648c5)) (.fork (leaf 0xfe1bc3582f) (leaf 0xc758723e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1be2844f88f) (leaf 0x12fe5827a))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1762cc5583b)) (.fork (leaf 0xd619c31843) (leaf 0x1de3ac578ab))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1be33c4f85f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11361f26a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xee1cc33857) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d22a453889) (leaf 0x146685286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x153876)) (leaf 0x1ea2f45a835)) (.fork (leaf 0xfa1742d84d) (leaf 0xee1cc2b853))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x12e25449883) (leaf 0x10960b264)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1d63346588b)) (.fork (leaf 0x1e61ec3b873) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227448821) (leaf 0x13b66f280))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1822fc5d89f)) (.fork (leaf 0xf61b43584b) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e635c698c3)) (.fork (leaf 0x1021fc3d83f) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x5b036)) (.fork (leaf 0x1da2f4588ad) (leaf 0x148860)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 51 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 93 [89, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 58 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 53 [54, 61, 37] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1626bd296)) (leaf 0x3b85f0b015e2984702e)) (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xde13c1780f))) (.fork (.fork (leaf 0xe60d419813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0x12e8ac)))) (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x388690ca18c31061842)) (.fork (leaf 0xe21bc3584f) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12be50278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x2b7)) (leaf 0x1722dc4c839)) (.fork (leaf 0xfe17c2781f) (leaf 0x1ea3945a8a5))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x110e1a268)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1de33c6588f)) (.fork (leaf 0x1ea1d439835) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1f23dc798e7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x1438d6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10710f) (leaf 0x176ee62a2)) (leaf 0x1762dc59833)) (.fork (leaf 0x1b616c2581b) (leaf 0xde19c27847))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1be36c698cb)) (.fork (leaf 0x1a224447889) (leaf 0x105e04262)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xf61d439863) (leaf 0xd259d338))) (.fork (.fork (leaf 0xda1342280d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1822844f891) (leaf 0x1386694d0))))) (.fork (.fork (.fork (.fork (leaf 0x10311b) (leaf 0x1fa2f45a8ad)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1ee3a473867)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1b635469893)) (.fork (leaf 0x102a03) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x2023e470881)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15069928c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 50 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(start h 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 3 (by decide)),(inc h 56 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 1 (by decide)),(up h 94 [90, 86, 126] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x14e8ec)) (leaf 0x1e22c457891)) (.fork (leaf 0x1b21e42c857) (leaf 0x7a0d416825))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2444788b) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ce35c648c7)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1da394668ad)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x133e6027c))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0x105163) (leaf 0x1ea3946a8c5))) (.fork (.fork (leaf 0x10113f) (leaf 0x1da3a4728c5)) (.fork (leaf 0x1422644a889) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e2344678cd)) (.fork (leaf 0x1021e42c839) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1762bc568ab) (leaf 0x14968b288)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x15587a)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x1ba1742a84d) (leaf 0x2023f44087d))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1c23746d89d)) (.fork (leaf 0x13a2644a893) (leaf 0x133836)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d636c6588b)) (.fork (leaf 0xf61cc29833) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1662ac51883) (leaf 0x13de744e6))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0xf61ac3184b) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1d239c728c9)) (.fork (leaf 0x17a2744d81d) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1b235469855)) (.fork (leaf 0x2022043f861) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x1ae1642b853) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2b44682d) (leaf 0x15a6ad292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(bitC h 48 0 2 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨(bitC h 30 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 60 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 106 [105, 108, 42] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 107] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x14a864)) (leaf 0x1622bc558a7)) (.fork (leaf 0xee1642b847) (leaf 0x11620c05803))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1ea35469895)) (.fork (leaf 0x12622c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1d61ac3182b) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1422744a81d) (leaf 0x125e44274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1857032aa)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xfa1742681d) (leaf 0x1ba3344e88d))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x16a2744a893) (leaf 0x10ce12266)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da344668c5)) (.fork (leaf 0x1e61cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13f677282)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x16ced229c)) (leaf 0x1822c4568a9)) (.fork (leaf 0xf21642a849) (leaf 0x7a0ec1682b))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1b235c6a859)) (.fork (leaf 0x15e27c4888f) (leaf 0x1308b0)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ce35c638c3)) (.fork (leaf 0x10416f) (leaf 0x121812))) (.fork (.fork (leaf 0x19a13425845) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1346614c0))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1822f45d8ad)) (.fork (leaf 0x1ce1bc34867) (leaf 0x1a233c668cb))) (.fork (.fork (leaf 0x10b13f) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x1722844c889) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1c2344678c9)) (.fork (leaf 0xfa1ec3985b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1762b4558a3) (leaf 0x149e8c516)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(pinD h 49 0 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 60 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 53 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 94 [93, 96, 86] (by decide))⟩,⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x14c8e8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xba1540e815))) (.fork (.fork (leaf 0x720d419825) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x13623c45883) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x1aa334628c3)) (.fork (leaf 0xe21bc2782f) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xb613425843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x2bd)) (leaf 0x17a2ec598ab)) (.fork (leaf 0x1021842e851) (leaf 0x1ee39c5b8a7))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x1be36c6789f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11161b434)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1be33c6384f)) (.fork (leaf 0xf21dc39867) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x144e82502)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1776e75cc)) (leaf 0x1e62ec598a3)) (.fork (leaf 0xc21742d84d) (leaf 0xda1ac2684b))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a224446889) (leaf 0x106e06262)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1d633c668cb)) (.fork (leaf 0xea1cc31833) (leaf 0x123896))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x114a27)) (.fork (leaf 0x1822844e899) (leaf 0x139e6c280))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x17a2b44e83d)) (.fork (leaf 0xf21a433849) (leaf 0xb4561234))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1b627c4d893) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1e635469893)) (.fork (leaf 0x10817b) (leaf 0x12a824))) (.fork (.fork (leaf 0xea15422815) (leaf 0x5)) (.fork (leaf 0x17a2b4558a5) (leaf 0x1478de)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(start h 6 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(prev h 56 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 86 [85, 82, 94] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x14b866)) (leaf 0x17e2bc5382f)) (.fork (leaf 0x1ae1dc2f857) (leaf 0x7a0b40e80d))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x18e31461883)) (.fork (leaf 0xda1ac2682d) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12964b276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x18bf102ae)) (leaf 0x1822e45b899)) (.fork (leaf 0xbe16c2781f) (leaf 0x14227c4e89b))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1aa2744a815) (leaf 0x134838)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3446788f)) (.fork (leaf 0xf21d439855) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x16e2a4538a3) (leaf 0x141e7c4f6)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x172ede2a0)) (leaf 0x1e62d4598a3)) (.fork (leaf 0x1b61ec2f85b) (leaf 0xf61cc1d833))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1b23544c859)) (.fork (leaf 0x15e27c4780f) (leaf 0x103e00260)))) (.fork (.fork (.fork (leaf 0x102121) (leaf 0x1b232463889)) (.fork (leaf 0x1021c436851) (leaf 0x122894))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1de3ac678af)) (.fork (leaf 0x1c22844f89d) (leaf 0x13766727e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x17a2ec5683d)) (.fork (leaf 0x1ce1dc37867) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x13e2744d81b) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc3585b) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1762bc5588b) (leaf 0x14d693524)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 62 6 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨(up h 47 [45, 39, 15] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 55 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 45 [47, 61, 109] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 0 (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 94 [93, 86, 30] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x168eca29a)) (leaf 0x1822c4578a9)) (.fork (leaf 0xc21642b819) (leaf 0x7e0ec0f81b))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1be35c63897)) (.fork (leaf 0x15a2744688b) (leaf 0xfedf625e)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x388350660c818a30842044)) (.fork (leaf 0xfe1bc3384f) (leaf 0xc8589310))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13e26c4b88f) (leaf 0x13165b27a))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0xe619c31823) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023846f8a1)) (.fork (leaf 0x114197) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x106a0b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722c454889) (leaf 0x1448d8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x17e6f52a6)) (leaf 0x17e2dc598a7)) (.fork (leaf 0xc21742a84d) (leaf 0xde1ac33863))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1a625c49883) (leaf 0x109e0c416)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d636c678cb)) (.fork (leaf 0x1e61dc39863) (leaf 0x124898))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1e634c59873)) (.fork (leaf 0x14e29451883) (leaf 0x13be704de))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xf61bc3584b) (leaf 0xb8569236))) (.fork (.fork (leaf 0xce12423843) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1422744d895) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1e636c69893)) (.fork (leaf 0x1021fc3783f) (leaf 0x12b826))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x6a054)) (.fork (leaf 0x1da2c45682d) (leaf 0x156ea6290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 52 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨(up h 44 [43, 48, 12] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 107 [111, 99, 75] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 58 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x15e6b5294)) (leaf 0x1de2c4578a7)) (.fork (leaf 0xbe15c29817) (leaf 0x12222408809))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1ea3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xf55e3258)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x2023045e8b1)) (.fork (leaf 0xe21b43584d) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1de3b47586b)) (.fork (leaf 0x17a2844e81d) (leaf 0x13b846))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1887092ac)) (leaf 0x1722dc5a899)) (.fork (leaf 0xc217c2b81f) (leaf 0x1ba3544e895))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2744c895) (leaf 0x10de14266)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3446684d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x140e7a284)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x16fed829e)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0x1b61742d84b) (leaf 0x1622b41882d))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1f23646a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x102dfe260)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1101c7)) (.fork (leaf 0x10c16f) (leaf 0xce595242))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x1de3ac738cf)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x13f8ce))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa2f45d8b5)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1de3ac678cb))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x13e2744d893) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e234467891)) (.fork (leaf 0xfe1ec3986b) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x2023f4768bd)) (.fork (leaf 0x1762b45582b) (leaf 0x14c691520)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 49 6 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 61 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 47 [48, 43, 15] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 54 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 45 [46, 37, 109] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(bitC h 34 1 1 (by decide))⟩,⟨(bitC h 54 0 5 (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 94 [93, 90, 126] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(up h 126 [128, 118, 94] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x165ec4298)) (leaf 0x1822c4578ad)) (.fork (leaf 0xf21642b855) (leaf 0x13e25c0f817))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1ee3646b857)) (.fork (leaf 0x1962ac45883) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ca334648c5)) (.fork (leaf 0xfe1bc3584f) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1be2844f897) (leaf 0x12f65727a))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x17e2ec5583b)) (.fork (leaf 0xe61ac33863) (leaf 0x17e2ec578ab))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1358ba)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de33c4784f)) (.fork (leaf 0xfe1dc39857) (leaf 0x12781e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1722a453889) (leaf 0x145e84506)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x17aeee2a4)) (leaf 0x1ea2f45a895)) (.fork (leaf 0xba16c2a81d) (leaf 0xea1cc2a853))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x340580a012223846010) (leaf 0x108e0a264)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1b63346588b)) (.fork (leaf 0xf61dc39853) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1c22844e891) (leaf 0x13ae6e4da))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1822fc5d8af)) (.fork (leaf 0x1d61b435863) (leaf 0xb6565234))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ce31c53867)) (.fork (leaf 0x17627c4d81b) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3d86f) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x4e01c)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 51 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 57 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x161ebc576)) (leaf 0x3b85f0af1542984702e)) (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xbe13c0f80f))) (.fork (.fork (leaf 0x1660d419823) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x1a632c61883)) (.fork (leaf 0x1da1b42682d) (leaf 0xc357f23c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x13c8c8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x2b5)) (leaf 0x1f22e45b899)) (.fork (leaf 0xfe17c2b81f) (leaf 0x1da394568a5))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x16e2644b893) (leaf 0x110619430)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1be33c6584f)) (.fork (leaf 0xea1cc2a835) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x142e7e4fa)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10410f) (leaf 0x1518f2)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0x1b61ec2d84b) (leaf 0xbe15c27847))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x1ba36c6585b)) (.fork (leaf 0x16224447889) (leaf 0x105603262)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1d236464889)) (.fork (leaf 0x1e61dc3a873) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xda17426845) (leaf 0x1de39c6786f)) (.fork (leaf 0x14227c4c821) (leaf 0x13866927e))))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0x17a2d45689d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1b62744d88b) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x2f43e83f07c0f61a82d03a) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xb215422815) (leaf 0x2023f460881)) (.fork (leaf 0x1d62bc5582b) (leaf 0x14fe9828c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 50 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 89] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(start h 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨(up h 47 [43, 63, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(bitC h 6 0 1 (by decide)),(pinD h 56 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 45 [37, 61, 109] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(low h 61 [62, 63, 53, 45, 29, 125] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x14e86c)) (leaf 0x1822c457831)) (.fork (leaf 0xf21642b819) (leaf 0x14227c1081f))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xffdf825e)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1de1bc2782f) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1be27c4781f) (leaf 0x13365f4bc))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0x103163) (leaf 0x1da394668c5))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x1b22644b889) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1a233c668c9)) (.fork (leaf 0x1021e434839) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1ee39c5b877)) (.fork (leaf 0x15e2b4558a3) (leaf 0x148e8a512)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x181efc2a8)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xba1542681d) (leaf 0x2023e440879))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e41a)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d636c658c3)) (.fork (leaf 0x1e61ec39863) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16629c51883) (leaf 0x13de74282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1d61bc3582b) (leaf 0xba56d236))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1b235469895)) (.fork (leaf 0x2022043f879) (leaf 0xf15db256))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x2402803004003004)) (.fork (leaf 0x1da2f45688d) (leaf 0x159eac292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(bitC h 48 0 1 (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 59 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x15deb4294)) (leaf 0x1622bc5588f)) (.fork (leaf 0xee1642b817) (leaf 0x14620c11803))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe2fc5789f)) (.fork (leaf 0x1d61ac2582b) (leaf 0x11d80a))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1ba2844e88d) (leaf 0x126e46274))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x15687c)) (leaf 0x1822e45b8b5)) (.fork (leaf 0xc217c2d84f) (leaf 0x1be33c4f88f))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10d613266)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da374688cd)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x142854)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x14f8ee)) (leaf 0x16e2d4598a3)) (.fork (leaf 0x1b617c2e85b) (leaf 0xde1ac1782b))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1c23646a899)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1025fd260)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce33c63847)) (.fork (leaf 0x10716f) (leaf 0xcd593242))) (.fork (.fork (leaf 0xba1342580d) (leaf 0x1e23bc738af)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x134e624c2))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xee1bc33863) (leaf 0x1da3ac668cb))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1da394628a5)) (.fork (leaf 0x1b22e44c889) (leaf 0x11762744c)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1a233c64851)) (.fork (leaf 0xfa1ec3585b) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x110a1f)) (.fork (leaf 0x1762b45588b) (leaf 0x14be9028a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 49 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 95 [87, 79, 127] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(pinD h 54 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 99 [103, 115, 35] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1656c3298)) (leaf 0x3b85f0b015e2a85308e)) (.fork (leaf 0xc21642b855) (leaf 0xea1541a815))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1be3646b857)) (.fork (leaf 0x19623c45883) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1ca354628c3)) (.fork (leaf 0xde1ac3382f) (leaf 0x11f88e))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x14227c4d897) (leaf 0x13d84a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x63e)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1021842c821) (leaf 0x17a2ec568ab))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ae27c4b893) (leaf 0x111e1c436)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de37c6784f)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x15229c52889) (leaf 0x145683504)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1528f4)) (leaf 0x17a2d459835)) (.fork (leaf 0xba16c2a84d) (leaf 0x1a233c2884f))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1b634c4d85b)) (.fork (leaf 0x1a228448889) (leaf 0x10760740c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1b6334658c3)) (.fork (leaf 0x1e61d439833) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x2023c4768b1)) (.fork (leaf 0x1422744c821) (leaf 0x13a66d4d8))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x10f1bd)) (.fork (leaf 0x1d61bc3686b) (leaf 0xb5563234))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1de39c53867)) (.fork (leaf 0x1b627c4d88b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0xde0fc17827) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x7)) (.fork (leaf 0x17a2b45582d) (leaf 0x15369f28e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(inc h 51 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(finish h)⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 57 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(bitC h 29 1 1 (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 55] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1616bb574)) (leaf 0x17e2bc4782f)) (.fork (leaf 0x1ae1dc2b847) (leaf 0x13a2340e80d))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0xf85e925a)))) (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x19631c61883)) (.fork (leaf 0xe21b42682d) (leaf 0x11e88c))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1d632c5586b)) (.fork (leaf 0x17a2744681d) (leaf 0x12a64d276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x18ff1862e)) (leaf 0x1f22e45b8a9)) (.fork (leaf 0xbe15c2781f) (leaf 0x1ba36c4e89b))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1c237c6d89f)) (.fork (leaf 0x10e195) (leaf 0x10fe18268)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x19e32c6388f)) (.fork (leaf 0xfa1d439855) (leaf 0x12689c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16e2bc548a7) (leaf 0x14267d4f8)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x173ee02a0)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1b61ec2d853) (leaf 0x20230440841))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1ba36c698cb)) (.fork (leaf 0x12223c46889) (leaf 0x131832)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1b232462889)) (.fork (leaf 0xf61dc3a873) (leaf 0xd159b244))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1822844f899) (leaf 0x137e6827e))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1822f45a89d)) (.fork (leaf 0x1ce1bc33827) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1b62744d893) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ae35469853)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1298a2))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x2023fc70881)) (.fork (leaf 0x1762bc5582b) (leaf 0x1468dc)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(prev h 50 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(prev h 63 7 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 27 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 55 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 45 [41, 61, 109] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 94 [96, 90, 78] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1696cb29a)) (leaf 0x1622bc54831)) (.fork (leaf 0xf21642b849) (leaf 0xf616c1d81b))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1ae31c4b857)) (.fork (leaf 0x19a2b44688b) (leaf 0xff5f725e)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x19e324638c3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x120890))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x13e25c4781f) (leaf 0x132e5e27c))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe61ac31823) (leaf 0x1ee3cc5b8b3))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x2023846c8a1)) (.fork (leaf 0x1422644b889) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1021e43a839) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1d22e454889) (leaf 0x148689510)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1548f8)) (leaf 0x1ee2dc59897)) (.fork (leaf 0xc21742681d) (leaf 0xf61cc35863))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418)))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x1d633c6588b)) (.fork (leaf 0x1e61dc39833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16629451883) (leaf 0x1418d2))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x1d61ec3786b) (leaf 0xb956b236))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1ba2744d895) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1b2354698c5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x2102202402803004)) (.fork (leaf 0x1da2f4568a5) (leaf 0x157ea8290)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 52 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 99 [100, 97, 103] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(pinD h 59 1 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 40 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x15eeb6294)) (leaf 0x1de2c45788f)) (.fork (leaf 0x1ae15c29847) (leaf 0x15222414809))) (.fork (.fork (leaf 0x102131) (leaf 0x1ba35462855)) (.fork (leaf 0x13224444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023045c8b1)) (.fork (leaf 0xfa1b43584d) (leaf 0xc05792f0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1ba2f44e895) (leaf 0x128649276))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x15787e)) (leaf 0x1722dc5a839)) (.fork (leaf 0xbe16c2b81f) (leaf 0x1be35c4f897))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10e615266)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1da3746684d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14167b4f4)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x150870)) (leaf 0x1762d459893)) (.fork (leaf 0x1b61742d81b) (leaf 0x7a0ec1a833))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f23646a899)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1035ff260)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19231c62889)) (.fork (leaf 0x1021c437851) (leaf 0xcf597242))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1de3ac7386f)) (.fork (leaf 0x14227c4e891) (leaf 0x136e6627e))))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2ec5689d)) (.fork (leaf 0x1ce19c31847) (leaf 0x1ea3cc6a8d3))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x17627c4e89b) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xfe1ec3983b) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc558a3) (leaf 0x14ce92522)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 49 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨(bitC h 23 0 0 (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 62 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x14d86a)) (leaf 0x1e22c4578ad)) (.fork (leaf 0x1b21642b855) (leaf 0x7a0ec0e81b))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ae34c63897)) (.fork (leaf 0x13a2444688b) (leaf 0x12f82e)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ca354668c5)) (.fork (leaf 0xde1ac2782f) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c4781f) (leaf 0x13065927a))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1762cc4d83b)) (.fork (leaf 0xd619c31823) (leaf 0x1722dc5a8b3))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023846f8dd)) (.fork (leaf 0x32c3585b09812e24843016) (leaf 0x113e2026a)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xfe1dc33857) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622a452889) (leaf 0x146685508)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1538f6)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xba16c2681d) (leaf 0xf61cc2d853))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x16625449883) (leaf 0x10960b414)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1b633c658c3)) (.fork (leaf 0xee1cc31853) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x340380600a113826048020) (leaf 0x13b66f4dc))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1822fc5b8af)) (.fork (leaf 0x1d61b43584b) (leaf 0x11b806))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e635c69893)) (.fork (leaf 0x1021fc3b86f) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x5d03a)) (.fork (leaf 0x17a2c45682d) (leaf 0x1488e0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 93 [89, 77, 29] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(low h 75 [76, 73, 67, 91, 107, 11] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 58 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1626bd578)) (leaf 0x3b85f0b015e2a84702e)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x420740c815))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623445883) (leaf 0xfadee25c)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1aa324628c3)) (.fork (leaf 0xe21bc3582f) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12c651278))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x2b9)) (leaf 0x1f22e45b839)) (.fork (leaf 0x1be17c2781f) (leaf 0x17e2dc578a7))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x16e27c4c897) (leaf 0x110e1a432)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de33c6584f)) (.fork (leaf 0xf21d42a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x144681286)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x176ee65ca)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x1b61ec2d81b) (leaf 0xee19c2b847))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x1be36c6985b)) (.fork (leaf 0x14224446889) (leaf 0x105e04406)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x19e334658c3)) (.fork (leaf 0xf61d439853) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1c22844f891) (leaf 0x140850))))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xe21a433849) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1d239c638a7)) (.fork (leaf 0x1b62744d81b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xde0fc1782b) (leaf 0x1b635469853)) (.fork (leaf 0x10317b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x2023c470881)) (.fork (leaf 0x1d62ec5588b) (leaf 0x150e9a28c)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 50 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(start h 4 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 56 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(up h 45 [61, 13, 109] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 55] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x16bed029c)) (leaf 0x1622bc48831)) (.fork (leaf 0x1b21642b819) (leaf 0x15a29416825))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1f23646b8d5)) (.fork (leaf 0x15e2444788b) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ae33c638c3)) (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xda13425845) (leaf 0x1da3946686d)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x133e604be))))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0x1ce1a433863) (leaf 0x1de39c678c7))) (.fork (.fork (leaf 0x10413f) (leaf 0x1da3a4728a5)) (.fork (leaf 0x1722644a889) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1a233c66891)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x128820))) (.fork (.fork (leaf 0xe615429843) (leaf 0x2023e47a8b9)) (.fork (leaf 0x15e2b45588b) (leaf 0x14968b514)))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1558fa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xfa1742a81d) (leaf 0x2023fc4087f))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x16a2644a893) (leaf 0x1338b6)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d636c6584b)) (.fork (leaf 0x1e61ec39853) (leaf 0x12581a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x13e675282))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1d61ec35863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1d239c728a9)) (.fork (leaf 0x17a2844e895) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1aa34c62895)) (.fork (leaf 0x2022043f841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae292)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 53 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 54] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 51 [52, 49, 115] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36e40ff8dd289bb384470d42279c5a38ac26e82271c39137611a8ded06060c44165ce111c3108d616584dd057236e411a82bb1b4913766e782b91b6636ac6e68dc1187636fa15cc2351b42367c130824b844a361211ac2250552362a112c2b909ba137c11a824b09b6089226fc2631aad13762508d6689b7349c3298d2489b33b740ef8ede89ab3c640e98f1a89a33c9c4bf8f28899f3f841f18fe2898f40ec28d903c8977419c2489064894f421c0f59088857b423c0fe909085770aa46c782bd094209646b542a98576129c13182a8894f12846b444a597da1e8c47988808943358412b8d62893f0bec19982e289371b34319862c875b2b3c65e8ad0874b0eb41d281808933162c5fa4491971216745fa448b8e86115c243c74f030512163918bea8903064c23ac16903e60722238c03f020d119609781810076041a231c4b7096a05f222dcbf107c60e4a22bc743026e1cfa229c33d06cd112e04780fc889340845809022888f08f46108240887b259c0bf443797de23d442d88b8871b0e345f844359c8e3972217c7850efd106682781e720a1105e7d8842f1f6510561d9858888173e0c7cc43fd9fda07847f743f7a0e20fda1fdc88317d90fe65f8852f07190e8e1d1907a87ef0e8c83c43f595f62be460043e389322fc21efc58f18a216121eec745190a1d1a1cac39517d90f4e365867a879b1e2c0c143c797e214bc1c743a78b36162a1c8cbb907210e8e83a81e920ed0e8647f8395975e0e463d18878870f25a453743858df61c243a2438390c2217c0bf438197d6233c367871c82ab04f40aa818286ff23e445b437d97e20dec62e838c86f70e445f843798b122fd21b0c321063605f21afc42d085206021acc72117d50d3e5de8bec869728f41a5434d950229e4600434b9482060a1a4c72517d504be096812f03010d0e2c2834187960f240be433f87820efc0be433d872e0e740c0433ba12e429a197c2651ded0cae1328ef4862f0994779431384ca3bc2111c2231c190c461118e0a861b088c704430b8446381a183c2231c0908be1178dfe860708bc6fe42d7845e37ea168c22f1bf10b3e1178df6846708cc6f042cb8466377a162c2331bb90b0e1198dda858308cc6ec42bf83fe374215ec25b1af50aee12d8d788573096c6bb42af84b635d2154c22b1ab108d611a8d48854b08d46a3424b849634ea12ec24b1a710896695825d044a347214dc25d1a3109ce5f88525060a0e22138cf0b1e1a099e1838bf084cb3bac0ca8eec84c735446a9809284af1ab45f642339baa06246eb422f9be61e946fa42279bc630fc6f242239c020744701421b9b8236fc6ca8c391b2d08360848daa83ff07fc6dd8dab041e07fc12c825b1b7608346b58d7b1b1a07fc12d822b1b7608346de8da31b4a36546cb8d891af2098c6b4420f9afe30d46c0420d9b5635846158d6283ff099410d825b1afa09646b782571abe08d46a78233041e088c113822f041a07fc85290a319bd07fe0ff8cec841b083467d422f845e3412113c2271a25088e1118d22841f083c69942338466350210dc25b04b208ac11a824b1b22364c6c08d7b1ad635b46b18d5b1a9234ec13382250436346c68e8d171a16042c68442679a561ccc693426584b609641158da71b5236546cb82611b1a35ec6b682639ab235446128d5284c3365c6ca8d7f1862360212ec25d1a0e0614684425d8436342a12dcd71039a35ca12cc22b04ae3572115c25904b608ac112821b1a5a34bc6938d1b1a3a345c68581031a11096e1258d3c84b308d46a5425784ae092c1198d3e84af08d46a6424b9a6a067c69b42359a86061c6a24233841e08ac698420f8446083c6904223844e088c6884227845e089c681422f845e08cc85190a119b908ce0ff8cea845f083467c422b841e089468f420f8446083c6874223844e088c6804227844e08ac850909f19b508ae0ff8ce8844f083467b4225841e086c686420f8446083c67f42238446089484f909d19b108960ff8ce68447083467a421b841e33f410d82232136426466a422383fe338a10dc20d19e1083e107821b213a426c66b421b83fe3392107ccf3041b2f9c67741ff97c633820fec00918fe002a0f5c00918fa002a0f4c00918f6002a0f3c00918f2002a0f0c00918e2002a0efc00918ae002a0e9c0051822001a0e8c005181e001a0e6c005181a001a0cfc0051816001a0cac0011812000a0c4c001180e000a0c3c001180a000a0c2c0011806000a0c1cbe917ca2ff20c0cbe717c62fea0bfcbe517d22fe20becbe317ce2fda0bdc955000d05c63db800682b71ed400341598f66001a0aac7b1000d054e3d68006827f1ddc001413d8d86001a09dc6b9000d04de35b8006824b19cc00141238cc2001a090c65b000d043e32c80068217187400141038c36000a07cc0070c320012078c0070c260012077c0070c220012075c0030c1a0002074c0030c160002073c0030c0a0002071c0030c060002065c317000902ce1888004815f0c3400240ad83120012055c185000902a60c08004814f05fc002409181660012035c0af000901560568004808f02ac002404581520012016c0a70009008e0028023000d00860028021000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005) (q (ReplayFast.packedGroup 6 0xa6c0ff433b9bc605ac6f2425d8676010c12e46e18dc61a9427a46cb975e2dfa364c17f0d851b161f18a9f08491b0e3738649045d04d66e081351b7d098e1318af28d8311ac23046bf80a200cc2a0410f8e8a043c39f46bd8e9a1a7c3a243d38d4a0f4a131c17b15d9089674988991d29086e112821b04c51ae679e8f528d6f39040fd8e42887f3ec421f8fb282b71e64579815b10451ad680390148d1f096c3d1868e8d63390441f8e428d5b39a4738415997da1e5c411815907f51a5e5f687970ae2056441146959d26227474a46938f462d3412d868f8242208a0a5cdc11b7e05140a581808d173ea47de46819df20bb477d463f80a618fa17fc2ff05c519de5a6825a8ceb2d4429b46739ce23a1a338c17102a615c2336c749191e1d0a335c74d0d421d12334c59b0a3d199e5f687a30d562ee426f46638186031c0be466194fa2a2c1fa465f8a26197601f83648c6b18d4117465b891e02f423046598ff61fd41d646578d3e224c2b6465597d61a343a683588ca31ba45f58a830d1a1d3446783588c9f2bf457f81828b4f1a642d3464b83ee00f42be4647965e2c92322cbeb053a112a320c2e905c518fe01980c70322150231dcbf50b36087424c462f8b36021c1f4462d91ea2fb2315c1f303ee0d7a314c1f303ee060221bc2a1086d176e37084f48b97172c2ed46259d323aba311ce6d1d0516e67368e888b6f388471c45b59c4238ca2d7c5af0b7e3a6a2d7c4db0b723a1226dc4db0b6e39ba26dc4a70b6a397a253c3070b5e3922183c2c1060e38d2160c2cf0582388a188c8370402138a112c2250621098e1128daf04c6136c6e342cf844a0b3c2538db08bc7178c2f3461fa03a40aa30ed001201d186e7e8832a8c333eb47e046139f063e6a308cf5b1ee118361898f4485a33aec168460b9d7a0b42302ce911d4d07fe0ff8e548c0707fc72943119b5e0b3a112c311044a361a188cd831b390c0e83f82bc859741fc84140bf817e38f214dc0bf1c7507fe05f81ff1c7d08d614d8e24817f180c1658311060602fc11a8dee8c070a6c71445f18536389a15ed08105790e8e83983a28bcf418425d45e5a0ba13f22f1d0390941177e81a832e86573f7c19543179fba0c5a2eecfdb0bba133c7f345dd87fa3fca189cf0706250c36782830c86173c0c18545db9dfe0b5a168cecd05a10b0e76582c2855f3b2415745cb9d8a0a922dfce810b7339ac2dbce5b0b6b39142d7ce31060f0b0470f42cf9b8a098a160c4db0b5e0c1c1678de71b860b022d7ce111c25136e6d684a79b06366212ecd1704b90cee68a825c857b0cec15e84a721190af615e909486770cec26d84a72115136e15e90928943128482684c72085128620c9056865f0cbc82584c720810cbe20c905486570cac2678fea86570ff47fb4317862e133c7f4431787fa3fd2189c313062e09c478b431789aa3c92189c4d11e650c36186831304e23c52189c4d51e450c362688f3086170c2c18682711e250c3626a8f208617134479742d785ae0c2c1388f108617135478f42d789a23cb2168c32f05a2138476d42d189b23ba2161c32b0586138476c42c389b23b9a157c317055e138476b42af89b23b92152c313054a138476a42a589b23b8a14dc29b061a02fc6f582d68537384470b426384c60c2c16882c31bd1098e7088e1484bb0abc2508263054a097414d84da836b3f5423e8fd6836706cc0da80ab08a50d0e5fa85ad0685169e0c386810cf516760c3808300f9162e5f788f907bd127e0ca849e8937061424d442f831210ba1e9c18707a5161e5f5871f19160d222bfca6d193229d22bec1c5187a071a2bdc58d17e915e62c28bf48aef163c5fa457191022fb22b6c87b17d915ae0ca891c83d307a45e1456783a625722afc1eb0bcd155645c8bee8aa722d45f7454b839a1b22171c19505c5151e0c3807c81f703ec5f5454381fa2faa2a0c185005d0c660e9831883cf079c2aa453d83121dfa1c9c39317e114ee1c48bf08a6f07f45ea452d96ea2fd2294c8bb17dd149e5be8bf48a472ddc5fa451f8b0e2fd227ac1870cf50b1645b8bee849722cc5f740bf858a02fc6e48dcb1b8236fc10d824b017e372415ccdbf0eaa3702125cbeb026a36ac6d78d9b0496083e6bf86ed1b0102fe27a82b91b56083c15c8dab0a3e13d405f824b1b3a360c15784a104c60a9412e84db0536345460b8d168a3f0ae46d584f517d6365c6cd80bf0495083e6ca8d9b041e092a05fcd7f017e3602286c333067205f2283ce411062390a26dc4db1a510ae615c8db2897712ec83544fd897641a227ac2b91b69098e1318d54894312846b244f3a08a2d3c82344ed9ebe0e7c7b044e99d26223c74a44e59f62290c7d944e3907e08240c181d30301138676882bb1d9d137e43c8bec89bb23e445943df8dd222ca1d0c53117e10d361a68a70857f14bc0c98508857724145f642a98d561cfa130c3df17e9096e3d1881a84b305ac14e81c284670e3c5f8422f830a18b2115c3a117d9089e4ee89d902fd088e215842717fd08365378ccd14d507fe11384dd044608bc11a8df104660aec15481ff0456096412d8dd11b7e374c6bf8261041a36046bf8dc11b7e35446a980e10de62faa106cd591ada08346c08dc10e4e358a106cd7b1ad235e46c78da3041a36da154c2a91b120afc10d8d9e85770afc10d82bb1b46) (ReplayFast.packedGroup 6 0x2d344be89690ff62fc43eb8377031221bc15f849f02fa098c29e8871043a1ed40b588f3094a024c440868f02a92486323820d0faa2fc41f185ad177613c427384f909f613dc5a682bf0f4623cc131825b0d1e056c411865303062064490837c928b2fb421f8bef0dba245646e87e992f61fa209bc4f717ea25144ef894717da13c41308bf109ee2fbc2d68bbb09e2139c27c8b4d057e125c3d188f304c6056c27c84f109ce13dc15f87a30da62a0c27d8b4d11e620f412d868f122a194c0c1837d039a1a3419e8169110204dc09e856c928f25145f686d306172fd44ef84f109ee2d34130830b114f14bc5f8430b8b5a2eec3d188ff117a2bcc131815b114e1a3c0c186bd14ba2a5c5928b2b061525165f78bed087e23744be897b0fae1b4c26e443f887e276c21f8bed17de25065c28776887f10fc5f7493f8d5220c249dc3570af910fe21f8bed0a5323cc294443f89e213dc45c891e887310fc0c08fb108723eca49cc68507a524de49688b0926b3a4c1298e949267121c38286431263323c3a4492b8ff624a654f8a7692470f141304921839a0cf248fcbf5077619a21bbc0370a820ddc1b4491d8682127a48ac0f30cbd244e2f289048aa70a842a948bb841e22ec39146138db2184a205c6d90815243e45d8434921b22ec484c1ff1cca39ea483c8c10745241646083f691e31b647bf48eb9176398a474c8bb1cc1239e36c8f8091cb1e6457f888e91bb2a0c36e8a6c90e700dc43948cd8dba22fa316c62d0495232e74f8e690c4502b606580ad030123065f6906d177641ba3c6c78d17e1094e129824f030122f62d68bbb102d22ee72b8e5911732fbc42ec85d17d922de32987bc916b00f41ce87b691671ec480c48b195fa2b4a456c6250b9522ae1af83b307e5229e552867491272fc424b805717e214bc18f853a8f93083c44987c8914729fc450c2270afd22563bd8f5684930cf412486f691270ae4167488f95e23304579466797da23fc3334881890a0d643ed80430542070a1d2cf5f074a3d8243bc2af1d3a3aca43ac7a315ed0abe18982ae8b970c4c2e542c386260b0a305c3130c150b4618982d090e7034c02785408b2f165c2af402d884a00b420d4871843a0f2c04d859c8d5b3a843e084e90d5921be3d08bec8c6b192431a415997da0564648869690db16642af48119186234460043c797e20cf41e3465597d620446408654901f203c5fa43139d820a8475f40bf862602fc4358e36817f02fc727486b9c82390c6268e2e8db33ddc7ba83b68c6b1b6431a43a18742149457948698d56043a433cbef10ab23cc125483d92d22d345968b24906b2fd419f8668906706843fe41f983f207d45ff48318d0a13d2417ce1d0b6e392c72686b71c5e16d2415cbb50a6d20660b482010391205e3d18b4d15d92056021822e8c9b193429d48138c9a0e32408cbeb0d1a1d34242480f93b6201a406c97b12fa0e0a405cb2f10132d345924807970a200a302c605100b39f4745480397ea148c65b8526900336ac32bc20f04350c2e56d8bed07ea193c56f8656855f0abc1854313817e3942186c30d0d020c4c7a347ff861a3d0a3bdc30d1e810df61be877a87132fc45798aef16ba099c1c447d192721f42382c0ef0e091ff605c86be8e1325b438445b78be216da3fdc97d12f605fa3fccbf508c6147a3fbc46305c51fd67e687188fe314642af47098c921c223f7c26303051fb624984608fd71c9439047e997de23cc4be87e08fcf3ee43f2c7131f9217723f1c8cf0fa51f863eb824a8fbf0154048823e8fbb0114035823e8fb72fac1ac8c8109091f6646788bf0faf216442b817e8fab2fbc15087d3858a32d42a947d1924215aa21ec77112d610f23e7cbf50a3e31b42bd452997de092c64a85288f9b1a7c5f647cb97da39f42748e871d391f265f58d9702691f1e5f5803f053a03ea3e2c59b0b210e461c88bec8f8727944f4817e8f833a8c73e8e868f7f193c57947bd97e208cc62d838c844b089434a81828f77276c5418a6c86ff0dfc5f747b786d231641b347b58136151a3d9c0b7017205f23d8c70b20151ebe0cc877c8f5b0bac0c047a798b20fb23c8c3f118460faa3c6c05707f11e2657a8ca115dd1df628987748ef70e341bd83a104ce2bb23bccacd19362b4a3bbc85b0d951dd601f81c28ee7059c14e823a8ee31b743b7ca8914d91db623d865e8ecf0fb41f8808705d205f239ecbaf0a591cee7208e43040208240c044878e9a121a399c1c3014e0712398c23b015208fa098c13102662ffa395cbf50e6212dc39584628e632fd42cd857b0aee086419f472b867e18ea09ac21b059e04d46d5472987ce31a41f447278b360fa21bfc6e906fd1c960da861a8bbb06d42ee45f1867617c22e5c6810b950c2e340830a8e470cec12e85af1d690c36340830c8c1b1a043064235867608d205fc33b017d0b3e19d825d059d086e19d825d0435178e27985e28bbf13cc2ef47219ff2187238cc1b5062d1c4e7fc8ffc8e173fe47ff44dd89ba2fba384c6cd0c691c160788643091510ee74982531d2910ce219843b17fd0c8e191832902f91c0e5fa885b176214b237dcbed175e1e8c2b846f997de216c5f788f511651bde1cc839b17fd1bce19e82f7072518c631e8631045d19165f5803f08f61912301c26708b507fe19d860303fe1bc635b8e2e83ff))) (q (q (ReplayFast.packedGroup 6 0x2a360878182950f2fc41bd8c1d07252a065fa8975123d29ee17483e894f3216c5f74a73858a32c41254a69811a299e21683ec94bf1bb436e86448e072fd44f387028fef1fdc0be4a59867a0924046896e94af2cb458d4a5390c21b82528c43b0e7527e604689f912dd293e5f78a4d8b16292642d8bec948b11f43d6c35f07d60fc404687ac8aa705ac2a949c393860602521c04713f128c62868a4494570bac4554a1f82ce09241204a0b811a1f7c1f948a1969a2c823d3c7fb11410fae3d383ea93f302443d389f8940f39c45f68e8d0d5927e6048804707d527de5fa885b0e79243e1db83af0afd22ee1af879091371f242f88e37130216d448789551cd239f445d47359172092a0f4c31f03d11966133853a83d307a4326cbed101d10fe1cb864c83d32fb40f4843f0c5b2fac36e842f11ea2fac467865b165e22fc4fc8859146110fe5f6843e8bb7276c4a0454b8816186221fc1e907032fac36e88cf0cb62a0c21788f5091a1944327852f117e216459789f90ff60e020f4cbed11ea1ba4521824b10ae1fec21f85db0ba607a42a585db8dd223d421f824b0ba6290c42b8a10887f10bc21f86e90c5910fe50b84b5096e28f421f81e9087e152e374842f044e18c454b8aa511ea0b1446888c307ea27dc32c822f0e5a1cd459785db0c8e283449689ff1682060c2a5881083d315fc54b8aa50dd223d459785db197a07a22a5c89b0a9507a654b8aa515021ba447a82c511860fd4521842f0c8e176c5a08927140e20440bf8ba503d218c444d83cc887f1ba421f820d085e18b652187fa887f10fc47a862d0ba61ba41068a43049628aa316c6e90c5a12d425b8a3d085e083450f8a0a8c5b1ba43168a21885e277437ccb4d147d18b652586e90c5a26ec59788f5078a290c37c824b058a098442b88d1118623ec51087fb144e28fc5068937124e281c53c8b4916821f5c1fa8c010c6229240f44a4b841a282e538897b12fa282a524c89b030528f624683c51479291e2e0892084930e5c1ce8248948723d45214a45906605f2521c859049528363c58aff0759282e47a842f02fe1f5c35286e1141a169a4fcc651144a0f32124c24d0491193617a839287030eb43c2878b17d6233c32d8655079a060c65e87d117da25c40bf863309360e04409864d14160e7c133856693ef27dc4fc8778879b193c5688937079928fe3fd8646871b01341c64a3d8cc611bc230424d84a209340c04a3b843a1672518c8cf11ba2334515c8570ff528a6355834b127a2ee451c4a278ff629da512cbeb1506089c50186330701054e0a981710ad928863fd8647058a29dc5a48a791431287e4ee86e914231fec10645db885e092c16288591431103e207840d0a75169e2d385db021e28443278778943b194c02b873e9437099c1194a1991a2230c1fa8b2f0ff62c943bc8b41171a204250bc513057d24862878920941316dc2838980940323d415449fd809a0e743de49fb9d3a26624facaf519462bc24ebcf6d133d1bee5f68baf0f460e5437d868f0ce304ec33849d18d2a273621d8978930f0c844c349cb91e62722338caf304c619c40c149a193420c0a4e4c8c91199271e0778932938b1ffc7ab49c3807215f2153c2a70b2d260e231891c826f04dc4c149c191e6192412d49bf954a20aa098c59902610d3e5d6834f1361154e2a9823a937b095c21149bb89222e143e749b98f46098a4dbc3b3074d26d654f89929367195c2da499b9eda266a4d6c3c5135926c61dd83a6935f166c047823e82631654098479390ae1e043c9853c935b16b42bc49ab9f563ef24d4ce41040a390a124c249048e1bda185c6d5061525e64bc8e40934f1bac316c8b90c592696305830c93470b4430649a1920e0b2a4cfc8e70c2526764738f969337239c7ca48eb817e23aa4ccceb9058523a672688e891f72eec5f646c98ff61b22238c2a108e115562aa8bee87bf0f7c5f7487392962fd220ac41517e9196e32d8bea90e323ec5f740b7816e21c2217c8570f4210ba056c09101590ca6479867683230ca40c888729277235446283f486ab0d5449d4997976621ba499c0f1126522ee45d82ae932b2cb44978aca93271aac5dc86bd0e8a043c327888f15ea1e6c4c7c93d090d263648785b892572a0c368892a931720bc4744989867a1fba4c3c03706d10f7e47a83de92472fd42d689228ffb20043e487fd1b29261675b82c28aab2114464855493072fbc5a68b1917da25f44bd87d70b15260672588e8900f201c5fa44158b3610524bcc3111c8525de7b488f092eb086410e817c92e70e5c18c497190b224e24b7c23d187a08fa4b6c90f1ce52596487862292c73cfc7a949619ed223c47c8495f8d1e056a4aecbf105ea0e5c1bd495b926a255e0e9822492ab39cc3e548cb91722fb4294cbef0a511f2e73e87cb1d0e232a4a9ceb3055d254628d8b20929716942ca8498928f0a7c43647ef86da30641b5415b82b61fba09bc83d026d247648e817c928b23cc5f6413789f204dc49fcbeb0ed92486151848310d923ee47c84dd19620b12437c8fb0a6d196e31c874f0b0d10fe1e2846f0cb50c2e42c893e826f10fc09b8b8517da0c2c3dac9db0f7620343654137826e0c2e36e8bee826f10fc4a289d913ba2fd44ef8bed026e2a0c27884f7169a2fbc130830b124216b45dd84f717de13c427384f909f6) (ReplayFast.packedGroup 6 0xe945eb89348de71bcc59e8ada89cb1a2c4d584e5178d275654e89d498270f947c44bf38e9a2fca0fdc1fb10352f8e0918826978f3e244b0492ba04a2f8a3fec9fb13a22f1a185cbef061624ac07380eb0ff928a607880f914512b9e23c829f15cd30466018bee97c740a42ef49d7a04e2f8a30cc9d70c311f8e3f18bee981f25ec4be88f30dba1f625a7c79d169d30361248a5902d20902154c6490551243e7ce84170d150e1e4b48387121e1b122aacbef11e6155221ec0eb13b210f2605cbef0fae13724d5c417135526fe5ab89be83d307a470e4c09953e19aa603cb6b1541301614c86f69807216c1ef4bfd87662a825fdc95d15412fe65f6885b17ef2fb447986fa97e71a841ee4be58fd22b1a5e3cbbd13312d4e5c48b5290d32a7c4344a29953e273c514490392062a945e3432388de0c8c230490d921a18125f1d05b0bc52f8682d89128497092c5f748158db62052153c5c1054d2c2e5858bf097bf0c6c575498d931a2fc2153c511054d2f7649b818297b70f8c246820c97b32d344dc4b0b85ea2c2a1d2c02300420e925ebc01900360e9250fc219067e287a384c1930e112f4e4bb8b96931b27145e9496d92da26322bbcbf50b5a12ac2bb4bd389da266a438cbef0dd221c25e8c08f0e4d0cde7208e4313520cdc39d4bc38ca62f0a5e6c8f510d12f1e5a4882a978b064c289864a8e13144c3844b9b89da2fc25a9c8e916a638724c0ce2f173520564be88148cdb1d2433689bc91d32e3c4c088e910d721ac5a1473597ea16b420a89450e692f0e02b881a943b2a7c50e4bc197ea16b420a4bbf8ba608325dece7d12c92ede5f688f309bd2e9e5bb898111d22e7643589b297372d8471b88e916a62c2670e89b294e72c245f8424b84960b1453988b905422a8a5cbcf6f1339266674f899897233a7c4a948eb91d639d2486c8eb12192e3e3e485b697131f242f84b778cae16da3f0c7e117dd15562aa8bee96a32d445fa4b6b85ea228a5b4ca9f0f8629da5b2cea913092d8632b85f096bf11ec175872895833aa44d18b5f121a2fb43028e751cd22b025afcbef11d608d42f88e1d0f92365c47c86cf119e0b12575c3b115d504be097810696b3023c2cd8aef84321dca572c5ab03f129e60478730943f04fc4ba499588f629ea4c5ca9f05511ff65f787d707bd1c2619385d30a1117365f786dd0fc511361d98aee88673d2c5f884ed0c210cde1058432836706cc0e0413f88f62b92098c1311c3a233c5f741318e122fc409f898917ea0f1409f898b0cae36ac11a87c91b2a26245fa89950b9a04c405e8a3b010604345ac4131889a00cc31f83370ffa38bc71b89811c8206c47208e430416232c32b8dab0f92365405e82a108de04c4047444d827e0c744c48bf50b36262c3e48d95027e26245fa871705421bf45f789950ba6232c26e8a79007e11342e185cd143e20f45adc367167d04c611d8131020d2d66237847094f305f40ca86c30fae2fb24cac13f1316195c6d587c91b2a02f418e846f0fd918d64b586348d8725f4361498997da1dc653c8528827f262c32b8dab027e2fd43e48d950e2e1bf438d871117da20cc3b8873994e229b439c880d04551dc65f688ff13e21b2442f824a827f04fc384c8c917dd04fe4c587c91b2a2d644c489690b36023c37e8bef0ee2232c3848a05027e26524c4c7c91b2a195c6d580b707661f246ca847b0b36023c32b8dab0542232c5f88773007e1cc411d8361131204b45ad8a0a945700745154b5b820e0ba43d9498988f6023c4c482eb05d21ecc2324b598b36262c3e48d95011e0ecc5f788cb0ee61f246ca847b0cae36ac15088c911962d564d7808f0b362b94521873107d21ecc175846496a738bc2838b2896a3126463b8378969f215c29e4b4b82d22ba41204aa186be2a840c04b4794822cfc58388b48687005c0088bf509620d0a1e0c3c10c5d22ee45c858a85cf0b9c45d4b438f9216d22aac6dd0aa92cfe5a689509177008c00e88ba83f707ec4134b3d84ce27d2594ce3713012c2e5f8802100462ca2451c023003a2c2a384c9690e12228a59cce8b1d412cd64b48a56855323fc1544b33969a2bca598c3b30b360faa594c48d15b52c76587820c962f27744b84b15841a2a0c4be822714e121d65a6887496231af4586c64f13e92c2e1af82eb12e52c260e68457067a22da583c97f063e2c62577c5ad0f892bae17d864095d302a405581c8951b1aac47a8abd153e04f45464ae78b421fc2379cbf1067a14d41c686f2931305a44c44ae5811e166c53d4ae394de33445364ae191f2271a56ecb4d11c92b6e5f8831d15212b261af83ea958f2d3458c4a418a260c7c45a41f38a2607cc2be47e191e61f8251cc6a3148228e2560cbef108a0f7a55ec6ab153e23d4374874482b32fb41c886a317721e8c0ac868f1573060c327893d15ed1bce3798180956f0ebc3604ab591f62ace2d68aec95632fd425585d31245154e34a8bec827f04fc2a94aaf863a28f2495c9cf125510fe21f8bf0955b0c7c50b4aab93fa2fc2153c47f054d26fe47e89be954f26c45fa4a53936e2fd2504c9ad17e9272e42289ca93ab2d5c4cb483393e6294a32cc3e30cb11f4e3e98bee8c7f0cdc31f4339867220ca185c9d50615262e504898a95471f7c550c08d07d52a6e00e80190e752a563278183127a1e22548c33d150d)) (q (ReplayFast.packedGroup 6 0x1694572477190aa1dc45f7485590e2166c5de829d011e20543988bbd10e2166c14e89af10aa245652183b290ab0ecc5de87af8b36023c23d83ff03022fc43d7481591962fbc32289a68f5f2d345a3477194be049239ac9610d721cae43b8ea886472fc418f8322824b2fb40924709853a059c3d74663804628aa31fc011002e1e4a31dc4ab0e121cd221ec0e9087917062e0863a89cb139448745d38ee22fc22e6c7090aa904960928bf48b171c245a844478e12294a208c70910690dfe38487ce8187030c5f7413196a6365c098837e825f265401f87b3025d0ffe2e683ec86470cf43de412597de216c42a40cf8dd22fba061c0c3024a031e4fb8bec81872fc42c58a49018612dc2c588b90ba6104431f8a0907fd030e2c580cf0646030c0638663082218fc2e98463117229241a183ff969a0ffa191c0cf0ba6104412b83c5091a28ec19143ff91f20f141308bed11f61f343d1895e824b162c092885717d904960678411024a29245fa88710ba622e419383ff0c7e23e43248bed0ced0ffe0bf8227032a11ac5ac8aa7011e111c33183ff156d10462088bf514991046067870917da2fc424687a3064e1042384cbed182110461e285d3156e166c20880c70e561fe447d88b9176d18fe40a8bf50ba6033c31f8013002a2abc5f8463f902a2fd40678bf10c7e14bc23187088c7714444a3441188d62fd40618a3b0c761044230481597da300a3eac29d032612044e140cf97de033c0f387d38e062fb2067c5d3019d1e4e19f813e8b9b02cc5e844478b360ecc1f643df8156111a0d9c0a70365034e28d8b2d165e00fc069430b9e6a13b45608610849723ac5038b3914a22ca20d9c0ab04710646289803f0381034e1b3833d02d21ccc0d98242819f033c5f58988819f2ef455880cf17de064461540cf878a2fc45de83270496119c3f680d3019e118c3958a8111f60ba417f8bed102d092e5f7819111f22d3412581e711720562125c1e715ba2fac3678815069e24543c9419197d606440f3830b17d9064612583bb08ce2ef4193851303222fc43f6892b057d092e5f789830b360eec2338bbd064e2fb45f8852f0b9a1c2425b8bbd0a262f145f581e717de23d45f886ab153e26d450e8b130fa61f541ef824b070a120442b8b6903020f1c0c280af0ecd17362e68bea93071b745f5492b819e118a2aac8b30aa924560f3886797d623e4604481583ce1f8e5f586cf15c11e4e54a81e68ee3258c2768bd28aab275c35a892b0a532f844d041e797da079c5fa8770886f2cf445641e797d62fbc36e8bed0fc614a42aa8bbd03ce31dc0c98bf117be205410c89750f2610da40ac555177a079c63b8bf1149e14a45f68bef17d61b745e0841511f62f723c9c03703e514a65f58bed0b9a15545de81e703262fb42e98bef11ea2ef42898beb0dba1e8c5a689150a5227643eb8649102a07ec2be455597d62fbc36e8bed10ce1e4c5de81e7149e2fac5f685cd0aaa2fc418f85130f460ecc2cd8bef0dba31dc5e0841511f6141441e8b330faa22d45808b4b180d219e45c88668f272fac3c981e717da2ef45f58bf1063e1e8c5f788f30a261b7428284f7169a1fa433b869310462efc5ed87d50ca6206445b82731841079e5f588cb17d62fb42e68c17183e0ecc2cd81e7177a2f140c98871078327e45f88893063e125c02b8aad05ea2f943c684b70c5207cc1aa8353006e0f044c14c1797da305c6078bee982f2fb40f38bbd17de30b42558c16983f307c5f78c3197da303e5f58c0f1015307e0f38bf1092e2ef418f8bed17de176c2cd83b314a62b9c43985ab183e1e344388c05980a303260fc1e707662ef45f68bef0bb6166c3e78577182f23cc5de84f10d26305a104c03d041215f260bcbbd17e20c7c24b843f11e61e8c5f586dd0a262d3428187d50fef30945e1882310320e7429d818104ce305a0f3c1e717d61e4e5f685cc886f0ecc2cd8bbd047b2fc418f852f15562ff4564839705ea0bac04387bd00a61fda0f3cbed186230e421b8bbd0a262f1428084f117e2079c61883b317da30e421b8bef10e22ef42898bc517d61b443ea84810f25079e2cd83b315ce294c43985ab10e2307c056cc3d05321bdc3de805308c6021c598823d0c56088c05681e6983f2b9c5f88bbd17c7144c5e28481181a2b243de808700a61fe25eec59b177a144c5e287a316662c043ea8b6b09022ff23c9c8ff0f462fc45de84f10a0212ac5f586d10f2629ce47d8559117a2ccc5ec826715fe121c53983e30cb2180c329833d0fbe19b2539cbeb0e0a29cc3274793969a23fc3d1890317d61b445de8b5109221e4c588c3e3152e10fc0c081cd005a099c4fa8b0d12762f8a3c9cb4d11fe2ef4379cbeb0e0a29cc588864f04ce1e4c5f8848d005a1bca3c9cb15041a1e4c5878bdc886f15942b98581177a12dc2898bc517d61b4421b848117e20e1c2ed8bee870f2ff45228ac906be0e5c17a8b0b05d6021c1c38c1e987330c45de8c35955a2fc2618c3b30b362fb447f8beb0da22b9c5f78bf1185a30c43b8cbeb0ee130c624c85ab177a0c7c2cd87a317d6272c5a68c250faa3032616c3b30b36147c2268c2b969a2fe2612c4f1116e206a610c33d0cb2305a60fc98713052f8e5f5874f0c862f8c2c34c17839a2c325f2c59b07662fea5decbed17de2fac36e8be492db25b45de8b90967b) (ReplayFast.packedGroup 6 0x189e5f5804101f914c629886218f32208a30bc75d0ebe300215bcbed056e18563d1887a8c1f021403e400b9796002a304cbc90015181e5b3800a800f25640034601929e001a001c91b000517fe48c80028bfb245c00145fb9216002a2fcc7ab000d17d63d480068be71b1c00345ef8d76001a2f6c679000517ae33780028bd3199400345d38c4e000a2e6c621000500160038617000917060038615000916f6003860f000900060018609000116ee00186070001002600486010015162e00485ff0015154600485fd0015153e00485fb0015153600485f9001513762fa8008894717cc004449d8bde0022209c5ed001110462f58008871317a400443158b7a0022187c5bb00110c2e2a880088613153c00442e78a9a0022170c4a300110b7e18a800485bb0c3c00242db8612001216cc2e100010b5616f8000859b0b7400042c985b60002163c2d900010b1616a800082f30b34004415f859200220aec2c7001104be0bc8004824b057c00040cf82ba0002058c0b10009029605280048147028c00240a18142001203dc07b000101e603c800080ef01dc000407580ea0002038c071000901be037800480db01b4002406980d20012033c06700090196032800480c7018c002406180c2001202fc05f000900ae0158000805300a40004027804e0002012c0250001007e002801f000d003e000800f00050036000800d0005030e5f78a5f024a030c3b8812f0b360ecc5f688ff17e20c7c3d180cf131621a4329830b058a22ec173430b97d6079c1858bb90c9e162c1bfc5ad08260e22162c2c50b5a2fc43b8852501862fbc37488f9063e04bc54f830b17da199c3d18a01157a2f343558bb914520aa43eb86530ada249c2078a8d02aa162c0a9c15309222b32162cbef025e030c0f4ca9f139e1ba45f68bcd05520dfa061cbef128a07a45f580c317de1b74465812f13aa2d343b88bf1063e21c416282a1118a2fb45dc87a30fd22f0c571859b08fa19842e083a110ea099c50d853b093a30320f4cbef03d20b9c31f82190f6628aa0f4c12f0186273c3748a9f03d22fb21bfcbed0cce2ee43eb89430f1228e4327430b825e22e433342e7811e0ecc3b8812f1662166c204858a83d31fa453541e7953e2fca097cbef025e1dc4374863a825f2fb4097842f0df2038c07486ef0fc104be80180c31f8a04bc3f58bf103ce1dc438481e9049702dc19c8a3112c907a627687710a26092c0f38871053a3e746d5830b0b36023c20b847b0c32198c0f4898902621f1c40a87dc83d31dc40f488711cd239f43398f4b03ce0a7470e8bed1c5e174c4e2889511761cac79a8a090aa610ec173814b12f2365c44d430b907a0c2c7a5424b9c3a08d44388e6911d624345f6877103ce3e747c4859b011e0ecc20b8e7d0a9618fc23d8b5f149e2934534873b1c5e36ac594824b136619cc3fe8137934a10ca098c6290fa904be5f881e7107a00fc3b8851310e20c7c53c81e70ee21c2445d812f0a0606842828410825f079c061877117da3f1409787f5107a1ba426e88e9169a27041138f4b117626fc194865302621e8c4e188f30d2613b401f85131e6a404c224861f20061734438829d1f3a39a40e287330412210441d843912b61f9c7d28aaf09e213dc09b837f1cfa304c3398734955f0c7c061834d8646073458687bf0cb20d3253cc59b076622d43b6881507bf0bac1ef8aa0869b2e941a648e981861dc418f81e7088f00fc2898b4d053a2fb43d188f30a5e064c0f981c504b2076c0fd86e90c860c8c0e68b0d0c9e196458e83ac825f21c47348e1d046a23ac5f681e717e204bc22385d31d52261450388e914f2365a223c447154f20f479a45d390e239a470e823511d63aa44c28a070261137642b84dc888f3d2c2238bf103ce1dc444a85d31b5602dc19c8a4d12cb118c5ef45d38ee221c473e890f025e38745f68f9d1cd207a44d986730ba62a6c358895b0e56139635c8b9b09c9174e4b285d31d5129360f3887112db023c2cd80b71499174e734896d086f1ae42e9843709c9111e5f8812f17da38bc3748771032614bc0f3829d0f4623cc523831f0a2600fc0f981c504b222ec5a681db03f60c8c3de8643039a0e64586864f10aa19641d6844715032c3c5df4a7981862c5c541877103261e8c4798513007e09642be8b4d169e07ec32487a69313030c36e8771032614bc5f687a303ce166c1d9831f0a2600fc12c857d11762d345a78b1503b6162c19bc65915690b9e06186dd087a18d4605412f8ee2166c1d9890f025e293c717412f90e239f47348e1d046a23ac09782e71b562e9c4d98a07131104be0f38a7910e20a9c5ac83b3011e166c14e8e69150222ec2c585ab1c3a08d40f383eb08f62d7c19b812f165236ac4d98ea912d92a067c4898d1e952626339898885cf21c473e81e716b20ecc2cd8e1d046a39a405b8a3105ce092c5b24a7990e20646047859b053a05a40d98190949f064c0f38981811e00fc0f98bc5159107a64c081e9174d030e0618770949b2bbc5184a2b943e00d4047847b053a232c2a14a098b3629e21efc29d02d20f7c0e0477197da1dc24e1c8f310451dc64388771101e2fc45f78ac712fe270c37587e917d9270e5de847b007e023c14e859b102a24ac3ee89a781a622824c4ce690ffa2fb2495c08f08f6041a272cbd309c91dc659a877090ab)))) (q (q (ReplayFast.packedGroup 6 0x60a0a3c147030117e643f85f909bd186e108821302f909fe14a818f04fd0c5e72088371c850af65f2877f0c363f3430e83170579221e12b841a8b7f221c2df488d8a7a05fa2dfc88d180101fe03f8546857b187c7ff82bd2016406481342bd8bce0cbc1d185e50b7e0fdc15e4c6f852a253a635c88b0305319e1598bfe988709ec621828098c72fb43cb88890ae119a65fa82150cd1317e35384f498bb2fac34888db0e390a3614682ab0ebd316646788be988331045f64c5782fe08ba2d8c5ad0b6214b262acb7d0c5207120a6c14f029a2ffa628c69f0e9a1d2a0ccc19902f918e65f587630c9e18e42c34b3798020fd459b8ace989f18dc117417382ce05cc0b04c4d83a20d7a623c13b027a1d12622c8c7117d310634f888b07f6328c43f4c3f984e0fba61ec59b0922148a61dc30105c521765fa859b0932217261ccbeb053a020c2a14c29896612c40be4c23838231040e14c2181aa123c2304c1f853a059c0e14c1797ea2e142914c1596fa0d9c0e1806f02c60602608c03503561502605c97d14d52d8e0b3823a929b2a1453f8a8317d6144c01f8366921717f457648438bfe2bb23bfcfbd082d1a6e5f58105184603fa270d005202d0ff67fd8fd907f9136e7da8fc689b33e347d044d59eca3dea132c2651e9d134679c8f4e899f3ce47aa44c79d323ad2253c4db1d050b5e2538e5c85830b0471c42a5858238ca138c27109c23e3a138c27109b23df2138c27109aa3d9a138c26509a23d42132c271054a0b5c1328f0084e309c479d42a5898e0a942678ec6898f16bc2638eb08c1f061c009833f0c1d00be007800d030a01441b0802e8bc323640ef88428b6706243cf87870efd15260c3869b121512f65b1894c80bb152402e44bb8b6612f20bbc5b302ed027e2d9809e80b7178402d44a1894212ea2f3c4a10bcd300e80f902c97df40748164be9a03e40aa5f3d00120212f967d78fc297bb3ebc7e04bdb9eba3dc25eacf5d1ee526267478ea49237399473c48cb9cce39ea15ed07d057916fe83e90828977418c25d44fda0be13f2250d03709410cbe819832e883340c420c44e19ef213667b184d59e9a134679b827184ca134426a8efd04e23c3a26ac4d51e3913462688f2a84cb133c13284d91d86138476944d989b23b82267cead098f3a5c2df441988324124263903e8833106482943fd87fa133c7f243fd87fa3fc2429c78710a614f2344c19d16a519ee0c386890cf51d964c48bf48ec72be457d87650ec501f60c38085076a01f236acbeb0daa246a412c187104907f60fe88ca8eab0c7c5f846af83121aba271c837040237046df875b0eaa138c0a28bea979f108462f8422958303340c3809b076a084c5604bcb80aa028420f4bc9814602c420f4bc1884a30a420f458f84fa3114140458997ea163c6298588816b073405a487d90fa2fb243fc87f17d924460ef8910820304045f5471d8e3a2faa38fc71f17d505d63d28be702e9027612b809c8c77095c31d416183120582254c1e109511ee60e887b8820b04145f540ff81fe2faa0c5c1d1031501ce0cf807285a7077c169438b87162fc20f5c1eb179d2de65bc8bf48bef07f42fb4bbf849e0fea5decbf5175e216c50d4bb794d633145384621905218822fac6790bea20b40c14bab969a2ea65908cc716312e9e01e807106cd2e8618e8bf08a4314cc2908bfe97372a2448b8a6d12d605fa5bec36505ba0d9a5bdc36d182a0da25bac0d50bae0a1a5b4cbeb020a30540804b67833a0a3c1414b6597da1aac3ea4b53852a09f259ec29504fa2ca6110821f02f92c760ce827c8f072d343c14b058ca608ca581cbf507062b963fe8b74902b2fb43d188f310292b06043807c95630ec417483f0955f2fd45bd8b7d13e20e0a53ccbf5170e212c5bd4a4f97ea276c4c44a4d8f0605fa51cc20b17fd17d640d85f5103d28ae47f879d1035286e5fa8b75199e2dea4f7c8f90e7d27b65fa8bad16e902be20d80af084127560ce8513038926265c28b7c91a7142c2878bfe8ed70304062817c8ed309f41438c55117d112e46788d317d611ec22547658ed21dac600476395fe2bec57c8afd03061d8c3b28c0092b30cf41bd494f856225260c7875e838f1fcc0e38c430381246e342871c8ffb27cc3fe4919960a2c0c600491793e2259c536490d8da229da44bc89711223002410c823190a2082474c8f911d10e565f688ff0d4a21841ca489b9742226a485c67d1049210e3a8884312210e3e29a838e91d71e7c57645318a5e14c243cc8cf10f1161625585848b1b31ac2c648e9919e1b3c45d88be91c71b4438f46ff84fe313c13d46f58dea1bfc3a248cb975223f45ea477f909a1dfa45dc86510c605fa441c9ef110522e639f8c930e81226e5d58c00910727b40bf487b97da220c65b887a90f3238c438c21504f920964f988610dae19ea40acbed10b62ebc43c47fd93e205fa3f4c85b17e91f8615882848d770cb435d47d597da2ec443c47ab97d60a4404181008f530a4410a82808f071e7c40d477183121e0c3bf475f850a314c13f475d96f62fd239ac5d5043e06b413d472b975a2fd2363ca93153a300235dc32502f91abe3cf877e8cf32094650881e8cdf24b41decafd15990ee61de83b902f903f65f5847b010a03f2132c2651ddd19965f489488c772fa4357409d97ce027202ccbe700b1) (q (ReplayFast.packedGroup 6 0x361603c807b0835360e23383af08c132ae7ac8caa9b032fd44f3852c998300fc6604d7f8d9e232445f4d7d89222e1c11d4d7b97da23cc3eb817f0f3a0fea667c8ff0f46221206ecb85199d016e02d80dc9af3074c0c14d7790a21a02601c7dd18051c76049871c9aeb0aec1414d738c9232d26b8c64f127a2bd26b7c0e700021e143ce888c9adb0a3c0234c1b97e20e4c60d82329ad72fc429a8d6980ae14ea6b3c79d0a7935963d0853c9ac7212c3654d61969a139c5904d5f876e14b26aec491170a0fb23b0c75b0ec2060a2adc4910ab61d726adcbeb05220112179c2f305c5183e3d9860e946f095c1338a37092e106a6accbaf10962e1c5bf4ab397762aca6abc3b30446108a6aac6ed0ffa29aa6a9c8f51aa31b3c45f4d4f85221dac13e4827969a20a44134d4d969a206a6a5c08f04753526318864e9a8f0a44064827c99c3278426d4cb591fe096a657cb850c9e32d4670878b195d351625684af1a29309e1208c270485350e0678d149a8302340c04d3f93ce34f654f8a6a81bf0a3c240409f813e037a69dce93049e3a5269cc3ef184e0fc269bc5a10abd34d613e8c33050534ce5978b1a9a632e1c5654d2f876e0ebc5db4cad92fa2c6a5f3c291141f085414348d391a632b2392c969141d1c2e392870a86570cac385472186561c8214dc29b1c9d1c2e3858be68e271c2c80645dd8bba3ed47e545dd8bba1c4a38ccfcf0e31345606b8d149a2f005468b4d2d92fa2b1a39ecbf5042e1cf20d3c6cf034d33a624683e31a552de62488ce890fb21f45f6418d96f22fd20b9c18d02e530461968c108c1f003430745e981d617a267ec4b119f90c9619284ad0601317e4f48c5e9a572a0c3688a709a5306240be488b91162fb2693cbad0a4d0c261848bfe9a4b12b4257817c9a472fd42ea851e9a432e145fa4d1f8dba3476479885b18b1150602985409a3705fc68cc79d108e344a68bcc2918fd345606c817c9a271e1c29e46cd8c921b32688c2bb0d25343e10a8d0d852208fa658c17f0bd3000407388470bd10eae06680d102f90ea61d483ab17fd1bc618382d7086a1bc264fca8314e1306605080a5047d300e5f5808916d1284e4be897b0fad20a64168828941f25fc1b686f717e10fde5078a1315950e8e80190072036300c2f383a3193e0fdc2f28cb1065d1b7e5c981ea87573d7c1d58f6089b7249c2b543a99ec20ea47af433b89b60cea167c1cb1832072210dc7c302fe25ec5354135826a1b7c6c0821b1b560ae405d8d95059d04d65f58d970dda360409a4d0b8dae1a0c4248cfe9a13065c0cd817c9a0f1e3c5978aca9a0b0b7c0c040478476011c120476f8dbe1dba64bca75192e29aa681c97b0ad534061dd87c48fab2fb435488610fa933fe4f486a909e933f61df8cfb85d20c6c63f4cf9970e32d234dcbeb0176044434d41af835e00341968035174d33de01a8364985f0a0c617827a99eb2eb43b24cf385d20dba5d3c17d0ed61502103c2950389080e101820717fd2df65be8ba7030133c65528a9707e933be23e8a7099db0c145e04ce9970a33a2675c85b18b72ec45bf441f8842316c20f4ce988f6339e04783ec99cb23d426f4ce384ce0c143c44ce1970a1de266fca7108b5114e18f845299bb095c40a4cd7928615aa605ca6b1816335a66dc203040e088a66cc97d19af25ec45d4cd588f60fa2667cbad16fd332e150816700d1332604683ec998f2e1c248808f16c5317e3718c5e808b150c02280fe8d830ebc064848d0d8130fe1d882e9187e2ac2646cbf5175e2aba3a3c743191a1d1a48dca8914dd1c9e175836c8c8305940b7816086030ec418086408197032c0c0468191f23112279c0370943066c0e1441997ea1cf215ec3b30e4d06d627981b51ff23dbc7c08f6905790ff627984a086773fe40da83fc858313cc20c429b86760a6a12ec25d06760b02138c25d0d020cec1388fa084cb097419d868104c9129e19d825d094d0a9612e833b054916be12e833b0b5e3aba16bc33b04ba0b5a183c33b04ba0c1a0ffc1ff1235232e0ff88ca8bcf13cc2f3432f89e60cba5f3cff917cd0cae0da8fd306553316180841a834f232465f4069838601a40e441a38346069c0be4c37850630dc14246cd8d9a08ba0d6c1ad035e05f2661cb2716563002485c85710b223cc3d1890b02fe174c12d4cc1852a06740e14cbf91f222fa4f0c9e113c605fa5bccbaf170a2de265ec0b3030132ee01a854280770e7401d836a8b6316c45244cb98522163a65ac64f15a12b564938ad4996311248134caf925a060a656c3670ded32ae5f884ed1ed932a61d185e507ee327a445c56d195e137a43ec88b0d3e21f2653c3e30a7532965968b229943249c5654c9fa10a0c0a13fc0bb056209fa35fc0bb03361afa64ec19d193714942844c9597d6031414a80330a85324e2838e1c991f1e5c41b8822809301240188540991711f4235857e98df02ec637438f97e20c141c74c8984ae1aac20f42f985f210a45e047418dc61b9c0bf45e982fe1e843b8410b824217a43a041038216040c39f471f99121c7a643c7510ea63002642c74d0d3e1d22640c1a905621bfa63fc2fd05c531f601b854080ff025c03f47598eb21d5c60042bd9efe3e5c7d482bc905320a40c14c7b9f4a3ee263cc08b0c5131ce7b486b882030404033854298e322740c1461d8276) (ReplayFast.packedGroup 6 0x1fac3fa861f0f624064813832f0bc5328e5fa8baf101a286a3f8c081012e151a090c1210bae1932090c1210c990166329805885c70bec171436d805a0cf20facca3176a37b2090c12106da2fac6c18bf1169a2fb458c897b12fa0c7410a828f183a14e41e2848d169a1f5c4a089390ff635943d08b2102d62afc28d81f503922bcc578847503ae2eec133828704c20dec22787f082432fc45f68b4d17d612340908d6286db360c147821504fa113c22e8c3709460f145f8848d169a2c8428d886d1b320a2c0eb84750392059c68a8b2d05f60db437b8deb067936666c18b4d18222fc42468beb1b311fc619e802d0ab216943f886f69bdb2cac66183f5174a2bca6f5c5a50059360e5f58d8317e212345a6818f1b332fb4090cb210da20f143d18cb511fe208c09086071632298433a88ff0d7a2cac32787a315e62bc45dd8ba504ce106c643825707b9360e5f88d628ceb2ed433a4d6381aa344e246831d1b052786147821513c130461478d9897173e4c7d284171f71051e3d08d12809f013c05c8c10828305040a344f9907a13e249fcb8b1ac513e627c8697127d37a61e2846f01921182132c26509da13526f3c4d109a9379632986769a8f08546a3477192d22c9213dc79f0ee1057613d815d04f90f4e1c183d28e7b085439e8bec8f771fec3dd4de3917632fa6a9c85b1aa5188642f8d668beb18840c186430be9378615582890505377e19e81cd0c9d377647988be9bb706243fd47b58ff628cc418469789ee1a5c6ed8b8517da203c3da86d30dba12826edc4f109ee36c65fa82151b531f3c2cd483f924e2b4a391ce2f0e451a5e41f89db0d2e20fc5f684f7128212844074c73842e216c13e828e96eb3d2c5f88f3509da31ca41fc69709ee2fd441f84a093c30ac45ba483f97ea0f1427d84f709e213e42738bf119360afc4f08bf50d2e2d3424f883d06ee2fb43d188f30d1e2ca42bc8bbb0c391c8e152883e8bbf177c2f146978e461a5c1db83c5182d32de04982429553036430d46978e461a5c5c28aa91927276c5bf4aa98d2e229e5d78bec90f7086463540dd93a6037234bc72309e213dc5a68bf504c2134c4538697114e13dc278826109a61c8c5a68bed17761e8c47f868f0c391a5e10a8b6705762fb45dd87a304c62bcc2b884df15fe04ec0c186928c3b1a5c25282630c3a137a41fc4351926083a29bcaa90a6d1c8e22c8bf11b62036406b89e1042e13c441f8723093e05f241fc2171b6213dc5b382bb114e036406b883f13c22e1427884fb169a127c0be816702c21e9440d86430c922fb465b83830f7e249c346869f10f617cc6d44dd782ce05f2391c4f716ce059c15d87229b632784524483f8a4a2fc241bc837107e060a663c2a1119e02aa641c17d18d7059c0b049e189ee13c410b891e91bf320c663835891af237c46b8c0091830cf41b9802c8e470edc27884e709f213ec27b8b4d057e127c68a818902c227843d28c6a8de3375c0bf428b85160aac141430990920f4a170c36506d20b8418446d9939e2a7c695420f9b62083c37843a391820e8a0dac6d9118206d226ac6d909a90c4e1078db10e450976107825c84e31b641078db1062609c2132c20f1b620992253c20f1b62129a152c20f054916be1078db10b5d0b5e1078db105ad0c1e1078306886b36c421a41ff9b6207fa484cdb1121137666d88e62853336c473041f5853207d40e44dd78f422bb2635c649103505c63cc8171111d22264448c6a9b6f00dc0174cc788fa0d92654cbb9102d178e46085e3195102ae0b482cf0156090258fc491011e1ca23e2c25f04f209bc6db8b1f1baa25fc4be897b11760c043b581890ffa16c466383b30f89331e663852281f700fc07d481f8c8620fc40f4dd597ea374e2d68dd18af20eca6e7c16b15992c7e6db8bf104f209d458f8dcd863e144c64d4b1f9b6e2fc4060825f04ea2c7c3b583610601371e28d81c4963f059c3ba8b1e9b6f0314060826f04be09d46148db71b8e0b2416a8db71b9a00fc16a82c908f625a41b28b3e9b9b295c58d8dcb8a3611ec32e4dc78ed606240678dc71b932c6c3bac51b165e1dd26e3cbf512fa25ec3fe88bb0a4635f60478d7c9a632fd44ed8c168f0f1e1c69844c7898e0aba6e2c51b1635370e63083629b7b0f8c54f841c9b77060419e82e506d5311647a8845188901be058806f1a0917de24a85f69b7302ac1214db7895e12b43b5416f82de058c0b04db58b5a36ce5248bf4919736c473188ca8f833a343e04c8386b2320c1a44db19cae396410b4daf8e861c1c1174dad80da060267bc47b19ed06660d081989b532a0c511403180621eda4b5c6db151225ac537451d863e1bdc5ff851d07250cee26c833a9b4f2bf43bc4da597e214bc19a853a8f13083c6d582b9060d001e30080070f11368e5f68bd88ad715ac0bf4da19a2a12346c14b1f969a2c7a6cfc5d71a8d042e32187830cf205fc353810a89430a3c10a8b1c806700cc250482584ae20945f64d9d885a02645e74d9b876205f26ccc2150bae34d2634c41b18d210726c7cd8f0a59364e01b817c922320e44884265862609926c8cbaf102d363e65985269b1b06041af82eb07dd31e62488526903f23e440f42f185e20b8a1f8c3f107da0bac63c4d8b842a0a4469a4d8997da23fc3d1869f1115361e1f186c5005a341262dc9e718b5))) (q (q (ReplayFast.packedGroup 6 0x11f42bf44d7872e1c9a1d1c61b18d50b2e1b082ca858716542c842478796155a11bc64d0242134c26b84c317e214d45f58ce90a660c141478b4d046e066c0cb8b1916420d044bf851b084a23040168bed0f4632d447f865310460dec19e82010382062c1ab8315048e18943924237842a048426b84cb17e20a3c6358237078a175c18e8c7f0c2508de5f58237150615fc6f7423797da2fac541857f167e416c0908bf10a6a34b47e2821509ae132c63584d317d633a4182828f1d5640bc4bf897b0bca2fc459f81210a6a416c7e2821509ae132c63584d3051e3aac81783a306ee13cc01b80d104d207142bd8237058517963af8d85059600dc06881c50586179473446258b8a21b2309cd1504f9179668d84d58d0e179211bc2371cd10e8e1a085890b350b2e1a08d1702f90b0e5f884ed1e6a387411a80bf119637646ca87c9105e0a6473b860505a218347a586111cfa3a2c3568eb705861dec7ab8f6d11ce184c8018e2f17d63e746d582b90e4625543118eb3055e2dd44788f971f522f943bf87eb0fea1ec41d187e51716135426885cb05961894721843b0d2a0c42103c03f040d0dc61b883628c2f185c32741f98c5237ac0fc437786420dda090c121169a1f2e5968b2082432d3458c897f02422d345908dca8dc30d044a5469183ae07122f2c8490dc1155e04d841a8a8b3acc1578f3c8a7f345427ec167048912ee21a8e72897325740c0449d886a188a1d3c9551d3a10d452842c1858213f448243698bae2fd45d787648617095c3a443098fca3cf47dc8f531f4a2582173c2e706160722181c64f15e10916147818f059d05d628c8bfe82432fac090817511ba2a0c36e8a7117da2d344be897b0fae1b7447a8aa5152e24e43fd8b21117e1e840dbc8c51bd905d60908beb150605d44b4857e82eb193410a8175031e0a3c181864d02422fac541857f07660484326817517da404c81784491b32416c6ca87c9105e0a645f68e1d046a02fc6ec8e771cfa3a2c3568eab1d6e0b0c79a877b11961814305830d0d6e3f145f58a8317e23d2c67484ed0c223d5c7b688e70c26091421a8e730f963acc1578b7511e2400c0db430383de0a0a165ce7d17da36545f58dab1ac60ae42d7862509d239a2122c18f051e36545f58e1d0f12253c0ee86d3022e0b3c536816712fe0eac17182cd0ad2106a0face411c861cec0e6883682eb19345a6821502ea077e4b48ca482eb2fac090817511ba2d3454186dd14e22fb44bd8beb1a5a1f5c47988cd118a1e8c479868f1a5a1f5c590861d152e07d20bac12117d62a0c2bf8175167d06de7ce8f970bc505d60ba8bec82ef3e943f3417592fe2fc45f58ce912f634b4147864d03be366432683b320b63cd470e8235017e232c6ec8d950f9220bc14c8e770c0a3aac168860d1e962fc427686111cfa3a2c3568eb705861dec7ab8f6d11ce184c71785b502423f148098f9d205e1124181844920b606dc79a8e1d046a02fc4658dd91b2a1f2441782991cee181475582d10c1a3d2c5f884ed0c2239f474586ad1d6e0b0c3bd8f571eda239c3098beb19d225ec4bf8e2f0b6a19340908fc520263e7481782cb051e0b3c1858b4d093a14fc2a281771cfa34b46ca87c91c3a38bc2da882f053205d414781c3006e2fc46c182450ad2155c171816102fa1792181c303059737cc75982af16ea23c47cb8fa917ca1dfc3fa832b05950c0e4bf8bf11b060a3c0db82cf06162fac6748d950f92387471785b50c9a04847e2882f05322d3412284110a7e151425d859b06be0de421282fb05ea12e40c08189008e1fec348830883bf059c0b48d83169a166c1d9835f03be109421082fb05ea0dcc0c08369012e364a0efc7a3117a2eec1338af308462c0418c8c190d220c2468d41b792fe2fc46c18f351c3a08d405f88cb1bb236543e4882f053239dc3028eab05a218347a584ed0c222fac6748e2f0b6a19340908fc520263e74817819b032e0d046f7905b17da39f474586ad1d6e0b0c3bd8f571eda239c30983a717da1e8c73e8def033619340cb8341169a2c845f58bf119d225ec4bf8d2d1b2a1f2470e8e2f0b6a04847e2882f053210442e28303036e23041b485a517761bdc5958af303be33c469543038336065c1a08bf11b060a3c18185690aae0b8c68485e5830e346c043823a86073cd470e8235017e232c6ec8e770c0a3aac168860d1e962fc427686111d161ab475b82c30ef63d5c7b688e70c26066c0cb834106060d7c212842105f60bd42f28d08874f09140db81b106d239048018397086a11240da89351ce63d4c74388771e79091679a8e1d046a02fc4658dd91cee181475582d10c1a3d2c5f884ed0c223a2c3568eb705861dec7ab8f6d11ce184c3d1905b051e404c7ce8b4d205e0e9c45e8bbb04ce2bcc2248b01200606d47a98f3d055e3acc6f9859b06be108c18c808d014a091218cc181067a0c626f9c01f004634ec39d8e9d120f10d47398e868bcb025c0c040818102151a065c425005a032a181d05b1d56404c7ce902f003e008c69d873b086a39cc7438e9d1d660abc5ba88f11f2e3ea45f2877f0fea0cac22482cb8c3e179c48382cb060624142f2832f204e406480187b09be30bec20d4def97da36665d7880d170a2dfa460c1b702d223041b44d83807a0e741b44d639b2a2fac6d582b9094d178e7d48be50efe) (ReplayFast.packedGroup 6 0x19ac3274923923e31d44d847ed89a6132c2bc455798ea147a237c31d0fd90e9e4738cfd165108de4aa83a71d3a10d40e9855680eb2d340ef8bf1124601d4237803f169a2a3a03acbf100ea08dc5a68923007e278423e8a8f86e22542491c94b124608dc03a8b8519d62fb211bc23717e1248e49184cb0129248e63f8095132e248a526c8451afd12e671784b9133b063c48c499789ee265a2f1c99d0bc5265e4cb8b4d12d22c621b4ce691cfa0da24f0ca9f0dd229c24cbc5d7169a2c644bf89e117d600fc4cb80751499293e2e987d6949b2a7c3748a7108fa0d944a849e18bae1b6403a499797e208dc4a5cb4d03bd24c6684875e9217203462d4237846e00fc61d837108f50fc623d83f087a703a407183d28c1f004c00a860e919716ec0758ce08c1b233c6a9430d81d6217c6b741af8022003c0d742d185a20c32305c60b0c190a6e14d8dd8817f02fc6ec42999c9a0a6228ec51d17e11f9618e8da08ceb2a7c6c34665920219d226ac6e91aed0f464ee84d4879f099c332423780ea0254265890b1196134c5a68c7f163237bc10a828f0af208dc1e883cf0fc9242e5fa8bad149d239e0cd88e6919701d45f585d70db10dde0cd83768d532fb442c86a911e60e42460c6430e851ed63d085ae8dbf37046df88c10295172e5a68653183a29322d7cbed0d56339206ecaff0f2a223a04ac0dd00ea2fd467a4081812a02022b3ca8f0dbd0da62d785ca821f05a40e040dd81ba00fc1b481dd03c62d342be895081bb2d3458c8beb01ba1b7408785668dab211445f410f969a01d41b48beb03c603745908a611656265c5f689e1021d159e5a6807506d22fac0ee81e301ba2c8454186dd187629c42be804317da2fac36e897d12f62ee43eb86d4898f3a74263434b8696193c2b38182862705ac11d42af86260aba36acbeb150625f44bd87b511961b540bf879f157e14f2465ca9d152624ea3dac88f15ea1e7c3da436981ba01d45a68bed11e61a4c5dc88cb12162c620c6ca9f14e1037606e8931129630445f680c917ea063c1b48c730319304603a894b17d62fb454f8a830da2328c53b494b926203740c785d71a8e2fac49885d701ba063c03a8b4d17da0a3c6088919042a0aec13e86d313691b5e36b86db02fd0bbe5f8833d03020bbc1bd493181ba063c5a681dd18fe0a5401f81c512a1246614782150505214e3cf8852921b121c498848a82e310d42dc412592d22a7c486410f97721e8c47f86ab04c6043c3a24121953e1d04538410f8ea2121c3a987991232223a06ec10f1a5a01d45f680dd182e0e0a087c075169a2fd410a810f078a175c4a581710bae08545a6848f01aa310c5f682bb09460ab45dc8b2104b6205c28d865304ce2fc4092831d024105c60b88a358d0e2fc20b8c17117d5043e63f810f017601d436c864482e32fb45dc87a30d5623fc13188170ada28d40b884870da20f72087c0750db201d454f8b4d17da2ee435588ff0f4615b444786450dda043c623864e98ff01d463dc6d917d530ee28d8d6097472e8c6614c179772250c40b4be58d4e0f722b3c93d125a159a5c5cbed17721aac47f888b8f46222a38ccc7b0e3120be417829891e33dac4784b7597d600fc07f82948d0f175c34346ef8dde1fea2f2c5e5084928ae19e836e86db0c141b648b99782109464483e3117111b621a846d1c85253e24b8246920b25f44bd8d1a890700fc241851906e1239e0688db691972fb447987a30c3911b670e846c9183074c3b04831839605ac5654801985e1d7c0628b288fcb342413e477f9b2a2fac70e8dab0572083a392c70503051a4638990188d0f123418e8de88c27063c01f82950d2230ba0a3c847028d170e79a8bf11e9613b46f343798b4a0de2299c8010f9231bc6ca44e38ed62d4a264cf5312ed12e60f78e2e8963085425984b10c2511b621a820f09c6390203acb4d00ea077a11bcbf508b2035c06c8c2904c1048637b837a80eb01d411b8b4d16322fd44bd897d1176305a03ac12100ea106e29a8bf0824b170c236894680eb12e45a68121167e08dc58c897f17e213240928bf1060a25fc2d6819b032e0d0461d8074824b2fc418285ad024a12c403acbed12fa25ec4bf88f30fae2fc45a6828f042a066c6848341030e230468d817f0f3a28ac3298bf1083600b41bd825700ea0cf45df824289930dd46748b7b17d512e611b8b3f169a048458c84b9099216b410a85d71a0113265f6897b12fa1f5c4798bf1060a25fc2d68b4d051e14cc5f586dd19d2132434387d709e605ac4b88d6702fd1a1e1a0818912e21fea264cbf1083600b412b883102fe1e7440d88230ca620644ac44b9846e048459f8b4d163212e45f8897f096212cc2eb8da089732fb44be897b12fe2d3447987d70d0e1e7429e881b104605ac3298bf11b0612cc26485ad051e14cc279881917d60d04674802d09711a1e5f887fb0a6625c45f546258b5a05f41a08cc48bcb00b4038c0711a0908de11b880717d915ee725829886e30dc41b2423782422fc429a8237169a16b410a85e50336065c1a082cb030e030403f8bed11fe254458c803f169a25fc3fd8b7b16421e741ba833d104623042bd45e5842a2fc411b81211b3e2cfc299457b8402071a299c215007e0a3c60f87330af60d0416580c100fe0cf45bd897f0a660d8a2bdc0c506ed155e35882248a67)) (q (ReplayFast.packedGroup 6 0x8c616285d517da0c7c15d86e905da14bc538820d08fa0854597897d12f626ec56587d70f0a22fc0bf81a904d61a9433d850906ba0de20c5c23103150b1616284608973313c45b42c5863e0b143748bed0972132610689dd085e1fea25cc8f513ba333437482ed0a5e0f8c52e8a97154a10bc11386310baa06a410a80950a122cbc4dd8a190ef20d440f584a787ea193c40987570f9a1d22251cb991a0d120e57c8afb0c2d0b16162846198ee0b2425b81f8882316ac2fb42c5863e0b121bcc2a1119e150a162c2c50baa14bc0d4850906a21ef2162c21517da0de45f683750baa10bc3e78491009a14bc16e8aa5152e23d437482ed03522cbc284877915960d4457c8afb02d6116c3018811058a22fc0fc885902c21fec0b684db03021f5c0e68d4886f310bc32986e900ae23d439f86a514210b7616d82dd08b50dde2db85070af507e60d481f8812b175405d809486eb2fb42ed437397d61b7446786510cb6193a187c1a502f9078e2468460812b06a41588be680172d345f6800b012a33145f8852f061e215c6b28c3b02d6078a1b8c8991af2094a18cc7a11aca2afc57b430f93ba0b82173c59506f10ab65f68bb90f6908de5dc88f5132628b43788aed15ea174c11b41e383c6077414781c8848f011c0c041f98ed62f9a0ebcbf510b606d65d7875c812b002c20d800b0d6e387404a85330b6e15ec5f68e7d046a02fc73b8e8b0d5a24243028eab130a2694809818f036a10442ea85d7132e17148178fc513be276c4e789dd1876416c7ce864b16322ea4224824712fe3cd47348bf11e961dec7388c1d09da3d5c7438bdb1eda267c0eb818f040e2dec1ba839906e60e5c0fc41d7a006178c2648f3d12a6255474e877f126a125c4ae41b5812a0854147800b0d6e387429985b70af62fb473e8235017e39dc74586ad121218147558985134a404c0c784b9123234d414585b50946075c801843500ea11244aa89df13b6273c4a9905b1f3a1ffc43981b50d2e139c3098bea836b40bc3e58b211e6a146c79e86130afa32ac7ac813517aa133c4cf82ad036a3f1467242ad9ebe0ea41ab886c848f051c170409597ea276c04a42378f362bf448641359b2a2fac6d58d63057222b42748368812b13e404a40f786d2129c27488ac80172fb46628b5d0016091c27b80f711e6096c09a8b1881ef091c662800b0fda38bc4e789df13b603da09ac003149d03de5fa85d71f8a416c7ce8eab09ee40bc2f6821716ba404c70e82351c6e39f45f680bf12121f2c2248cf116323cd461d8e6912fe1fec1478e7517e23d2c0c48e8b0c0a13b44ab89a30c2226143bd8f571eda267c80185e309923cf44a982370b6a195c3e481351b56365c6ca8377092e00fc05b8b7b06e205f41b980f705c615a42ae802d0e620cf2123ccc5001617b43f68b5d17da091c156885705c10ab65f68cc50fda002c12385ed16ba0ab4170c7fb16310ab666287ed0016085c5f6824713be276c4e78f9d108e2fc47a58e1d046a38bc71b8e7d017e39a473a8e8b12ae24243028eab130a26940c48b5d17ea2c8428d887320b640bc80987cb0892339479a8fc509da1dec3088f571eda267c80181b51ea63cf44a982370b6a195c3e481351b2a310c241803f1b56128c05b82ac848f2d743d1869709e213ec5f5824710b6277c1308bbb108627043eb4247842e1e8c3448c2f0182031415d89db10362fd4324822717e2062448e42058baa30420f0c92f1321002e5f6824711e60b8466287ed16ba276c5fa8b1914c613cc3d1868f0c3a2ed44118b210c0e2e946ee85fb001630040f082151a5a34040b5828f18762fc45d5897f1b062afc57882670b9610442e2827710320724173820517fe16541208047061e0c5418c45cb97da1e8c479868f0c3a2eec2a2cbf5136d13ce66289dd05c22fb45ae8cf085c333141238b5d17da1a5c27d84e717d600fc4e082591a01091e5f688ff051e338417087ed0baa30ec5f68cc50bae34b4680816b09e62d744ec89dd17522c644bf8bf11b0613b47a58f3513b6416c4e78f9d1f8a40bc4ef8eab2026387411a8e2f1c6e39f405f89090ce2172c5dd85450baa2c645f8816b0ff606244bf8b21051e314c5f687a3092e25746788abf15e2099c51b824707f605f412982e30aba09022a2cdab0cae16d414c8e771d1618144ab89a3130a18443bd8f571eda267c801844919e2178c11b854509910b865f688ff0fda2d746708cc513b619c447d89b6855b0ab41b082e09a03359c113467197da1e8c34784df0ce215c2198c33105c533c64828b1899cb299458c47ed99c233142d689db0fda314c26584148fdb338466289db13be08543f649578d5a255c358857a8963175c14784b099c33314608c9db17e908de7348e7d17da0a64339823692af3a844ab8c10926724cc0c144c997e23d2c27684c8998b2fb403a880e9987186c6a74c119d421ab421d8c10994b08940cf893495bf12dc25a8ade994703842544adf9a2a128240ecadf103901d627c8074992332441fd41c19b720702559c28f047526f65f688fb1566099c26f89bc986706742508c33123126de10a89b6910f099c4434c7f96520a5414348158e6606023c0c7810a79056e47c8bed102a1e8c3478baf0d3e056a63ac491170a147a027c0b7009e118a608c73b0af52a3e40c833c9363239454f888f1266) (ReplayFast.packedGroup 6 0x1ed607387b485370a6c72080bf046a38746258e4281b72fac36980da86270f6c189461381ce184a279c8df17d50b5e16b84f28b6f00442db490d9192331a34bc2d70d2d23ae2eb8de8899321440d3421d843a1322470c19d11410e061c08bf086f31b3c1bc42e785ce2fd246ec92317e922de63b8ade912323d4526486d8a2625422c6cbf50b1a15e2423cbf50eba334c291484387960884060807e905f2fb46488570893f0f2424f413d91c204f21b8c89d06e1204e4f88d0286ef0ddc41747799a4e2fd2341c023003e1cea33ec03f183d178e17584291a71139e2488b8705c7023c3b940658726019429d414f97e2053c22c80d705c62fd40c483950ff50b8e68a82e905c5117e5fa8baf16050f4e33e84e686b3009c0be414f97d6116422780d901ae053c1ac80930d060f4c10a845e86b31fec0c485e317e1053e5f883590ff6062468a814e88bf0a3c174859b16c634521e9c0930d0a1de21acc3590d4a2fb21acc45f14ca1bb45f5835917da13d410b83d313590d665a68beb01aa1bb422f8a5b14c2299427a80d708b22fc4403814f1a120d643a7874d0c9e345457987a510f50d6610b83590e8a0a844528d74829f0ba40a7441997ea0e0c20c4811844634e2171c01705c5201e10b88fb16e215e225cc4b917e90db65f8836d060a0e4a1eccb8d172630021e6cb2f07990c4e17683d906262b2a178c2e505e11fb625a8bf51176129a3e8cba315e90666289803f08f6114c18f87330eda0ba40cc47b58f3e184c5618af28bbf409482c85de8f57144469b47a1800a03c45a68d708dcb192437289ee8b8f21445c3875c85bf0bac39382df1a71157e2e3855e888b167c2228cc88f17186c5b3477f8a261eda3bcc59b07760fa2303cbf10a6a015c3038d6a8ec3144c10341f18f1e2e1c56841a382fa068c02981f08d5f1e1435747578922166c3ae474997e20f8c22d8c1d06f51cfe2bd8507105d1cb625a84b70b06138a378c2910b3608546a546e1842a166c39846d5969a23aa362c92519ad06d65fa884b03691a7643186ae85e70b94179469789e6254a33dc2eb06dd00c635d803102f919460be808707d518de0b58ab28c5b10a417a86c48c4f0a746a5461d8c560fc2307c7fd1ab1026e04d860e8c2f2fc424b8d688c271e7c44641dd83ba076c29d460798c20e2a2f6cbf50b5a30a42c445e382fa178617482e386c20b8a24fc4b5093d02865f5847b0089015602a80a10841174e14a89488b9705f41b085b7834615022d3c9691235161e14a893081f72fac14a80fa8ad7007c00c809906be10820c6c6d1031915a632982728acf123427cc305005913ce3e485f11c6e15ec4aa44e78d3a13d226dcbf1071631941bd44c9801a0cfc04385468973216c29641259512279c09244a797ea2eb46c044a3842e32e2230cbf50baa19a221ac7c90be238dc2bd85b5086a255473482af9cfa0aba1e1c5131939013e18f804e8703125c1394105810604121bcc8f918b10cc64e78928861723d436a41f98dd231120d7c92d1b4d062e24387da809f013c326414f87860cc20a6cb2f1419013e5f6804f0c5a2fb40278380827b2cec2b3404f97da175410a852f06f2285c25a84b7085e013c52e894103f20aac15981af00a6118c0c387fa809f285c25a84b7147a013c29786e9042a23d4523818b029a285c25a84b7085e013c297837907c61ba410a88f5148e062c4ef89db199a089c439818508c61dac0fc8b2f14760aac159813d04ae1bdc230845b10262ffc202874908ee053a0a6c9410afe29fc541847d08c21dac0fc82ab056606bc329805308c60d043d58a3b10e60534185414f829e12a21bcc37901291186285839b16f50de63748a210d0e292a1b9c785159507861558c66827b12e431b839f03c104ae09e874881eb03d4095418b97da0dcc0c5880686e7062c608435d919e35421adc14302920602187cbf513a633d216eca9f0dd22eda0d5c1ab061d0b1610c817283172fb40c5837317d61b3c467865b0ca20bb447a842f0ef22e345c98a2512e20d6c54b8aa50ff60b140c1878b05ba2cda1adc2ed17d62a0c21783730ef228944b886cf144d0b7644885e0858b2fac36788cf0fa205fc319849b0e5a161a118c491159508be318817e83171a1c374837505da14bc16282bb0316277c5f6822f07c629741188c77094610bc18f892113fa089c16e818508c6087404180b710e60a4413582b30556151c03f86f704ae0604409874903a21cc424d849116d2369c3b0423183162774374822f14ba0b145f6837513be1754130842f044e18c42d585a5154a2a5c1f18ccd05760bb4297831f124208545978a1918ea0ac4155877903d61bdc253422f83162fb437484c88317062c5f6842f096e31dc16286e906ea0bb42978231042a0a4413582b3055606bc0298463030e1fec53688dd08fa08ba0d7c921063e1ef40d786e10ded08be63b8921096e0c7c297865300a6118c1a0808310e6189c37b822f0c0615aa118cbed085e0b1415d86e905da29c4106897d12f61fec3eb86a50562169a0f2c5ab17fd062e2ea831f058a1ba42978bed04620f8c54b8aa505ba14bc18f8b2f085e27f449082bb06ea0bb410a87cf13761de4565859515f22c0457d816b102222fc0d4829104d60acc15588590a121bdc3fd835b06ba0fe446e8d5b03aa07942a1818b0301))))) (q (q (q (ReplayFast.packedGroup 6 0x25fc0688463158d113e49887ee87a70b7400d86d880632fc459780eb0062013c450403180622cbc01288a086d72134137825f00ee01ec11d42df909a166c137825f00f6011a012c84d0b36006c5f8897f04a60b7406e826f04be13ac03d804704760cf403b87b7004a118a018cb2f04a60b7400d80dd109a09bc375825f15c62c6c23e8a830a0213ac25a84b70b362fc41d9807b05be011c11d8181067a01dc018425381d6008c40580eb05ba008c375897b12fa2fb447a87d88047008c00f81690c52091206ec9690edd006e426827904de097c06e801b0046166c1a7816904822fb412988f50d5618521a4c51b165e11d2084c1f704890376426826f04be166c1dd80dd008e033c68a82c908ce282a06ecb4d01ba035c06c8463175204244bf8b1882132fc4233833d05d61fba06ec18104ea03ac06b80d908c602d65a68349164101ee06780eb109a09d413786eb04be2a7c06e807b01aa03440668117021204741d589ef05b20b341e9859b08c602d4543836b17e10f4e5fa89e707a501ee3758a9f00f62fd44f383d30dd62a7c03d8bf513ce033c16e80eb08aa34540ca82cd175a3604454886310ca22ec3fd8a271b5e194c6d28ac687a7302c253436b86d60cf205ac7df011a290c05a40dd953e0b7437581250b4e2fd406c80d708c62cd203dc0cf01d6213413a826f04be166c03d80d901ae113c22c84551a2a118c16482cd14160dac56d407b84de1bac54f807b12620ecc2cd827905ba11f44e98557093223ec4f48ae30ff61e842cd83b304de09e42ab82dd0dd62b8416e80dd0e9a2af45f640dd83062d3406e436b815604be59788a080f721342cd816b01d609d4137825f025e01ec03b862f0dc208fc1f582ed05d6290c0c08349159e01ec16e827904de0f4c0cf8a9f05ba1bac1b543d393a6102424c412f909a033c075827504de09ac12f89ef07a6004401283b30b362fc4551812e87a7033c2cd82dd04f21bac19f817d18520b2453d8d39012603cc62f8865081221721b5c5370cc2193c476866a8693146c597864a83470e5c1b5412f825e13ac59f412f819e0d9c62a833d165e029c09788a109e2068a079c8f9069103b616e884d04de1bac12f80c50192030407980ed07a61b642cd86f1019e05f41a08a7a85bb09d413786eb04be2fac06280c901820f4c23182dd019e1dd445042dd97d60314060825f0dd609bc06483d302fa0b6416482dd139e023c2cd8cd485bb2fac06280c102fa0b244f780c904be1bac13783d308c60b744f0847d114217ae28d865c87a72a7c5fa89e713c2302c23e8d31108e12440478d7d019e05f416c8a7a85c32cac46a8a8b170607aa085cb45164e2c82075c7d30d5203ac5a684ab16321fec5f68857055903ae35482e1169a1bac08588f905c21bac1a480cd01a20b845a686eb07a6047408d80cd169a09d412f80e701d606243cf8783075627bc411888f17e2190c16687ed0c9e14ec1bd8b21039a30ec19e8b2f1031042e5f580c501820f4c05d8a9f11f2030441e8b4d04ea097c07380eb03121e7c085876b13de208c4478bf105921fb43278b21039a146c5978a8f16f50f4e3fd8d3f1632118c5fa4349969a26c43cf8a0c85c3035437580c917d623e44e380d701b22d34472853705c2035437580c917d623e45a6879f13610b8617080e30d4e0d24452868508c60f4c3e884f2869303a4071853711f203245f580d701b22d3447286eb117e378c2f58bf508c62c64590897f0a362cbc59583490ea21d8a170c0d701b22d344288b4d08c60b82428c15b17e91f463a98a990e8913ce462893b0fa10f4e49e8183090e13cc1e9484d93fa21344278851141f1fec56347638ea6121c3b1893d0fa31f4459048518dd627f4454884d109e21445fa84b7096a34541d5876b17d6283654f821b0ff619246d78a6e93fb27f45f580c50182283459a8beb018209d412f847b007e228428d8775019e27bc3b582c906c9283623184a693fb27244a248fd8ff60bbc69444f3945e28b43a24349819209d4375825f069213cc0e182c91a8514de5d988fd169214da2adc8fb0ab527be16a802b02f91dbe54486eb0ede3344537476f92d21dba4f6c09107cd274e4f3818c89e70d2427949b794de29c44f987fa86172fac464830a84f7213413d471d8e3a08ea4d6c84f0ff5221e5f6822b110e36424cbc4ab1b99264e08a8d569323099c1828d908f57022c533461d8c3a07121b5c2eb06d511fe23f87aa900f175461945858b5a161209dc5710276137a1fdc3fb100e15b2416c28f184507f65ab81fc8cf3190c416867892e3085c33340e585760ac434940e181ca03841f445b7817e0a6c2f885331c5d00d606280350b6d25564bd8b228b171ff465645518b161544290841092a7063c103488b97da23ec445458d91f62ec42c64951811e1b8217cc5ad07660be24a4c3c51abd25065f88497060a35aa498c46719dd24be0b58d7c8ef32eb43bc8cb30a5924a6148861b0509040e3558102924b023c11d8d7d0b36149a491c6ed115e0a122abcbf50aae1262490c49116fd220e1478a0e8d3303ac000816b11190d26021834883cb16940f2468597ea220c4f6467f97d62a0c342818a89eb19fc34c84f4923b007c00c83b712370d7c20f45f390b637722f7c5f30bde15b246fc6d1153e0f7211bc17f0c92315a001c003046d) (q (ReplayFast.packedGroup 6 0x24343ef8a90838709e42a2415b97d61bac47c870500362fd413c8bed169a193c3d1854511f616b4579414f80362fd413c86eb016a12ac25a84b707561dac5f588f90e0a0e145f6864f0f462ccc47d854481e723e45a685f50ec2144c41b881f0a1214c40c140b584de09e405a801b914e053c5a6801b17e20c7424680d501922fac07981fd04ce1bac0e1852f02b5070e47c87050a76194c22b87bf0481053e079801b1a8a01ec5f840f3958e053c0e1801b158e000c4538cd917e212344a480f30ae6221a0a7c14f0035070e00d8bf101922fac06a80d701b21bac1e781c3169a30a45248b1916422994291824717d90f3e00d807a848f2b146b341c3949232fc47c8b4d16321fec20d8bec803707f40e188630a6e070c432885b0006006c5f587c5017623e40fe826f0dd6097c45d8d2d0dca192422b863b0d6612f41238b6f1b460f3a123ca6b079e18040bd8b0f041908de5c28b1e841b2b3c4978ad283872fc45a681c30d5e0e5451f41c380362fac5a6883d160e11ec436803f06ca09d412f81c305d201a60b3876a803707f413a826f0dd6097c034820d12fe17f44be88bb11d213242d38bf11142146c45a88a706d6155c3ab80ab06be29141f58a710126023c04687fd03021a7400d81d302d61172106cac700d3097c375826f04ea07f410684c917da347447c885b0e0a01a40b585f30836359c3fd823714d501a661385130386010c0348bed10b62ba41b8835f048e2fb442d82670bfe0edc4f986c917da23e4073879d1af615c447d8c88848f1d545f884f3187a091a11bc16b10b617fc4f98cbf046e1c5453785cd0ffa1e7434c42379ace08da106cbed0dd607f4133800304ea09bc42d8bf1092e33745d78c690ab61614106885b000607f413386eb17e2125c66e8c690ab62ebc137896b15122edc69787fd122e27cc21181890c26214c1d5863707b6127c3ae8b4d0f691616520855708460d7c48685f2841b2fc406680d11a4a08322abc3b31abd14de2dd85fd1aa913ce5388bb708fa144c26b449581821dac35d82e90cbd120e31484fc88bb121c440445580462b6a227cd3314260d7220dc8330d4a1bd21e9c4791a6d046608a811918d107f65f681fd17ea09e445e8544834f2b1c0d385b313590ee65978b2081e729944bd897d01e501561af818100aa0faa1b5c9db193d0b8624a8bfe83fb07f4120c7a317d907f65a6824103fa0344066836b063230a46928bed11422aec0eb41fd969a1bac18c87c517d60dac17081fd11f209141c2c6bd17d90dae57b88a684a72aec59242418482094c18ccd9117d9094e5a6827904de2fd412983b2848309e41378dd517e21f145f5827904ea1bac0fe824117022e0c03d8dcd158e042c4508d2d12f62b146f1869d118a1ff418c8c0084832fc45a6827904ea3734450836b10c609045f6436b9a5a1ff4119431994fa29c217bc97d1bc501ee5a6807a841b000c18287c517d609e413a826f0dd6035406880cd092e08344be897b12fe0c040be81890ff637544f988bb14e216c44a28c69119a1c3c412420d892e08345358a6f076e11f46ce8cfb02fa2fb46d885e30c8217cc68e8181199637346e242ef8b0a2fd216fc16b159d053e064814e85bb17ec411425397ea15e45f687a3156909163278483118109065d7831884671ddc5f6410993ba24e2079c8bb0a59000e0018bec806300fc28d803081db2cb423d85eb06362fc2075c77917e9037626b818080f709e413a80c9029e117458c8025964a146c64d400397e2037413782790006163401280d51b0202ec5f580cd01a201ec13a86eb04be33f40be88f3031216346c089cb1bba231446a81670eae21ec11d8dcd04821e94049810b105e33fc44f87fb0d8e0ecc64b89e70cd1009603d87c517d603741378279000616342d787a50d5623d413a86eb153e31ac075807b000603640128d1481d722fc1c289d300f62fd413c826f0006374a03dcb4d04de09e4001858d00f61e8c579407b84de09e4001858d01ba01ec3758afd01d6035405d8beb04de09e4001858d01ba1bac4798391102e2d346ee8a33145e21bc462866114e103ae47a86ab10fe2a3206ec00304f209bc42d80b597ea36a203dc26f04f2000c5f686ab11ea16342fc885b1b6100c66e185ea80571f5c6ee4025877233ea00dc7950f01000e3e9802509e22d3405a859b07a60dac16f803104a60b7400d80dd01d609d43758c3b1632192c4bf8bf103020cf460e8727130e000c03d800305ba006c06e802509e22d3458c897f1876094c1e982df17e20cf43db804304ea213401880eb0c960604393847d183a00ac2cd80ed04de1bac12f83e315262a743a482ef04ce0eac27980cf0e3901ee49889e9092e23f2001c2dd003603740128c3b09e22d3458c897f04a60f4c16f8bf1067a09d401880eb0c960604393847d00561bac4f089e900062fb2015c02501d6106a012c59b07a60dac16f803104a603ac0128c290056009c03d8109030208cc5f8402585ba006c375802513d203cc00d802513d202d42cd83d306d60b7c12982dd01ba1bac5f8833d08aa1fbc60d847d059a2b8c6ed83aa84670cf417b8232816b0f4c16f803101d60bac314807b048900961e982df04a60b7400d80dd01d609d43758bf1067a0094375897f1a79009654f844f14d60bac01281810169113e54f844e88ab) (ReplayFast.packedGroup 6 0x8545378bf1135e023c2cd897f007e11ec5218731067a2d6a06dc0e717ea0ddc3e48d950cae36ac11a827f1c5e38dc2bd8e4101b603a668d8bec81b71bc40d88d8a814b1f246ca847b0cae36ac15088c9042a2d5204fc3770f92365438d89d317ea195c6d585d518662294333407986ee1f246ca86571b5608d446780bb190201da000c9e901d200043e48d971b2a1c6c09040779c5e141c20d4063940e2612013cbaf109617a457240258922166c0eb401b803600940318b4d004e2fb43d18baf03ae27dc5998a5d04a501963238cd918b1009e012806304f2006c013806500f20ecc4a28b4d107a2c1c13a826f04be09ac4368b47114e01dc15f8bed046e2fda03bc3b9163234b452e897b11762334490890d00ee2fda03cc37500c709e40138db080bf017c03181c480ef0d7c55083eb05ea0e5c2f180770e920d141b0834702ce20b2032c279004e36c400d8beb04de097c375806506ea2cbc0478a97154a2d345928a5d12f625f46f188bb08f623444618c3d07ea1ca4176820c80d31c8c3114065907a01945f580c1004e09d4137825f04f2066418f847b0efa2ab4289803f039a0d9424a816b01e60bb427383bc80cb2fac01288a1165e2b1c4bf8275167e081c12f877500362a5c55283e30dd601940ee82fb00d101964508ac712f634b447c8bed169a027a013c02500361bac0138bf500ca01e45f580c50182118c47c8aa5152e22845638b4d17da25ec4be809f8f4600ac16e8dec80f32fb45a686eb11e601e42178c5910b228fa03cc01b00ca00945a688f304b6194c3d188230d1e2c1c13a825f0dd621b440c809d09e219643de8ddf13e9019600d809f00f201941f1827504be2d344508b3f160e1dd44a980cf03ba0b343b5409f97d601945f6802500361bac04ecb4d0f4622845528a97158e34b46f6897b118a00aa032c01b04f2009c5fa84b5063e12dc297825f00f22fb4375876b04d609bc18580230a2601942a2859b07a6296430188bc80f723ec24c407997da2cbc217802717ea04bc25a84b70ed62fac47a835d10b21fec40440658a72104202dc31f1555009e012802704ce0c62013c02711f62fb412f827504f209ac11b85730a5a006c0128a5d169a1e8c3ae8af304a5009e001801b07c633746344025804e009418d84cb0601009e01287c5060a006c1f1802700f20b5425680a500ca14ec5638a6100b501e60138079000600943e2830500360f8c03d831b00ca14ec08c805b8022005402d402780f20094182809d004e01ea04ec025002e004400a80030f8a09d412f801b022a045c04e809f01b502760018025002e004400a830500360f8c1e48625005a027208ac3e3022a2fb41a489f7169a2974592411586362fb41b683b713ed01e6012826f04f213346da834305ee005c00a85e0804f09e413783430f8a2fac00d83e304ea097c37582d905aa12b403283930cea2cfc0768474804b070c13a827900f2009c18f8b4d0049009e03c81c3022a000c182801b07c609bc4bf8b4d04e6194c01388f904662fb40b9825a846705f46c28a5d0b6101e608a8b4d1642146c1dc8ac712fe070c001830500360f8c13a826f04be23e403c84d314ba0d64119407980360f8c001827504de097c135827900ca14ec5f68653004e08dc12d8173004605f403c8d848387000c182801b07c6132c2668d8511f2070c5638b4d12fe0ee429d8bed0ca6009c12d817d03ba13f208ac01b07c6000c5fa84c909960452264cbf50b5a09bc13c8dd0898325fc28d84ef16350d661828d85169a14940ef8491170e02ac63488b5183206044ac88a3004e1304641405b80b2016c06d407980360f8c001826f05ee05cc1af842300f20d646534297852e171428c8596858b12cc16244bd87a22a0c3d344af97aa3d2c7ab445d80ae14bc29d445782fa0d046f84425844e01d216dc2db0166109220dce370af50f6e111879080ab0ecc02a43cf8f921b446cb4385811e08fc4d78c78865b0cb467b42ff810a151a17bc8fb0aea357a141c8b917d9091e0ce80d518e62fb2122cbeb090e238a11bc21710b60a0a0fec47b046d040e2dd88ff0d922a7c0814117822e047431240cb80ca032a0adcbf50b5a0ecc2c4414f8e0e1d2a08acbf1060a16b46c281fc81a32fd41d985ec80632cb401840a581a203346928c290006097c137827500361f145f58bf507c61bac5f88305014a29741db8d3317da367442d89cb029e012c08a8119179e156c0ad40a597ea2fc418283e30dd616c408c8c690132053a048c0a5012210820fec4b3185227bc013853a83872fc42578d250a1a009c139415b81560d7a0a7cbf517e20c141f180b5067a2d3458c8bed14ba17cc4018491121903b669988cf12f60bda05acbf106f62d34583401b81da006c5f586eb016a070c47c838481db006c0e6814f04ea097c41e8b4d11422b1c1dc851b007e25fc103873316fa11ea00dc14f04ea097c0ad88a10eea006c067876b059203b200dc14f02b6097c13a88a10eea059c137827900361f3c248814f02b62b1c4bf825f04ea22843ba8b2b17e202ec47c80c517ea07f4375876b06820bfc5f682ed0cca09146e7415b97d6056c05a81c384be1bac1378275000607f4133801b17ea053c6968ac712fe17f45f8849701a2033461481c317e22d3447d856f0ab22fb447987a30fae00ac4e589bd0ce2))) (q (q (ReplayFast.packedGroup 6 0xdde1a28b90854b36ac15c82a486eb1adc2bd43678d6e1272053c761014e1df21aecbf50b5a105410a43598b5a0c144a7434980360a1a1a3c0e90f710d1673e849c866b2ddc2bd8299173907fe5b08e37053201dc584402783fe009a12ecb6104b90cce7b7899e86371ffc25743198ffe3d62185c77b095d0c063bd8f5885370a6c73b42f78536242205fc0bf1ce90b7605f8e7685b302fc484420f841e16e216bc20f0c450b0e1078e728227044c5fa42bf8a9a1542157c6e30cfd069616b82ae82c306940b0410d866a0432151c9db127d091e2ec8246852f171c5fa4279854611fa13ac217124500d6190803484bf217c6b241999b1e2fd20c3c9e3033103d607a8bea81db11e414b406392ce279436240278c0a009a022c04500da0834515402780c60b42000c027046a02fc13a8bed01da009c11a80bf1212061c7348e750c0a182c50383770f920f3c6cb800104f202fc7348e7504be0f3c65f806484f32fd442d8cbe84eb36ac32b837704ea39dc3058273940e39a4135cbed1cfa13a459c425f812a38bc71b8957100908963558bb9199d061e0768027046a02fc0c387c904e5061e1bb82750c1639f412f40ed804e08d4076402797e23874013897f063e34ca013ce1d004e17c405f8909044a09e45f8822500360a5401f8e1d04d6063c13786e90a26112c0c38225007e38745f8801b08961ba42f98bec830f2fd42ea82bf08c6061c110876917da215c37c427980ee39dc302860b17da281c73488451c3a09e214fc0bf04eb242473b860484df3874097425f9cee3a2c3564225804e17c4076c0bf04e9009e01380ed1c3a009c3e48d9711f20de45a682251c3a195c6d58095025d08965f687a310ae216441187f304b503b62db827480cb215c42c8a0e804f2fd41e787c91b2e387413780271c3a2fd41e780ed0f92365c32b8dab00ca35dc75589a304be0a6c4a08e2e80cb39a40ff80650c1a2fb2032c0bb17e209ac75589a31cfa097c4c4829b087634ec717833d056214d460d82fd1251009e5a68027169a387447c8064804f3aac4d18bed1cfa23fc01387a3175e39a44dc81ff13121a5411281bb8c86209a076c18f1c5e0a6c13a819d1c3a06ec3e48d970d9e03b43e48d970de222445f640ed81da2fd213aceab04be268a137c7c91b2e19244be849a84d709ac137826b0be202fc4848321001a3aac01a88e71c5e36ac71b873f1cee18143058a070f822fb47348e7304ea09fe42282798dd2231c6ee42759c3a16d423682739396365a137c9a30be202fc12f426b8642195c6d586be84bf39f45f68909131218142748e691ce9096e3fd8b2484a70a3c43842378b4a0b0a10ec013043908ce22e8bf082db11ec5c383e905da341a0b2c239049e15c20a2c3af0bc504b60a2812d17c905860b2816d096e0582106c2eb0a262052103cbed108a23d462041e391e23d2c26841dd969a1bea0e4cbed11fe1e745b241c3851e2752068cbf50b3603420d8c17d006e172a0ccc861127105ce2d0829f08d2157a099c01b03c504865f5808f08f60a4465d41198956175408bc2150899045656b881c82272ec41c1852c821b176436040f58e3e1212079cc3b116903a644c8bec817b1bdc3de401d8c361672000c01d06ee1f246ca800101722fb45f88ac70d0e01e205cca65158d01e64bd897d083100761bb87c91b2a195c6d58001017a17645f8833509262ada000c00106ee195c6d58bf1092e00745fa87c91b2a1c5c37e871b0e2208d4150807901d20bd45f680f5106623fc7178e370af6390472188410bf603cc1db89f10d9210a442f879d017103ce401860901e503a603c8bf1003a2fd400083770f92365438b86fd0e361c4432b8dab046a0a8408686571b56125c5fa87c91b2a1c5c37e871b0e223904721873b108217ec04c8bed1066044c30480e91005044e5fa883301d203ca086c57b1c6e38bc07acbed10661ce45f688ff17e2125c1db89f10d92217c3ce818f1322359c05c816b0c5607242608c3b0c2d03a64f8891d01d21b2447d8267060a1b52079cbf514e229b454b880d113614b2074c3b7084610b2052cbf105f6029203cc3770cae36ac5f88497003a2fd43e48d95046a0a8446780bb0a0e15ec71b8e2f0562015c0978079189214bc3f082170422084c286853b05f608ac5d3825701e9036e47f8c508173108c5e0825711f6137a052c3330a75007600083770f92365432b8dab046a0a841d9801d119214cc05d8e2f1c6e15ec7208e4315361a0c4d4820b06be11ec01f8297014a1f246ca86571b560434099811303ca1082052c107011625e439d80a511f63622052c68315360d7c5e0809f85ea2fc200ec2a1003a0ddc3e48d9512a100762cd83770f92365404786571b5611ec00e8019025a22ac23882e9017202943d9401d86ee1f246ca847b0b36023c32b8dab0542007417582e908ca1ecc10c8b62803b0ddc3e48d9508f6166c04782a11156007404f40a592ea1dca04fc7c91b2a11ec04786571b5602ec4a8846480030ddc3e48d950e3606344f289eb0db2274c5fa82350dfa000454f87170cae36ac15086c901ce062404f8a6f0b4e25fc5f880a518de314c2e285cf1c5e38dc2bd8e4101d211ec01f86f1135e09240df8366813f0ddc3e48d950e2e1c6c0c689e50dfa0004364809f13d61b644e98bf5153e0a8406d88c90b4e) (ReplayFast.packedGroup 6 0x97e3c2825e85ab0a2c1b342d387563202126cbd7049a0ea2146c289051907260e48bec859b063c18e805301b231f20ddc7a311fe06ea164ca9f09f109c6138841709bd0afe05f82d881cf1f740c040e381ce038c36d8b9a854b085446e42a39d5622b2146c2930ded072642f81c881ab035422840699b2a01a45f5428b9b2a0a945f542699cd201dc7388e2f1c3a2d0c0da40699b560ae4034421f868a266209ac21f1c5e04d20b1d02702c508c64fd843b0461094e1d785d9064d08c64fd89990d2a25e424e4135826a273445641a59cd238bc26389cd0349087e2a988ac83e3402426a41cf8892134a0e5c28f163906d673e8e8717da21dc4e8837880ef2e2403b416da04e401c80a816389a6177a045c08b085a0fba007cbed001e051e5fa8b87036903ae260836281c32fd44f380ea810b13344d0400f81c2021400781a7031e08540ec8c2e809b12d425b83a2801f01340d3816d031e2fb40078bf1006a0a8c5cc803f052a07140e5849b0a32145c06782ed06820e8c00582d5059a0f240d3818f042a30bc43981e0801f003c070c04d17da0f443fd8146801f003c042c5d5158d003e5f881a702da063c10a8c2f0462005c0c7800f039e13f2026c1a702da0a540c783b3043e25fc0b181f10b9e17142ae896917e200fc23d849303461eac28d85170c52072c0b580cf010a09a43b582c901c20f6c169804c810b11ec1d9828d0446021455885ca83e3058c1d981a7043e05b414a818f17da25f40f88bf1042a15cc2b280ed05161434249860f0a36145c23a878683e3069c0c7835104a5058e1d981a7043e25fc0b68295031e0fa44b48bf1007e11ec5ef81a3057e2e1c2b084930f56146c31481f1039620c43b5816305da038402642bf843e0fa45f88bdf057e0fc43b581890ff6166c1d9858917da1a9447f888a87e3069c0b6821f12fe25a423d803f17e2068c2e285cf052a063c14685d30dee1edc3f7851705da088c0f084890952050c28886290922126a1f4c1a7043e2fb44be8bf1046206243078db0843f0ecc0d3816d052a063c076803f043e2e1c1f883b3052a063c2ea856107d10fc629885830aca30bc14584930566145c11183db07e2127a298cac71869127e176849a843f127c0b683b3031e0a5410f85d50aba0fa210fc49f06a2069c1d9816d031e0a5423d803f01da0a342e98b530566087c11085630926145c1118ab10b962fc2291c4b5096e138a288c1a702da0ecc0c782950926145c23d80ed051a088c67343518b36069c1d9816d031e0a5407684930a2e2fc410a8c2f051612640f28489056611ec11183db07da0d44651449f8b3636c42ea816d031e0ecc14a83e989263712169c0a905a50e8e3b58b3c8463063c1d18bdf006a030459e41f18766063c14a84930a2e00fc076828d0ba60acc1ed822305da0fc4418408588f6088c04283ef07da0bb4118416d97da05b40d3878f17322cbc6508d0705da0f44658818503e206a42ea8bf10a5e0c7c24f8b291a9e144c25b850883e32fb41e885e909e505b60f883b317da17a41f4856502da02145f8803508c62cbc2c58d5887d32cbc1f485d511410fa62cd8bf1006a07c41d9812f096a12dc59483e90931143629c850c87d311ec3b583e900fa021420383ec83e32fb42f48523175e212c3c78b2f03e2183c373897d0c622c942888cf88a4736c42ea812e8a232b6443e450d856617da238c69f08e10cbe817832e845f1fec11744f98da2169a117c741045d13ce3fd8d32888725cc220c44108862ffa277c6ef19fe1fea12ec6b704b9134680384d089bf3ee42ee44d58e26406a269c7b117d113463d8901a85b30b6430242f785ee1812267d0590bcd133682c89128993416c2f343a386c21322007c00f074511b6425846c889723dc41542bf8766112a081c0e301ce040a10cc54f057d058610c8160841f0b0c10741738a2205ca01ac00d00690b0e14c82c280ff01fc0be425d84ba15ea259c2e90061102e2058bdc852f0e5c33d41f988f636320d3c1f909aa2fb414b84b3034e07e42c085650352133414a8bed0bb6144c24944cd97da2fac4648d5303f32fb40fc8bf5099a2fc40d381a9052a029c01f8761096612d425b876b18ee14bc18f83e90a820f2c110807f18fe0cf40ea87bc899b2fac47a88451391132657583e8896712cc0d38c348967069c5f685d5052d12be2eb8d12834f2fc400d81a70c8905be259816e895b0a543ba404d867a01340c044799d0e0b0c23c84ba8937371c4184493807e187223fce9501d23a4a14bcbf5175e0a5a19dcf89082e0cea23ec3b3123511e634186de88eb0bb41ed43fb8d3e0fea238c7590e8911be3fe8a6c86eb38dc1ba446d970e316a0b8c4bb02e104ce2ec8132864f0c9c2338c2088d71aec284446997e20c1424b860688cb3aac00d445d88fa11ac53a430389560c0a228c3bb08ce11ba226c5a90b462ffa0fbc97f07c61144535404d83ee0134039444b8b4a164c2c443019e7a0c0220ec41d18da108a217cf3f099d0a161da8d9a819b2a7c3748bcc81030334109808085030a146248280885316b427c4077853201dc70e4421824e14ea0ffce2f03fd10563748d3e87d300d40be43cf833a0a3c14343c997e20e642448392877b10fc0c0410597d60a4408243b9986e2aa437f4299971e15ec14c886a85bf0bb416f437982e2)) (q (ReplayFast.packedGroup 6 0x9745038eab130a2fc47a58e1d0f1206d41e18f89131a243c15f82d10866105c7ce84ed138a18642698d951712038473480bf1b562fac15c825d140e3aac4c28bf11e9638743c481b507863e244c6890f0b3608541d989f9057e0b4421984171f3a13b44e2861908ce108c1378a9b12c2400c7d283670e4222cc0f884df09b2123470e8beb057236ac5f680e11b2a2cd44c885c308aa1162269cfc5099b1fd4195846c874f0e9c7e287f506560b02236c41709da3e7459a8f350d7225847d287e70d2207c222cce2f06d1109e5f68beb169a1e8c47f870506890f0e5f88f4b17d6365470e878901c236ac15c8eab036a2e2473480bf04ba281c4c289c5057e0b4421984ed07860f6e5f689db170a1b2c1e4c80d158d0f0e1d38fc5027211621d3cd951712038473480bf1b562fac15c825d140e3aac4c282bf05a210cc20b8f9d09da3d2c70e8789036a271430c80ed042a0ecc2eb826f10e6400c73e8bd3121e1c84160836705aa3aac5f680e11cd22cd405e81350b850c1e183855313f507be10a8d6c817b08540c7899d1bc20acc0f781ed017909be75580e11b5636545f582b904de06d422c438f91f62ebc529438b9f3a105c5f884ed0c310de6801844a84df36545f5826f0f110cbe6ca829904dd09ce3fa870b071503865f580e113962fb2070c0e117da2fac6858905158d04e680184171f3a18643f58bd30271038609780e08273243c19740e197da051c0708eab09620de47c4827317e23d2c03990131c3a03547e284ed200636545c4829905ba0b6420b8f9d14ae3cd44d186110a961fac09c40738b5a01ca139cbed028e03845f880d51f8a400c20b8f9d06f23e247a584ed1b2a2e2470e829905ba0b6475589691e6a268c308854b0fd612c447f89050d4a222c039901302730b043fa890f13362254139898480e72fc407683b3074e04e4039437997da051c0708bf101aa0f22070c37917da11b435580e117d61b445a68bf112e223fc445814f136a0e3c257437997da051c09784b120060de42eb8fc5082e3e746ca8b891b562fac15c825d05ba0b645f684e91d5638741618985134a2fc47a5843307860de42eb83c887873e242a587eb078621dc73e83da878713b45f582b91b5636545c4825d05ba387416189850892400c2eb8fc5082e3e744c6890f0fea134c1e189a117c2109c26887e71f4a258422cc6b9166a3cd21e8cb6b03010f265f68beb1a5a11620f5cbeb11b607ac3c78b2f12061b445418b9907a20f2432a863915a90de626684b117da2d343d1837917da23fc3d18beb12061b443a78705152e151447d8b3315f22bec46b81eb07ea16fc48843798a8a23ec1bc44cd896216b42a244b189262fb224dcaa1097e2daa249cd2d0749112e26984d10895116e3a7863d0e8d045e2588116865f1fd4160d0030892124a0f8d00308920cba0e7c1f1200611240e782c0810b400c22484d309a20212160c42707fa0b021c5c69117de0e2c4d084cd0892109a0c5cbeb0da2062a1e4c5e917d62a0c36b83c9196102161c584270109116668c84bc88170aec382438f8bae116406c80d7185215e2197c6b5204a2fbc19784d486d72f4c4b0840b1356126a1accfa5178d0cce20b833283d72e540f540cb8a6a0c145f58aab01960e3c1f1839706d62a82160c359204a0b044d0438f8a6a0c145f58aab08b60e3c1af836b00a6194226ac2c106b22682267c6d1030e1eea264c88903061e5c44243318da22a0c48583308817105c205430797d60ae46d58d95130a3aac4e58e69060e113c70e4307860e083c10f89cd13f513064bc873b0c5a1af225dc9fb13a2087a24fc30117a61ae47a5444f91ea113a24dc7eb0fea124e45984d30897275c213852886eb2e241ba8076885707fc5b08374865f40a41974427a04e0cba1fed00709c10c6679f8318858340bc16043c3a05e13221c5d02f099d0d6681783fc86670ccc5ee42c385861f0217cc4bb0f81078e0f18b9685ab25dc7c9426584ca2fc2026cc77009904e62e78138843317541e1406985aa01a206ac5d701a9080e5a4844a82df175c1524139856a0862039cbf111ce33f417c835919da125c1828d0902fa10b4213842b02de0cf40c08203009600f4039838b02721482040cb81173e2dfa023c28f0102375c0234475851e02ac39880871a110a1e5f8831f05621e34146828683d72a2c59581ea829f34646858905029d0d8e1b184c10fdd053e54f88ff0da21aac571821b0c92053c36643c987922faa1e1c4ab078511464ed8b8519d5110e7208e43135228e2220cbf517022e7c29343e788820f9a211c14515411046175844287d334941e1431d863a176428983e91a8a32721f8c51b11690f263198c5c84bb097403b43c3863e0f0a192c3c9063e149419283051582144c473828f1a4a186c0be8c9d02ce17242e88c270492306a1e4cbed13962faa1d4ce1d05ae04d44568bc512690a0e2458c4d050502661d9842d0ad60264211826711790e9668c860e826b0b5c09a433b97da23cc1e442d79b2a2fac6d582b905ad044e7ce833a81c7038c089424d874a2f5c1d4824d0b3e309c4b781691a810fa62ec81ca87b70b0c74343c9969a19c21d1c2b308210de66c487be86cf3e7420b8718834b131c2a981a481d303a46384351809e38721a2c6bd0f7d06d670e82c31cd206d2193cd1510f1) (ReplayFast.packedGroup 6 0x9745038985004e1b4410a859b007a34ec3418bed089238bc5f88b4d025e23fc145804b09da3d2c2198e1d08ea033418c8963032a33f45e983331cfa26d41328f9d121e1f2c6b982d520063e9479a80cb06ce1c84138844a80872fac36e8bed01c22d343d188a1167e0854479828f0cee208c03281690402071c021872f0e6e12145df8cb6809734ec73488ad1cfa01a2023cb4d0caa17d201ec12f007a2fb4025802500e6011c5de89f7076e2cd45f88057092e02045fd4099811a27e453d8974810303cc555404780e603845f6804b004a00f45f88057092e25741d9828f0562063c10a80ed1582006c47388830b9e30341bd82fb008e06c2039c04b17da22845638d2d12f601cc0258bed1a5a2b1c4bd87d717e22d343d1803d11e62f0c41e8b3f116a056424b895d01320602039cbf503ae117c562869c809701cc5f68081042a01cc06e80e10b362fb45dc8bf1076627e419e804b04ce0c14654404b807a2fc424b8bed0f46306c1bd804b15422dac58084c3166503765f8803d01aa31ec039c0e1007a2fb4039846901ba04265fa8baf0f4634b44508b331576323206ecbf1092e015c4ae82b11582239c2cd821501da26741d985cf14b22a1c17d817d008f011c2414073969a105c7ce8bf109da36545c480e11cd202fc70e8299140e3aac4c2802708663d2c0ef8f35112a186406e8f891336243c0848bf109da36545c480e11cd202fc70e8299140e3aac4c28f4b169a077c79a889501ba3e244cd890f004e10cc7ce84170c3200f406a807304d23f1480984cc82130f0c7e290030fea1fac0428269061103766ca8b8901c239a405f8e1d0532281c75589851e9622545f687a3007a2fc424b84ed004e10cc407809901aa01cc19e8fc5202609a435c8139175e2644599837b1602012c1e840cd82e20dda065c38303b900f65f680cb007a02065fa810a807b00f45f880cb0102404c0708beb153e1b445f68bb911fe262c4e38bf30c9e21d413380ed051e08542cd85ad14a6056c2e784cb181a2c1201ec03d01962a7c5f58bed1206274c4f38c9712162e04137403d8102404c0b78bf10196033401e40cb825e032c5f884ed01c22fb440784171f122fd46ca8beb057236ac7348e1d041e1e247ce8b89017e097450382bf166a0f0c1838d2d1e963cd47e289a5191a0c2c44a854b1336243c3fa832b11422b1404287e71f4a258435c81b51d5627dc5a787fc81970374040901301962fc429a8aab01c20a3c10a85ad0b36056c23e84bf18320f4206ec0812026032c5f88b4d02122eac2cd815b076603745a3849a821303840409013019604245f89003051e08547a58bed11fe0c142768beb0da23f142d68d951c3a1e247ce8b891cd202fc6d582b904ba281c22482bf1d56261416881b5063627142cd841702b60ecc2a280ed071620f426585cf0fd63cd41b6849f181a1ae41f1890f160a1fd43c18379162a0d643f341cf8b361eb2065cbeb02121b4404090130b5a2fb45d78bf1022e166c1d98cfd039e0b1429a80cb1556301a0e7c10917e202048098beb01c22fb45d781170766105c2cd8f891e9613b4368828f1f8a16b46ca82b91b5639a470e820f0f123e745c480bf04ba281c15f8e2f11fe2cd418382151e6a269418588950a96266c551868b067a1fd40f7832b1d5606d435c89611f4a1f9c0e781130b8613041b44117899e2e144ed885f16fd042604090130b5a0f145f88305091a159c19e8adb17da23fc1bd8de4810304bc0408bf517da0424085c4a70791020608480cd02122fac08b86d91f123f140708d951c3a1e245c48e69017e36ac15c825d140e112415f8eab130a0b440da831b05923cd4180810b02122fac08b86d117da240c4e989e71a7e2034040826e82172fc47a584ed0d72400c1b540cd97da03345f586d111ea302432786ab0fa22af44818bb911420194112887502162cac44b898e84df2a2c35588df190e042a08bc1170212175c1528bed0d562ee45f58bd915ba049624388de822f2fc41378bf1021200f6070859b0776085413989f9067a175c2338bed17722fac211803d0da22a7c09287b70a36238408b842684e72fb45f58b8506610426097810917ea2fac15c8dab17da03846ca8e1d0f120e9c7c48bf109da3d2c1398bf1074e04241e1427384e606d475587a31a5a22844fb81d710b62b144f889f3111909ce6ca8beb057236ac0708e69041e2fac7e284171f3a36545c480e11cd202fc6d582b904ba281c15f8b4d17523cd430586b90c2225842a58fa50fce0c1c4c6890f04e50c1e0708d95171239a405f8dab17d60ae412e8a07060e2fb21e1c3af08ce2fb45a681df1a5a02e46468419092225541f88422874f042432641f1969a35ca084c12f021207c45f880e10766166c10a89f9067a07be5f688f517d61b4448183b30b362d3456388a11a5a2cfc59a8b470f46042c4bd8b2b00ca1edc1af8aa115922914015804303a60bd404988c5090a1d4c2438c871bda225c5d285ad19122212084cbf103e22cd406ec0e1042a2fac2cd8bed169a2b1c6968b3f168e1e8c4bd8065021222340b5863703de0f8406e426f803612ba0f8cbf11e962fac6ca8e1d0f12038420b84ed1f3a2e2473480bf1b560ae412e8a07057e3aac4c282d1036a10cc4e2861907863e244c6890f074e36545c480e11cd202fc6d58beb0572)))) (q (q (ReplayFast.packedGroup 6 0xa4c144828d15da0df4133865300a2147440d817d00120aec4c98734808f011c6188037100e009a023c03717e2125c013831f17da201c2ed859b0766294c57388730b56011c3c681a71809011e01b83b3004e2fb440385db0b361f3c2bb803d91e6009c2788693004e2fc418f8497087e23cc3d18513169a140c14787f6806f00dc01e8beb0da22fb401381a917e20c7c2978053007a2fac01b8bed004e2fc429783a3063e06a448186d11506013c32a813d1bc20ecc08c8047096a12dc275805f00ca1f9443983cd171a281450a8a710fb6321c5a08b0d0c060a341e986f6808f0ecc5f58a830da219545978669195e061c02340538b360ecc1c7806909d6014c01384b517e212dc3f283b30b360c7c2978aab165e15cc042809307c618b402a807314aa2022039c1d104be2fac368807b000a1d342a480730ff618cc237407b804e046403d409384be2fac01381190766166c36889b7148a01ec47f86bc80a7294c4398053010b16f407881ba80a7024c1f1805317e20e8c0438b310806101c1c9821d051a006c04240538ff2014c32c88bc81270e3c013811917d61e8c47f8b4d068901a61d9859b004e2fc418f852f15560e8c0d48beb0cd2142411b860d0a16143c6f086f717fe088c3de848908e6014c21f8068810b0f4c6f086f681030ecc2cd8027047901ee0e88bd9030501ce5f586d10fb6091407a809305421b82034c76702c22ff2032c027096e12d45f5813d03d605345418903165e1b44078865b03160abc15088d910f2024c68a8065152e0fd41d6816b0f0a08ec1178491107d01965f58a83029a03c40c58b2f0da2116c538822713fe280c1b9405f804e12dc25a8b2f17d632bc04083270cb5011e0138bf10a5e2fac0d4831f0a12143c0278de115060e8c368825f13b608bc3fd83b314ee232c11b86f70c0500de5f6803d008e017c0138513178a14042788bf100d200f41d98bed008e017c01b81a7004e144c5e2828f09020192034c59b07662b9c529803710e616ac0d380ad15ce2fc40138be2806f2fb401e804700be009c2788501096e00da032c8ff0f462fc401384f10a0212ac5f586d114e62d3447f87a312062fac368802716a212445888b4d11fe009c379403797e2009c0c9851316ce07640f6857d0f7a00dc1aa8341128e21cc05e405f8aca15cc2c08027096e144c5e28beb0da20a3c2408bf1070e009c2ed88b70101011e01e8027186900f65f586d117da166c1d9804700ca009c02384ab17da00f447f805e80cb126447d802709562fc418f88ff0f462fac5a68d4d09e222f44af86530cb21af202fc30d175e1e8c5f58b2f169a257c2a4825a808f2fb401e83b30b36147c1ca830d0df100f601e8bed004e166c5738119051e011c0ce851307661e8c5f8850109e201a45f880270a260ecc2cd87a3175e019459989f916962c0419e8b6b00bd01a624c88fb0b5622f45998b0100d22dac5a58c0d00bf1ef402f8bfc808f009c0ce83b30b22348c2d588fb004e144c1d988ff0f462fac3688bf11666019418f8b0113f22d2c6068b6b0302067c02f864f06fa0f8c35e403d807a0f144ef8bed00e62fc45f58a830da2195447f87a3008e2fac5f6807315061b4432a88ff0f4626ec5a6881b0c860f32023c027063e2d346a68a7109e219e403d403d97da01cc5f58a830da223fc3d18655004e2cbc0238679035e32bc24882ef16a223ec01e407380e60eca040cbeb010901ce5f68073004e02045f8801b033a0a3c5a68027063e144c47f87a3184a208c40d839d072e2064329818118fa1fc4231407397da02040398beb004e2fb404088b7010b2ebc08b4073804e2fb42558bf1063e2d3414787a300e6166c2a28ae711f616ac45e8c0d00d22bca040c9bb0cd2009c0ce851317d62a0c47f87a3175e276c3aa8b4d0a122fc4005852505da020434685ef1445020647f895e80f7194c32c830280e7009c27887bd0ca632d2034caff02f62fac48186d111fe3624243864f0c86045409188390cc203d2032c3a503e1015e17b804b86ea0a6a021c42b053500f65a68263008d009e013802b92fe2b1a013cbed004e2fd4085802b007a015a015c0e1004e2fb440784171f3a36545c48e69017e0cbc5038f89007a34ec34182bf1c5e2fc40978b3509da38747a58f351686182c73e81710c221274801821f0a96131c4c686b9121e258439083671f4a02143f384df1f8a136405c85c313ee0a8a013c027007a015c02580e1042a2fac36e859b17da2fc40218b4d025e1e8c56388a11a5a29f452a847512f600ac1018cfd036d012e070821517d61b742cd8bed089e008c23a828f17e20efc67e80ab169a012c368809c809709dc5fc807b084d009e01e80570096038410a8eab0b3600f469d868317da36545c48e69017e38bc03b8bf1169a04bc3d18a07004e13b406a8e1d08ea26147e2828f168633f40558e7d04d2404c80188e1093a0c6c3e588ad1e6a0c6421781e306661fac032888f0b862aec16a89ab0fea0b044858b1880cb038410a859b007a04bc23a8bf12006012c06a8fc51d5636545c48e69017e01dc0138a07130a09a418d8d3b1c5e38745a186831cfa12744568b4d0f963cd418c842f03c60ccc3f58cfd202613b409c890f07b61fd47a58f8908d9012e01e804b00af04bc011404b9d5636545c480e11cd202fc6d58beb0572) (q (ReplayFast.packedGroup 6 0x8a05ec08f0e62254430d8d5f1436265205cc00f00bd008e011808f10b62ebc3ab80b880472fac68f802281730a74056c1690472093c25240ab82d60592050c00f011e0a4418980d280033cd427680010c21027605f8a071672294420d409b8242040430d8c030301024e64b845d0a850236007821105c501fe30d807e810b1dac083407b8b9209e203bc29d007e144c33e8733011a15f2039c5d50d11015e004821702b101560048add17d61b3c02a834f00ae0142032c05500a1017e5c5800880af0024433405580121f8a028ca950011003e00780510bae17645fa8bed175e02e40cc4051801e03246898bf0808b00fc106400f801e01445a68bf100362fb44e5827f10da124c23d803f052a0674053804480a3003c2588bf1001e01442ea819d04321cb45f6884b1ab22ebc5ec83b700ca2f7c02a40538682115c5e58bc919d203ea028c14717d901160e2831f008a03fa021c5d51b1602dc0d6400f97da010c029812f007e0a54007847b13962fc400d8b75014203f4028405397e2010c00d847b001e014c5a686e904f61a044278a3e80a70a5401f819d014e27545a6881f11f22fb410389cb191e060c5ba80a103a636b2028c8f308f6228425980aa80971f0c54f86d1031a086c3868be480872fb4025814f200601ec224800f169a012c0288bf109da38bc0498e1d1b5626cc02181ff1a3213a423d8eab1f8a077c69684bd1e6a00047a58f89082e2fd41d98f9d1cfa09ac4c2830b0a961fac44a899b121e1fd41bc805312c21ae443b890715361a0c0e7405197ea2fc4028805717ea0a5405d847b007e1d7c088808f020d015e23d8d0909662382028c2210135012e03d8d1917ea23fc04e86450dda2d343d1804b0d562a7c081886917721f0c10d884909ea017c55c404b801e01ec5fa8093013a19145f884ed018a03047558d971c3a0344717804b00ee2d0c6d58085130a015c1688b351e6a0c2c2748f4b112a01cc43b8e7d00a102ae684803f052a2d343e58677160e21b43298c15174d01ce5a68fc52026077c79a8072813b00fc14a847b01761a6c07e858705d22fc401888a0812701ec097408d8d762df203dcbf5033a0ecc03d405597da17540078295033a01546888800810f05ac660408585f20b0c34183170dbd01ee2ea8461042a148a028c051062e241a039c6b9027101565f687a30306222402a8bec80d32fb44c581c90e8101965f688ff18c5017e07c85c101de23fc264405591fe0fea029cf9d082e05da028cdab066a11e2023c28f033a0d245b3403d8f4224ca012c2bb136900260048bf5004e2fc418f8025007a2fb424b8991046500f65f8803d004a00245fa8027064a30aa01ec03d17da0a3c0128bf111ce00245fa8ac1004e0c7c4c880510ba2172427b84ff18362f7c124861b008e05f2028cb4d00122fd40138bf1004a239c56087a3175e00bc1f482170e7a2bcc3ae89f315762b0c310825a808f059c613403d97da00240a3402f851e067469a402580122fb40128bf5061a2ebc5978b4d1012096c40689f30a5900960138bf1004a14bc18f8aab0a262fb45f586d100122fd4147848106be2ebc407802f10b623d43ab855707d62a84522803d011a074c1cb82f516d60f1c3a4865318a21d0c537828309161d3c262879b16261efa017ce7d1e9600245f8802517da203c7c48d951c3a2fac15c8dab028e39a410787891712097416e82c30d6e087c75581b5131a243c0288fc50fea3e7420b829f134a10cc2a590030e421124276802f00122fb45f582b9028e36546d58e1d0f123aac0da8f4b0d722a9a017c9611f4a1f9c01784d12026058c18283fd02262fb400481471cd2387416b8beb0da2009c5f880250a5e0c7c5558b4d11fe011c2e188ad0752256c1cb87490e0901460138bf10a5e0c7c555851301be0d7c0c9848d161605cc1d78467059a17640c08c3f0c36344c3c584450a7e378415986f703aa0fe2012c0531f8a105c7ce80511f122fc42768beb00122fd45a680471e6a3d2c5f68baf14f238746ca82b91b5639a41078e7d05ae069435c89611f4a1f9c5c4825d05ba0b0c3c48231112a266c487829f0c1618442a587f50656009c5208449033a0a3c4c888ff0f46144c18f9003005e134480981630a4a0ff408985c3026a3aac42d80250aae19dc4108b0510320e5c55040539cfa119c1d78bed00122fd45d7802717e20c7c02885d9026605146898eab01b2035c1f4901317b207d46528f4b00a23e245f582b91b5636545c4825d05ba387416189851c5e1a5c4c6890f1f3a105c14f89a50866152c5f884ed17da03dc4b1896106ce0cac7d2800917ea2ebc53c8e6904ca136426f802e80a300243264047965a1dc201ec0270a262f142338757051e1204211403791de1982017c691200611240b64009804e175410a802717da00dc023859b076600240178bf111260c7c24b852f05f60bd45558bfd02c20b4c01e8a5310e616ac2018b31010e06ac1d58286807b347c5f5402f8012011c1d9859b006e009c5e288070326069c1e0400997da011c01b802f181e0022017cbed006e009c4038c2d095600f2004c7a3071e0ecc0138ac117e20c7c24b8009096a12dc23181ad0756014469a86ff02ba00bc1be8293056a0d5c1a9839b102100265f88497004e0c7c56081190766166c2c8823717be16ac0d68d35169a) (ReplayFast.packedGroup 6 0x2fc4031896912fe0854007828f0066000c4be8005044e25ec5f88215001e0a3c0088a830dae29c41f18cfd002e000c4be800f0096239c04240178b5a02ba008c97d000a089c3fd896912fe00fc5f886831536019403b8083150a36ec0448bf105fa005c008803f042a003c002828f1352390c720820b0d062a6c6dd87c70fba028c0a180b10b3211346de812d00a5020e5f88003000a089c53883e3153e020a03bc00f011e11ec5ac8076806702cc5a6800312fa0014113897b12d225fc01f8bf1042a003c1478e4115061b5c53883e308f62d6437881a3037e07d406480330f4103260578bed11f626e2059c03f011e11ec4d781a30f8e01ac39d40af8d062a6c047847b0b3626bc1d980b3115502165ac817c8107005c00882cb06820b94214873a80ef32540be406592f61d02031c055158d017e6148215000a26a47218e410416276c4ef89cf05e61cec2f682e708521664072405597e2001402a821517ea276c39e405580aa001403180030baa141c147819d01aa0c7c02f803f00ca07d417a8397129a337c038c07505d5017e03185d50a0e0a3c0ce86b11c863904420883b000a017c4cb807101aa2d340558047057626ec25a84e317da2e345c987a3137e03243df40718baa0ce405b84631375018e002805f0eca0156002820500be276c4e789d9076e0bbc0388bed0f4601dc5fa8bed0f46011c15d805f1352390c720820b0d622a6c01081d3062204ec04185990f9e018c02a80fe8107011c15d8bf505ea2fb4439800f051e03940f28431083a095c2b68371135d01de0fa8afd166501c65fa8873008e0aec0ce89a91c863904105868304c22d4425a84b70b32138c0728bed0f4601c401082f5015e0c442f282570276136c2b688af0ca6047c09540718e7607d40168afd19c5018e5fa819d001e12d425b855909c634343eb8083030a1fe202fc5070a260674055831f006700fc47d8005051e0c5c358808f08f60a5c39d81cd085a00cc065805f085a11ec04783d705d2107c3b580a3020d017e02f83b301e1017e1f9859b01e100ce216847b011e003c1b78cf307ae0f943b5810700d6028c687830f083d0016019802700122fc4042803300120c5c3588bad17da1e8c07b86b1062e017c5f88077042e2fb442d807100122eb4013819d063e144c5f5828f1c86390441d88410d060734351873b067a001412389e71a6a018c29384410b92174426b877f170611cc0de86c70886309c4988255056e09d207bc1830c9e24f45a68af6810b2fd410a85d5008e0214076cbb917d90216013831f17ea2d3410c80ed001226a47218e4104160c5c358868300a2073439d833d04822bb444782671602104426e852b072500165f686a3000a0c5c092407180122eb4013819d17d60a3c2ea8219100e246406a807100a101de333800880e30aec6044033810a2fd4019821717da2ebc3ab80f6806702145fa850700ee023c14786b10d062a6c1af80f908f60fbc6ae82ed00e200840e681f50c9e22c46e7851b095a30fc019819700fd03fe5f687a311fe1a7c2b640f981ee124454d868306be003c03b808f051e1ac407c8507051e067407b80fb845a1df207ccc2702d611ec1f782ed159a193c0e68d8c81ef2a6c3418077011e2b22059c2db01221cea042c077001e0a3c10a847b016501de23d8507076e0ecc39e83b1011e0a3c042800f076601dc41e4085929600fc04280f917e902163b58285020e2fc401f800f1c8203ac19080fa80ef0674055803f0a262fd4047828f076e0ed414280f700ee021419640fb8e7602140358365037e309a042c3d5058e1dcc3ee808481d7068c175839701d503e6273880317d902ce2cd808f17a20fb405987df0e7501c623d8b350e761a0c720803f05d634e4038836281ef085c453852c81eb167c11f831507d903ce0688bd081e32fd445340ef93ce2fd2072c48905c1038e29689f7094503865f5808f05222dec26b82e90135037e5fa8527124a0b7c0fe407f8ed60a1403f406397ea2fac004806313ce038a06eca9f0c861aac3a5406980122eb45f586d1153e2fcc028864300d10366604872481af003400a8cc281ab1bb4374827c81a30fb408087df1979032e1a5839f17e1000e0018a3481930f6454b847080cb24dc337851504b101560748bec807b193c41481830f320d1a001cbf1042a00240138beb0192175c0018bad00aa1b4c032804704320aec065803c80cb03245f5800900c901560048beb01920154032c74d0d42237a02ac00900062eb45f880270192175c10c8b4d0942239403240038bae009c10a8bf1043203240048055000622dc48f4055804e128402a40cb84322b72064c0c904a6009a064c48f174223aa05ec0e517d902b637686e9050102ae289867c8083003c148808f0dc22ebc47f8041001e0a4404786e1175e085c3ab852d017a061405587fc80831cc42488757155e218442f880d0d8613cc58d80410a3605a40e040ab975e1e74055862080af02e442d802311e6032c5d78757019202b40478beb119a2d340ce8057121902b65d7885b0eae2ebc42d80ac81970a8414e88cd17d5032642d8baf004e1d5c14e808f0192003c39882148193009c0078027011e216c5d78757004e0a740d98731175e12e406489f3004e0a743fd862104da05ac18682ce81932c6c28d80271a6600fc08740238172))) (q (q (ReplayFast.packedGroup 6 0x4e006801f004e0a744bf836102ce3722006c02708f600fc07583b5004e0084014803f08f6009400880b9011e0a7400a80c1020e007c009800d1252104c0bc82ff01ea028c0c0806d029200ac2be812e8057145c0ba40298426085c012821106c22fb4041852d004a2fb40418211003e009c10b8021011e0edc3ab89951592186c3b5804880430084012c0b90b36009c14e808f042a1cc401380b90b360a744d789150766009c3d7401f8056009c05c802516b2166c14e847b007e2fc401d8029003e0cfc50f8099005d00ee05c859b004e0a74047847b007e041c10a87dd0e6200be313833d03721eda012c02f004e11ec0158025032e066c1748285011500be6848027005600940cb819b002a01fa012c02717e2008401f847b01d6066c0c0803b05d2186c05c802708f62fc414e808f134d00860208bec803f023c2cd8a1f0e61007671780050835006e4b086b90033131c002849c802300640638db3002230441db80ef0012023c00d8bec80232fb400881088037020c02b87570015006600c8bed0fd223cc040801197e2006c3f48083004e0a7401f847b011e01043ab81071a62004404681d71abe0ba402c8305159201bc03080b5004a1004006801c803300bc010801f0032031c60883b7154212440eb8bec805f00bc2538db2805f20f40048513007e00bc0048bf108a611ea00ec0c1002a0072009c01301ad032e14880b912a1026e05c809a801f12ac007835c819306644928bf48167020c0714025807e0092058c8ff01b9029e14880a68083009c0208bf4815f003c6d840ab801e1512050c0b91a19027e05c8d0e812302e4378408981d203fa017c02f17e9015e02b8bf4810b003c2aa4083975e2fd2040c1dd17e901de0078b5080eb003c1a14073801e0bba038c00f14a501a66be8bf480cb003c41a4063861a2fd202ec80d17e9016e00787ce80b32de45fa405590262fd2022c38317e900e64f98bf4806f217c5fa402390c22fd2007c023170a02e40078027011e166c577800308f62fc45f68baf1926217c4068b1b00620ba43b584cf0c8900be02b8bec80472fc40178b7316da003c01380b9076611ec5e8859b042a0a4404786e100460ffc1f5899515de27e419e803f0ed60604050810706c20c840fb8061003a101405a402f801e009c23d80b9001e009c148808f0dc2166c10a83b307da0ffc3ef818115de00e44ca876b020e0184012800d003a095c115402381721bb43688022804b0d846848ba68047023c079400f80462fb4012885b001e2fac004800313060ab420a89e7153e2af4538870109dd003e00780b9011e00bc2cd8bed004a06a4148847b076629a415e8037042a1834398805b01a100de5e28044805f2e144ed8bed0eee009600780b917da2ebc2ea8003042a06a401280091972031406084630de205ac01789db17e214bc18f8509170a14545bf83f7101a15fa017c00f042a009400485d50b3606a4017808d1a9d00be0128009076604fa012cbf1001e02e42cd8003153e279c5f686ab035208542ea852f1232072c14782bb05661bb450e8a6b12fe2b9c60687bc80472fc40078bed0baa201c01180b9004a2fc44b6402380122ab422884b700460202012cbf1001e175425a8aac801f2fb42ea8215033a0a3c012800f005e016c02c402f823217540ce821517da2ebc0e58c73067500965f5800917e2015406a8219008e00bc5a68024801f2fb408c88ff006e003c378816b0b36023c10a8d0d175e19e402e81190f46166c047800f042a343444e805f969a1efa02ecbed175e03fc6d1803c806f2d345f68beb00ba0c3400487a3175e0464579805f120200da02fc7d50df10176004800313ce2fac0c6405b80362fc202cc5d5042a01cc0ce872d0a26031406080ab08d61dac3c989db00ea0ba202acbed10b62ebc10c833a80a7026c07082eb0a160f9a025c50f07a500ce37686d10241005e00b810d17e1005e004800317ea279c5f88017000600243e94017969a129c39e8247063a2394004800317ea2eb42ec819d051e2fac03486d1153e06545f983b908160142008cbf503fa075a005cac917e214bc02d4005800a002c5f58009061e000c36c400b800a193401f8bf10d06390c720800b018202dc421873b06220cf45f6809f11fe005c36886bd190a0f8c0084017987211dc00580550d6e005c7218e4110860c440098015001a02dc39d809f0d0603041a0801d04ae2fc419e803f13522a6c082875b02a2055c02e8059016a2b1c1f18a6307b9005e5f88e431c82002c4218311016e1cec04f868317da0cf4060803f000a0a3c07e88ff17e21b446428ce90023194c05a400b80060014031897f002e019400b801100c625fc5f88215001e001414789a91c86390410586b113be273c5318a5d006600144e789df03122fc428386b10d06239c24b817d00be0bec5a6879f001600b60e6802d11f61efa005c73b067a002a019c0710042073404481f5125a012c24880330852014c32780911b9e090a038ce431c820c443a687cd07b9019636c800517e2141c14786b119d2166c0328215001e073460c87df083a2fb41338305169a2c32032c73b087e01c2029c8fb1b45012e01081f518321f7c5f6841f11f616b45ec40338b321654072401797e2018c4b4897f042a003c14780b280172fc417a88e7183605f4172800a8023) (ReplayFast.packedGroup 6 0x20a01cc0010a5900de0008418806700040644031800201a2016c00100c500ae0008802804f0004407402380020172010c00100a9007e0008526803b0004022401b800203ba00cc0010071003e000803680170004011400980023042002c0011a41000e5f680030eaa009a001c003051e002a001c00100121cac01387a317e200141d08a9f17d61b440078267000600ac154400f80020024395800510e9002e00080090e06003c3958027000a0a0443a800100121cac01387a317e200141d08a9f17d61b44133800300160aa2007c00912e1002e08d811d0a75000e00080091286000a002c00917d61b440078afd153e193c06d86490ca623fc57f80d9004e00144a18381195100160008009000703bc20c4001800a00a4000859b07662fb447f8bf1063e1e8c00c898b10d2194c00d8003042a002a00dcbeb03ce006c5dc864f00ee0dfa00cc0030da200cc00c8bea800700742d68bf10052149400280030dd223e418f8001153e006c5f686670f46280455e8bcd0d562ee451482a90fae194c2b68927081e2a340aa807702a500760018001000a07a2001c003000231ec148800500522fc418f8001153e2fb43d186ab11fe00745dc856d003e00a42ea82150dda072a00fc869188e017a00ec0290baa0854002800100e601d420683cb0ad206b406a898a8033287c005400580520014000846911260072002c00500322d340148513100e0a3c0ce8bed0f46303c40c89c2800b00a400c8bf10002001456e801f067a0734076802100a1007e00280290baa007c27880ae8043175410a80bd008d007e014800117e20c7c60d801d84ce32a45f64019805200642ea80bb1b161ea40948127003a00a4010401d8032010c0144019805200645f88218803700044b8401980620002005c08f0766002a007c74f0161002e01480011662166c2048076800f12241ad84a88003000401485d50012067425080c5009a02ba000c001000b00a4007400197e22fb4000800b11e619e401485d50012085414880b9135e02441c7816b000a001c57e8b2f159d002e01480b90002013c1d98009011e166c14882150e62002a002c0890079000680180031f8a006c3f58bf1001200a4384824b09da00a4289801d001202e414e8f9d1b5600042cd808f082e11ec30c8663000a015c09887c7042a1f72002c029007602e47348e7d0ce63d2c004829d1c3a2fb471780051366271444a821500323cd450485530876007c0a589791b2e10d2000c009107a00047a5401d9c3a08d405c8e69017e0b645f6802900123e747c4859b011e0ecc20b8e7d0a9618fc23d8b5f008201bc534873b1c5e36ac20d809d136619cc25d813680372fc4004883d007e00a428980b9063e0164014831f00121c2401f8513169a0a745f687a311e6012419486931386006c05b8497067228c4231834105f60bc400e8029092e194c010c4fb014900763998209030200b200dc00900521c2410a801b0a060684282806480370024001802917da3f1401087f5107a1ba40358049169a27041138f4b1c5e38746d589b3042a26fc1948653046a00743d189c311e61a4c276803f0a263cd480984490c3e400c04280b9053a3e7473481c50e660824420883b0872256c3f38fa500c213c427b842500b639f460986730035018618f8003069901662cd83b3116a1db410a83de8093000c014831f0012111a010c02900122fc40248059000a00846d5809480b3016455340218052064c05c8e691c3a08d405f803b140e261403081d90ec1001605c8e691c3a08d405f80291c5e008471780b9001202dc014833908c639a470e8235017e0a7400282150baa067420d805b1cfa281c33989fb1d2603ea010cdab007626cc5038021000a05c2035c5130f46215c043853c80b33d2c02c8bf1001200a444a806b1b5602dc19c806f12c901ae01480b91cfa243c00482a70766023c2cd8049053a38745f688f31f3a39a401d89b30ce601ac7348a9b0d62256c00c84e480d712740358465042a175405780cb0156297c04f83cf096a16ac0af824d17a61ae400c847f00de1b7c21a8d97003e29041af893512b60bd432187050e9e0f8c336406f801202e44b6406b9cd2033421b405997e201245f680591c5d018623285d5110501663748029032614bc004829d0f4623cc523831f0a2600fc0f981c504b208545a681db03f60c8c3de8643039a0e64586864f10aa19641d680711501015e00186dd0052064c2978bed0f4600242cd83b3063e144c01f82590afa08545a68b4f162a076c03b8336803f000c58b87a3087a18d43eb817f003e14f2024c0290012012415383b3011e166c10a80770b5600241f5803f1592336c0e1404981720642020c1930012260201dc1ff06a20cd2018cbed0d56305c47c8bed072207c43eb402b82521082009c3e300260ef2014cbed004b02e4006880f17e2009c14e808f0b36085411f803f16b22b1c4bf88a1004e11ec047803101a60ba4035876b1255008673484bb17d9007e0b5809080272fc41ce838c801b2cd45f8802708f6004c05c80250052008414e800d05d21fbc19e802b005e2fb2006c02708f600fc00981a3001a007c05c80250052008414e808f17da020c00a82e302ce1d5c3ba805d163500be047808310060e1424889ec80570edc045401582fa1dac0c28049020e32340c084910fb9)) (q (ReplayFast.packedGroup 4 0x2840098249039a00bc000860305da193c010822e8003000406f400780062fc418f800d0a5e06a400280170022002405c829117da1cf40158027007a30bc248808f006200641598731014211ec1248007000611ec1d88a7a800f1dac06785090082142c53583e3002610fc128842d000e0782002c003002e1bb4148800f0dce2fb4021808f0da2002400a8b69017212440028c990126019c5af8046802b000c0068291001e00a405682ab0dce2fb400480110dda163c01d8039003a065402184910172023c39880a1000a17242e886d112fe259c5f8847b0492014a007c00917da00ec10b8038801b000c5f68009007600e4005800f0e7a005c05c8291004e010400f800d0afe322c01983850922023c0548bf1063e07c437c80370e1206545af819d0a2600fc3b5809b0ec200545448b7d012e01f200cc00d0b92006200bcbed002e009200dc00917da00ec248801e8033000c00682910095002600c883d00060024006807b033a023c00d8011076e0a4423d80450e1200fc05387610efa1254495835b028201b456481f906be2fc42cf8229014630fc20f831f11a60e24271401980322fb401686f8808f1cc40734045800611ec1db80090bc500be000802e80230004008401580020052021c001191901060008078807b0004059403b8002) (ReplayFast.packedGroup 2 0x300a40018005001a005c004829101722fb401d8bf10a5e00d418f80010e7a009c00f80070922023c53583850e62004c1428a42800f00240208bec8003000c05c808f08f62fb4004803b0072002c38482110312001c2e485d117e20c7c006852f000a005c14880270046006c5978a6b0e62))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 97, ReplayFast.get4 done.1 0] = [0x40008a40800400000008400800000000000001000a020000460200000000000, 0x40008a40800400000008400800000000000001000a020000860200000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40008a40800400000008400800000000000001000a020000460200000000000, 0x40008a40800400000008400800000000000001000a020000860200000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 7 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 97
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800400000008400800000000000001000a020000460200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a40800400000008400800000000000001000a020000460200000000000 (by simp)
  refine peel_all [45, 53, 54, 58, 77, 85, 87, 100, 159, 170, 175, 206, 219, 226, 229, 231, 235, 250] 0x40008a40800400000008400800000000000001000a020000460200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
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
    exact (j17.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 41 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a40800400000008400800000000000001000a020000860200000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40008a40800400000008400800000000000001000a020000860200000000000 (by simp)
  refine peel_all [45, 53, 54, 59, 77, 85, 87, 100, 159, 170, 175, 206, 219, 226, 229, 231, 235, 250] 0x40008a40800400000008400800000000000001000a020000860200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j17.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 42 ≠ false
    have hv : Q7.OrbitH7.ext p d 42 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 41) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j16.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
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
    exact (j15.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 (by simp only [e0, iff_true, iff_false])

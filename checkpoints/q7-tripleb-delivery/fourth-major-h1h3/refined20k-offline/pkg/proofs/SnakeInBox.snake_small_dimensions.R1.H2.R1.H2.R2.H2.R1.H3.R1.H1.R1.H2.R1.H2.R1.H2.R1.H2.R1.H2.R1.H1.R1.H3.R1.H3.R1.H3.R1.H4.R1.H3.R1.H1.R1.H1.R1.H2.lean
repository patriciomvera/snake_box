import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742681d) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b8a7)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1c2344678cd)) (.fork (leaf 0xde1ac2582b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762bc568ab) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1d239c63867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xc758723e)) (leaf 0x17a2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ba3446684d)) (.fork (leaf 0x1ce1dc37867) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ee35c5b877)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x102a03) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba13425845) (leaf 0xb6d66234)) (leaf 0x1ee2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1021c436869) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x720dc1a833)) (.fork (leaf 0x15e2ac5388f) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16a2644a893) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd5da4346)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 38, 14] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [55, 37, 21] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 1 7 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d236464889)) (.fork (leaf 0x1021842c851) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xee1cc33837) (leaf 0x13783e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1be36c678cb)) (leaf 0x1e62dc59893)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1da1b42682d) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xea1541a815)) (.fork (leaf 0x1da2f45688d) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x12223c46889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xced96242)) (leaf 0x3e85f0bc1762c84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de33c6588f)) (.fork (leaf 0x1d21e434867) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x85)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x14622c41803) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbfd782ee)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1c23646b8c9)) (.fork (leaf 0xee1cc31853) (leaf 0x10e615266))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x2023c440871)) (.fork (leaf 0x1622bc568a9) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1ae27c4b893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdcdb224a)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 48 [44, 40, 64] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 12 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ce35c63847)) (.fork (leaf 0x1be17c2781f) (leaf 0x1288a0))) (.fork (.fork (leaf 0xea0e41a825) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1ea1d439835) (leaf 0x1368bc))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ee3cc5b8b3)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1c234467851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x15222414809)) (.fork (leaf 0x1da2b45582d) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de39c63867)) (.fork (leaf 0x15e27c4888f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1de344678c7)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12c828))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021fc3d86f) (leaf 0x125643274))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xbbd702de)) (leaf 0x1ee2fc5b837)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xf61d439833) (leaf 0x1338b6))) (.fork (.fork (leaf 0x10813f) (leaf 0xda1ac2684b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc738af)) (.fork (leaf 0x10e195) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0xd9dac248)) (leaf 0x1fe2fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 58] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1822844f891) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1be35c6789f)) (.fork (leaf 0x1021e42c839) (leaf 0x1388c0))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xb2d5e2ba)) (leaf 0x1ea2f45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ea3746a895)) (.fork (leaf 0x1de1bc35867) (leaf 0x105e04406))) (.fork (.fork (leaf 0x10a13d) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1a228448889) (leaf 0x140850))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd259d338)) (leaf 0x17a2ec5a83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xf61bc3686b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x72064)) (.fork (leaf 0x1622a453889) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15226444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc357f2fc)) (leaf 0x1722dc54839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1b235464859)) (.fork (leaf 0x1e61ec39833) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1822c457891) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1422644b889) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdfdb824c)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 0 6 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 106 [110, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 4 (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 13 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1ba1742a81d) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x16a0d419815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf21d439835) (leaf 0x114e22442))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1722dc5a8b3)) (leaf 0x16e2d459893)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c2344678c9)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1762b45582b) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ce38c63867)) (.fork (leaf 0x19a2b44888d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x120810)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3344684d)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ce39471863)) (.fork (leaf 0x1021f43d83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xda14426845) (leaf 0xb8d6a236)) (leaf 0x17e2dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee3646b897)) (.fork (leaf 0xf61dc3a873) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1de2fc578a7) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba1642a845) (leaf 0xd7da8248)) (leaf 0x1fe2fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 46 [42, 14, 110] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 90] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 11 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x19e3346588b)) (.fork (leaf 0xd619c31843) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1021e43b839) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb0d5a2b2)) (leaf 0x10d1b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1b235462855)) (.fork (leaf 0xe21bc3384f) (leaf 0x131832))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x13e26c0f81b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1d239c728c9)) (.fork (leaf 0x14224446889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xd0d9a244)) (leaf 0x1822f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1de33c6384f)) (.fork (leaf 0x102169) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x4f01e)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x18628c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11e80c)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x1f23646b859)) (.fork (leaf 0xf61cc31853) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da3345688d)) (.fork (leaf 0x1622bc56831) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12689c)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 101 [102, 103, 69] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 24 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 106 [108, 98, 42] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(bitC h 51 0 0 (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d232463889)) (.fork (leaf 0x1021842f859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x10e1dd)) (.fork (leaf 0xf21dc39837) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x107147) (leaf 0x1de39c678c7)) (leaf 0x1762dc59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e2344668c9)) (.fork (leaf 0xfa1b43582d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xda1341680d)) (.fork (leaf 0x17a2c45682d) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19e27c4788b) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x121892)) (leaf 0x1762ac4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de33c658c7)) (.fork (leaf 0xe21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023e478881)) (.fork (leaf 0x16e2a4538a3) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3b4748e5)) (.fork (leaf 0x2022043c861) (leaf 0x126645274))) (.fork (.fork (leaf 0xda1342280d) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e61d439853) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x20238440861)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de33c5786f)) (.fork (leaf 0x16e27c4c897) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdbdb024a)) (leaf 0x19631461883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 48 [47, 44, 64] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [28, 58, 90] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(bitC h 45 1 0 (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 103 [101, 99, 119] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [116, 118, 122] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 6] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 4 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1da3346584d)) (.fork (leaf 0xde1a433827) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16629451883) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023846e8d9)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xfe1bc3384f) (leaf 0x10760740c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x1d239464869)) (.fork (leaf 0x13625c49883) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x108153) (leaf 0xd45a1246)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x378680cf1943184704e)) (.fork (leaf 0xf61b43582b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x2102202402803004)) (.fork (leaf 0x1d22c454889) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x13623445883) (leaf 0x12de54278))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x11f80e)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba36c6589b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1da394568a5)) (.fork (leaf 0x1e22c457831) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1722644a889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x2b03603c0600b21582a018) (leaf 0x12781e)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 51 [52, 55, 19] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 3 (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 60, 12, 108] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x720d419825) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1b627c4d893) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x114621440))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x17a2ec568ab)) (leaf 0x1762dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1a233c66891)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11620c05803)) (.fork (leaf 0x1762b4558a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2444688b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xc7d8830e)) (leaf 0x17a2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1da3746684d)) (.fork (leaf 0x1ce1bc33827) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ce394718c3)) (.fork (leaf 0x10817b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xb7d68236)) (leaf 0x16e2cc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1be3646b897)) (.fork (leaf 0x1021c428831) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x124818)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 2 2 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x19e334658c3)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x129822))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1f23dc798b7)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1dc33837) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1ea3cc728e3)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3646a855)) (.fork (leaf 0xe21bc3584f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16224447889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x2f85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x19e32c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x87)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea394628a5)) (.fork (leaf 0x14624c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xc0d7a2f2)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1e61dc39853) (leaf 0x134838))) (.fork (.fork (leaf 0xa611421803) (leaf 0x2023f44087d)) (.fork (leaf 0x1622bc56891) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdd5b324a)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1a232463889)) (.fork (leaf 0x10815f) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14227c4d897) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfa1d42a835) (leaf 0x11762726c))) (.fork (.fork (leaf 0x101147) (leaf 0x1ea3946a8c5)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1a233c48851)) (.fork (leaf 0xe21b43582d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b45288d) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1ee39c53867)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x1762cc5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be3446788f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1ca2b452825) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1d2394718a5)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125e44274))) (.fork (.fork (leaf 0xda17426845) (leaf 0xbcd722e2)) (leaf 0x1ee2dc53837)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xea1cc31853) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1a233c2884f)) (.fork (leaf 0x3b85f0b015e2984702e) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de39c6786f)) (.fork (leaf 0x16e2644b893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x12589a)) (leaf 0x2023045e8b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(bitC h 46 0 3 (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 58] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 87 [88, 83, 95, 71, 119, 23] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a23346584d)) (.fork (leaf 0xe61ac31823) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x14227c48821) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1fe37c6b89f)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x11a804)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1ba3544a855)) (.fork (leaf 0xfe1bc3582f) (leaf 0x106e06262))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xee19c1b827)) (.fork (leaf 0x1622bc5382f) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15e0fc1782b) (leaf 0x1f23a4728c9)) (.fork (leaf 0x340580a012223846010) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x101153) (leaf 0x123816)) (leaf 0x17a2ec5683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf61b435863) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x7506a)) (.fork (leaf 0x1d22a453889) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1922a444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xc4581300)) (leaf 0x1f22e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b23544c859)) (.fork (leaf 0x1e61cc31833) (leaf 0x11161b434))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1e22c457891) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b22644b889) (leaf 0x145683286))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0xe05b9370)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 102 [101, 104, 38] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 87] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(prev h 13 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ce35c678c7)) (.fork (leaf 0xc217c2781f) (leaf 0xe45c1380))) (.fork (.fork (leaf 0xea0f41c835) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1d439835) (leaf 0x115623444))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1a233c64851)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15e2444788b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x2023f46e8bd)) (.fork (leaf 0x16a2b4548a5) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1e6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xb9d6c236)) (leaf 0x1ee2fc5b897)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1e61dc3a873) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xba15426845)) (.fork (leaf 0x15e29c4782f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd8daa248)) (leaf 0x1fe2fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [48, 39, 15] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 58] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 2 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1b63346588b)) (.fork (leaf 0x1c61ac33863) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x1021e434859) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb1d5c2b6)) (leaf 0x1ea2d459835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ba35462895)) (.fork (leaf 0xde1ac3384f) (leaf 0x105603262))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x7a0d416825)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1d239c72869)) (.fork (leaf 0x1a224446889) (leaf 0x13866927e))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd1d9c244)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de37c6784f)) (.fork (leaf 0x107169) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x5b036)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15224444809) (leaf 0x13c848))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0xf61cc29833) (leaf 0x110619430))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1e22c4578a9) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x10d197) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdf5b724c)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 5 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 13 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d232462889)) (.fork (leaf 0x1021842e859) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1be2fc4f897) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xfe1dc39867) (leaf 0x11862926c))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1a233c668cb)) (leaf 0x1762dc59833)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1e234466891)) (.fork (leaf 0x1da1b43584d) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x7a0d40e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xcdd94242)) (leaf 0x3e85e0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x19e32c6384f)) (.fork (leaf 0xf21a433849) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x20238460881)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x20220438841) (leaf 0x126e4648a))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x11d88a)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1b235c6a899)) (.fork (leaf 0xf61dc39833) (leaf 0x10de14266))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xee1cc33863)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdc5b124a)) (leaf 0x1c631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 48 [46, 44, 64] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [30, 58, 90] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1da374688cd)) (.fork (leaf 0x1ce1bc33863) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1c629c51883) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023846e8a1)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xb5d64234)) (leaf 0x1722dc53897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x108a0f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1622b41882d)) (.fork (leaf 0x1622bc4782f) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1e23b4728cd)) (.fork (leaf 0x16626c49883) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xb215429845) (leaf 0xd55a3246)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0xf61bc3584b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2402803004003004)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3a473867)) (.fork (leaf 0x19623c45883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xc658523e)) (leaf 0x17e2f45d89b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x102145) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1622b454831) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b22844c889) (leaf 0x146685286))) (.fork (.fork (leaf 0x109159) (leaf 0xe25bd24e)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 61, 37] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ce35c648c7)) (.fork (leaf 0xba1542681d) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x17627c4d893) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11462126a))) (.fork (.fork (leaf 0x10c145) (leaf 0x1622bc568ab)) (leaf 0x1622b448831)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e2344678cd)) (.fork (leaf 0xf61ac2582b) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e2b45588b) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1de39c71867)) (.fork (leaf 0x15a2444688b) (leaf 0x13065927a))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc758730c)) (leaf 0x17a2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1ba3346284d)) (.fork (leaf 0xde19c23827) (leaf 0x12b826))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x2023e47b8e9)) (.fork (leaf 0x15a2a4528a3) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e639c728e3)) (.fork (leaf 0x104a07) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x11b806)) (leaf 0x16e2cc53837)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1021c436851) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xea1cc1a833)) (.fork (leaf 0x1de2bc558a7) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2644a893) (leaf 0x13be70280))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd65a5348)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 51 [55, 35, 19] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 87 [85, 83, 119] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x1021842c821) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ee1dc39837) (leaf 0x1378be))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1d239c728e3)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ba3646a895)) (.fork (leaf 0xe21bc35867) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2f45682d) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x14224447889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xe214426811) (leaf 0xcf597242)) (leaf 0x3e85f0bc1762c85503a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433849) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7)) (.fork (leaf 0x16e2bc538a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1ea3b4728a5)) (.fork (leaf 0x18622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc05792f0)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1c23646b859)) (.fork (leaf 0x1e61dc39863) (leaf 0x10e615428))) (.fork (.fork (leaf 0x9611421803) (leaf 0x2023e440879)) (.fork (leaf 0x1822c4578ad) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdcdb2362)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 114 [118, 122, 82] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19231c62889)) (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d42a835) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1ba354668c5)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e234467851)) (.fork (leaf 0xe21b43584d) (leaf 0x130830))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x19222424809)) (.fork (leaf 0x17a2c4568a5) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee39c638a7)) (.fork (leaf 0x19e27c4888f) (leaf 0x133e604be))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1a233c6388f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1d2394718c5)) (.fork (leaf 0x1021fc3b85f) (leaf 0x125643484))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xbc5712e0)) (leaf 0x16e29c4b837)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1e61ec3a873) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10a13f) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2644b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x12581a)) (leaf 0x2023045f8bd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 90] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 114 [113, 116, 98] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 4 (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1b633c6584b)) (.fork (leaf 0xe61ac31843) (leaf 0x12a824))) (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1c22844f891) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1be35c6785f)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11de34270))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb355f2bc)) (leaf 0x17a2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ea3746a855)) (.fork (leaf 0xfe1bc3584f) (leaf 0x106605262))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23a472869)) (.fork (leaf 0x1a22c448889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2a43483905a0ac15029842) (leaf 0xd2d9e33a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0xde1b43582b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x73066)) (.fork (leaf 0x1722a453889) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x19226444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19e14427847) (leaf 0xc3d802fe)) (leaf 0x1722dc4c839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1f23646a899)) (.fork (leaf 0x1e61cc31853) (leaf 0x11161b268))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1822c457831) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1e638c59873)) (.fork (leaf 0x1722644b889) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe05b924c)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 0 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 57, 105] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 88 [87, 96, 24] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 13 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae31c61847)) (.fork (leaf 0xfa1742681d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c23746d8d5)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e2344678c9)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x18620c21803)) (.fork (leaf 0x1762bc558a3) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1ce38c53867)) (.fork (leaf 0x13e2444788b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x17e2ec5983b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1de344678cb)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x2023f4768dd)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1021f42e83d) (leaf 0x13a844))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb956b236)) (leaf 0x1ee2fc5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xee1d439853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x20230440841)) (.fork (leaf 0x17e2bc5382f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc738af)) (.fork (leaf 0x1aa2644a815) (leaf 0x13de74282))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xd85a9248)) (leaf 0x17e2ec5783f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 46 [38, 62, 14] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 26 [28, 30, 18] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 103 [104, 101, 119] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 2 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 74 [76, 106, 10] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1b6334658c3)) (.fork (leaf 0xd619c31823) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1be36c6789f)) (.fork (leaf 0x1021e43a869) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb155b2b4)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ea3646a895)) (.fork (leaf 0xfe1bc35867) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x14227c1081f)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1d239c728a9)) (.fork (leaf 0x16224446889) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x109151) (leaf 0xd159b244)) (leaf 0x1822f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x19e31c4784f)) (.fork (leaf 0x104169) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x5602c)) (.fork (leaf 0x16e2bc53827) (leaf 0x160eba296)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13224444809) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11e88c)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x1b235c4c859)) (.fork (leaf 0x1e61ec39863) (leaf 0x110619268))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1822c4578a9) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1ea3cc59873)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdedb624c)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 106 [108, 122, 74] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(bitC h 51 0 1 (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b232462889)) (.fork (leaf 0x1021842f851) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x13e25c4781f) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21dc33837) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1ee39c6b8c7)) (leaf 0x1e62ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c234466891)) (.fork (leaf 0xda1ac2682d) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1da2c45688d) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2bc4788b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xe214426849) (leaf 0xcd593242)) (leaf 0x3e85f0bb1642a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21c434867) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e460881)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x20220438861) (leaf 0x126e46274))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0x11d80a)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf61dc39853) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xde1ac33863)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ae27c4c897) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdbdb035e)) (leaf 0x19631c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 48 [47, 40, 64] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 26 [30, 18, 90] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 8 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x19a32c4684d)) (.fork (leaf 0xee1a433847) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16629c51883) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023846e8d1)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb5563234)) (leaf 0x17e2e45b897)))) (.fork (.fork (.fork (.fork (leaf 0x10b11b) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xde19c2782f) (leaf 0x1328b4))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1de2c45788f) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x1d239454869)) (.fork (leaf 0x16625c49883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x109153) (leaf 0xd4da2246)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0xde1ac3182b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x610a212422843084)) (.fork (leaf 0x1d22e454889) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x19623445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x11f88e)) (leaf 0x17e2f45d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1be36c6589b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13583a))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1822c4568a9) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b22644a889) (leaf 0x145e84506))) (.fork (.fork (leaf 0x104159) (leaf 0x12789e)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 1 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 5 (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 4 (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(pinD h 14 1 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1742a81d) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x17627c4d88b) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xce12423843) (leaf 0x17e2ec578ab)) (leaf 0x16e2d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233c66851)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x12620c09803)) (.fork (leaf 0x1762b45588b) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xc8589310)) (leaf 0x17a2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3344684d)) (.fork (leaf 0x1ce1dc33827) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4528a3) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021f43d86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba14426845) (leaf 0xb8569236)) (leaf 0x1ee2dc59837)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1722d41c835)) (.fork (leaf 0x17e2bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1da3945686d)) (.fork (leaf 0x1aa25449815) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x124898)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 46 [42, 62, 14] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 102 [110, 70, 38] (by decide))⟩,⟨(up h 51 [59, 19, 115] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 2 3 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 74 [73, 106, 10] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b633c668cb)) (.fork (leaf 0xe61ac33863) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1ee3cc738e3)) (leaf 0x3643c85b0b416628849032)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1b235462895)) (.fork (leaf 0xe21bc3582f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1a224447889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x3e85f0bc1762c85509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1be33c6384f)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x820e41a819) (leaf 0x4e01c)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18624c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xc157b2f4)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1b235c64859)) (.fork (leaf 0x1e61dc39833) (leaf 0x1348b8))) (.fork (.fork (leaf 0xc611421803) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c4578ad) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d479873)) (.fork (leaf 0x1ae27c4b817) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdd5b3364)) (leaf 0x1aa334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 103 [99, 111, 39] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b232463889)) (.fork (leaf 0x10aa13) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x1f23d4728b5)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0xf21dc39867) (leaf 0x11762744c))) (.fork (.fork (leaf 0x104147) (leaf 0x1be35c678c7)) (leaf 0x1762dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c2344668c9)) (.fork (leaf 0xfa1b43584d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2f4588ad) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15e27c4788b) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xe214427849) (leaf 0x121812)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3446788f)) (.fork (leaf 0xe21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023fc78881)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da394718c5)) (.fork (leaf 0x2022043f871) (leaf 0x125e44486))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xbd5732e4)) (leaf 0x3d85f0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1e61d439863) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1ae2644b893) (leaf 0x142854))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdb5af24a)) (leaf 0x2023045e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(conC h 4 (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 26 [28, 10, 90] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 64 [63, 56, 128] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 12 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba3346584d)) (.fork (leaf 0x1c61cc35863) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x16e0e41b827) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x14e29451883) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023846f8d9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xd613425843) (leaf 0xb4561234)) (leaf 0x1ea2d44a835)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xde1ac2782f) (leaf 0x107607262))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xda1ac1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1f23a472869)) (.fork (leaf 0x12e25449883) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x103153) (leaf 0x123896)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xda1ac3182b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x79072)) (.fork (leaf 0x1722c454889) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3a4738a7)) (.fork (leaf 0x11e23445883) (leaf 0x12d653278))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0xc4d82302)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1be3746d89b)) (.fork (leaf 0x1e61cc29833) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1622bc48831) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1422644a889) (leaf 0x145683504))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xe0dba24c)) (leaf 0x1ca33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 49 [53, 57, 113] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 27 [28, 19, 91] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 13 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1ae33c63847)) (.fork (leaf 0xfe17c2781f) (leaf 0x128820))) (.fork (.fork (leaf 0x720d412815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0xea1cc2a835) (leaf 0x13683c))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17e2ec5b8b3)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1c234467891)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1322240c809)) (.fork (leaf 0x1762bc5582b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x1ee3bc73867)) (.fork (leaf 0x19e2444788b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x17e2ec5583b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1a233c6584f)) (.fork (leaf 0x398370680ce18823026) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021fc3d877) (leaf 0x124e42274))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x17e2dc4b837)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf61d439853) (leaf 0x133836))) (.fork (.fork (leaf 0x27c2f83f04007e0e81b02e) (leaf 0xde19c27847)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xd95ab248)) (leaf 0x17e2dc5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 99 [103, 107, 35] (by decide))⟩,⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 26 [28, 18, 10] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 103 [104, 101, 39] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 63, 95] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1b633c658c3)) (.fork (leaf 0xe619c31843) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x14227c4c821) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x1021e434839) (leaf 0x138840))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xb255d2b8)) (leaf 0x17a2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ba35462855)) (.fork (leaf 0xde1ac3382f) (leaf 0x105e04262))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0x15a29416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16228448889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd1d9c336)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be33c4784f)) (.fork (leaf 0x10a169) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x6a054)) (.fork (leaf 0x15229c52889) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x19224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc357f23c)) (leaf 0x1822e45b839)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f81b) (leaf 0x1c23646a899)) (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1de33c5788f)) (.fork (leaf 0x1622bc54831) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1ee3cc71873)) (.fork (leaf 0x13225c4a889) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdf5b736c)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 0 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 47, 79] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 13 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b234464889)) (.fork (leaf 0x1021842e851) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1c237c6d89f)) (.fork (leaf 0xfe1dc39837) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1ba36c668cb)) (leaf 0x1e62dc598a3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ba3646a8c5)) (.fork (leaf 0xfa1b42682d) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2b45288d) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13666527e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xce595242)) (leaf 0x3e85f0bc1762a84d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be33c6584f)) (.fork (leaf 0xf21a433829) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x5)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea3a4728a5)) (.fork (leaf 0x12622c41803) (leaf 0x13b846))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbf57723a)) (leaf 0x3d85f0b816e2c853036)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1b235c6a859)) (.fork (leaf 0x1e61ec3b873) (leaf 0x10de14426))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf61cc35863)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e27c4b893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdc5b1360)) (leaf 0x1c632c61883))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 103 [101, 111, 39] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba3446688d)) (.fork (leaf 0xee1bc33847) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c62cc51883) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x202384688a1)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x1398c2))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb6565234)) (leaf 0x1ee2e45b8a7)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1021c437851) (leaf 0x10960b264))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1e23b4728ad)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xd5da4246)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1a233c668c9)) (.fork (leaf 0xf61bc3582b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2b4558a3) (leaf 0x164ec2582)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c638a7)) (.fork (leaf 0x1962ac45883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc6d8623e)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x103145) (leaf 0x1de39c578a7)) (.fork (leaf 0x1822c456891) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22e44c889) (leaf 0x146685508))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe2dbe24e)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 51 [55, 59, 35] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 1 6 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [55, 61, 21] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(prev h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 14 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e7a194c65514e10c9e27e8a7685d30ce41744325895e12c436943239196067c467432194da28d43ab431f8286112218eca6d026e091a18dca67052e01cc06543198df61bfc17543178cca1b4a18ac80911950c4e4688b1b119d0b9633f82e4862321d458c8878860b299c03f829701950c0e4a7895103950bee213852109f10bce2918a4114d90bae46c82ea85db24444858a8285d723740e742e9866e0722173ca6d0a42022c11e42e58cca254432042e38dba2bfc36b42e194da29dc27c803704790b7e07e80ff03990b76563873885b729b41238ab504850b661d783ad03910b5e1c6839303990b567778efe8407080c6a442d38406351a168c2031a890b3e1018d42824f049c62e42cb824e316a15dc12718b10ae60938c568563049c62a41f783ee313a157c1f718990ab60fb8c4a855707dc62442a583ee311a0fcc1f918610a8e0fc8c2e854307e4616429f83f230aa14cc1f918510a561108bce851308845e6428584422f2a13ec221179109e60928bac842f085c5ce4275842e2e6a10dc21b171d088e10d8b8c840f2dfc111820716e109861118b6c84bf297c17d412d94be04b2047ca63011d096e3fc8a7084af23fc590890284ab29cc518880d132d08ee199848e846f248447e42358dba2bbc36d42338c161e9a10fc65f0db5083e370864d0d5908363188633150508260e985c50b7d080e69e80011a7d080603a806c83f330940ea8c2683ef310c62281458cd619b4536814514e5049e62881d918a503565fc80d48017002c6058bf903ee002c10582211816049c5df8bcf17c2002c6068be917e507de5e98aa917a9049e5fc8bb5154a2eda005c233024e08845e8820b1786087c5d98217174608040fc8203041208340fb800b1dfa3bec599400b80162d020fbc1f7169d08361068b58841308245b3420384062dda0fcc1f9170d08061078b94824f08841058125042e086c5f28be717aa2f3c5df8bc1176e2ebc5ce8b8f046a081c1008b6f16e22dac5af812716b908d65bf8b7b0c2d08ce5f48bf68447088c5ad81d116b9088e1008b5e84432f140eb8bc68417049410f8bb0824b0884111820b040e08045c08b8316f62dbc5b88b6b16be04945ae422384362e42110c217173d087e10f821b041e2e4a10fc2171741086e5c480031715085e5cb81d31731083e0fc820b170907e610181f916e9080e104820316c90826106820916ad0836106820f1df63be4598420f80162cfa106c1f71699082e0fc820716e507e610181f916c5080e104820316a90826104820b1df23bdc597420b80162cf2104c1f71695081e0fc820116c107e610181f916a5080e10182071dee3bd4596420780162cea101c1f7169108060fc8b510402080c7798ef11651080e0058b36840307dc5a241f983f2080477a8ef3165508060058b3883f32d1c0fbca631685002e52f8b3480130024573800a83c30024572800a83bf0024571800a83bb0024570800a83b7002456c800a800f0024565800a800b0014549800683b30014548800683af0014547800680070014546800680030004545800283ab0004544800283a70004543800283a300045428002839f29945308a7e839b298c52f8a7c839729845328a7a8393297c5318a78838f294c00541c5949a002a0e0ca49001506fe4ef800a835f24fc00541a9927a002a0d3c821000d069640f80068347207400341a19032001a0cfc817000d067640a80068337204c00341998fbe000a0cbc7db000506563eb800a83271f5400541918cf6001a0c7c679000d063633b8006831719d400341898ce6001a0c3c671000d06163378006830718fc001416f8c7a000a0b6c63b000505ae31c800282d317fc00341678bfa001a0b2c5fb000d058e2fb800682c317d4003415f8be2001a0aec5ef000d056e2dd800282b316dc00141578b66001a0aac5b1000d054e2d7800682a316b4003414f8b56001a0a6c5a9000d052e2d380068293169400341478b46001a09ac5a1000d04ce2bf8002825715f400141298af6000a093c579000504962bb80028243001c2ba8004823b001c2b980048237001c2b880048233001c2b78004822f001c2b6800481f7001c2b5800481f3000c2b4800081ef000c2b3800081eb000c2b2800081e7000c2b1800081e3000c2b0800081d3000c2af800081cf00242ac800a81c300242ab800a81bb153c00440db8a8e002206bc5310011034e2978008818714ac00440c18a52002205fc4c1001102ee196800481730cac00240b786520012052c3270009028e192800481430c8c002409f8642001204ec31f0009026e18e800481330c6c002409785da000204ac2e90001024e1738000811b0b94000408385c20002037c2d9001101ae0ae800480d3056c002406782aa0012032c1510009018e0a7800480c3045c000405f814a001202dc0a10009016604f800480af0274002405581360012029c0990009011e04b80048087024c002403f80d6000201ec069000100e60338000806f0194000403380c60002018c061000100b602c80048057015c002402980aa0012013c02d000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x29aa1edc3db14dd16ee00087e083bb07744f245b992d629c22dbc99914e516d64d08a728b67266c53941df83be29122d8c005104516be4cb8a728a9b267c53941e183c215322d6c0cb14cd16ae45c8a6e811f179c04742ef80020bba2d4c8bb14dd169e00185b48b4b075408f43d987b229ba1eec3dd14dd0f7e1ef8a6e884b076c21245a383b219f22d0c1d300d903160628a66819f033c53340c7818e299a064c0c914cd03360668a66805f0744017458f889629ca229c45314e511462288a72889f113c53944c783ba131a02ec00300b912362468a74890f121c53a448b891629d2244c48914e916360ea8640848309045364243848629b211fc23f14d909161228a6c891f123c53a458992da29c22c2c96f14e116063558a6a8aff1a94535457d8d5a29aa2bdc6a714d515e64b88a708aef07845274575801229522b9c9f514ed15c64b38a708ac327fc53b455593f629da27dc9f714ed117627d8a7688af074c2df42a18012155210dc45708ba2a02057c2a1015e306460d8c11181e2fa4533810517f22ffc5f6821b050b2f4c3068bd4815f0a145fc856114ce2fa45f6821b17a602bc5ea456f83c60afc14744159c021054701456d8f3a2c1c3d0456b8e060baa2b4c8fd163e240a298ca750a62122a2b3cc930dd2325210fc6e1043d159617181870dca073a296c52d16f90a161428c028a17142c76145638a163b022b0c285180913fe27f8ba889c7138c5dc455f9b620e546d9455d99ca1db4673455b9c02237c70145598f8e164436e45579a461f2c690455399e633d46728ce719b22b2466845519b62221c6d9454f8eae29b22a5ca67018e2a9c06245498f8e1e6a2a3c60b0f3514ce3d6879c8a6320cc47e44b193aa12c4539452f828611421b3c36b152e0d9a242ca750856113625783ec8813102412b43ed891a2b44242438985da240a194c8db11ae2a0a190ca67019e2a5c065428994da092c122427994da179419042218bca1882105c38914ed07e633486d283ef02f4115412787da237c5374125889a29ca06ac1d10b0102f61948a6a801714bc298812703ee085c62081f9051209e40058125041608846108c0f18462f4c5f480d517a6303c5d280bd14cd03565d68bc101aa2f546088bb70c2903565e78bbd179a2f8c5f980d5180d09e613c8bdd17d22fc2144cbe905122fcc604800b184514c627e8c6a8a5f31f463642a389fa31a210bc2a30a5e0a14604821705122fd2297cc1f050a300c5fc8c1d18222aac6074285842e2fa45f8421b840e2f6210bc20704f22f7a103c2850a5e14c410b821b0a5a081a298c4ff175514be2718bba8a5b2de42cf8b7a800f34bc0038d308a5735b40028d6e8a5335ec4198d7c8a2b38cc4938e308a2329ac5388e93138e3a52285ca711d7e125475e45079dbe078477042959dce0024774428984f22f8c14a84e304162efa13cc2890a0e13fc13c450789c62ef227fcba514ce02045d344fd94d6317c3448c6089eb357c4078d6089d7093c116807914cd08f611e8a6c89d3072c41788fc84e733941398ce689c72ed42f38bb689bb36ac6df8dc11b6236cc6d28ad51b39135e0e781d7039913563f988be8343197c36c419b94e206840cd896689a705142f387530479134673c845b1cf5132e36b818702ae073a262ca7112da2c544b744c382c2059c31141878da6061c36b44c1874e0e740e644bf94da04ec2204247848e29b211dca75095a08ea254c49514e1128627f8a76893f182c24dc7c70c4112663548a6a892b28442888a76838b092c1268251039a0e640e28a80890707940f381c8890328344a189fe88ff1ed4535447d8926125c540447b901a234a068c2df039a00ec06844738a2609441164471828208f2237c2a901950716249839b06d506a60f3806c832b06a40ca81c515050cbe05880b30391035e21a84330391034e00280d701a60cba234ca6f11762c5445e44478c4a057c3104445916e29ba221c96914e10cfe469833f11951106126824480c708f41218063087f093c0e6443d8f6a299c201807f018d08be73c89ad1cf508ae1158a9d045d10e653a848d15a6121a21bc60f11f9108e53684f709ca08f2131cce504c6339a210cdd7114a376220fc7010dfe2a0a20ec82b0395106e36d8aeb0db110663e1871b0f41105647588e7039d104e0c181ca88233264657440799ca094c67343fb8cfe0c5a1fbc8d315e223321fac6810f490fc653a8427095a0f1a1f4c8bf14dd0f862f08312865b20344e9832c87af29d421384af078d0f564698af311a10f464cd8b19133d0f2e34283c98c9219021e3c48514e90f0e75381dd1d510cfe0b0833e8783203451888ca877f249418943bd9ba637a21ddce3d03b638fa1d5cec907550ee656b850087671d84536435f86be3b4a1d5c35f1da10ea64d389a515050e5e5158a2115050e262818ac309f10e0e4ce8a728703189c575862886ff193c0e7437d8ffe23421bcc70d0c810d4651e835086eb28c4189832302ca073a1b8c6810f761b8c36d436f8dc61b9c541436d93b212121afcecd03be3b3a1aec4ad14e50d5e392872303950d463348756812329b41908a3506461d740c481ce80330064048434d924223421a5c6d316061b521a3c167039d0d165118a2d15050d064028870867f069c0e7425999ca0964673432d90e62c74438432b8f8e)) (q (ReplayFast.packedGroup 6 0x7b60f681ef03911cc604480a68e5f28c42938a728e5b00040e441698bba233c0b485ca8e57234c0b088ca85370a6c1498a8084f328d42f282790312172a261c4c30b511c866088c0f0e2b042c08881cc8e2716340e5470b8d1229aa383cdf91c191c0e08c80fb0296132a380cd4b04b6353237fc4ad091d0c3618682ee826b053409a86228df71ffc46981a510f51be637c82eb119d1be657985dd0d9d1bde2bd814f0af91bd672f8e711d010abe09381cc84eb1454169835f0a5a09d41d582ae8de71da40e746f1828a1122377c67f0d06072a376ccc319b119c63388a748dd729d425786b2865b167419646d182c217742918a6c868f17944678323068e189a366c9310d991b3e17581cf0ffe234a366c5e50b3a1882364ca6d0cba1d9c2e7462b8c562bc431246c78bb6189a361ca7703e21b06287845c8d631ac453a46b78bc2115a359ca7502ee0f1a358c177096e0f1a356ca6d0cd2179451e854e85f329c45358653138e161212dc25b05f229ba355c4b1096e21c22e1c7ed0b851aa61208ab104851a9e0e5869f01a91a963d686810f4d1a8e25884ad10e104563f98570822704540898a808d431e6c58287a08d3f1a3434581ca8d3b273437386d687a30f445394699857a0a3a0cec87110ea067426546878d0e1a140e545878b0e0352349c7cb0bce188209fc13f0b490f2634283c8834716140d184428d2325144a381ca8cfb05dc53587ad0d121e92339c9450ce519ee0e48483023d19e64d489ab039d16fe2e985be8cef10b42138a71141e13ea33ac7cb057a1e8224ac50f092a13ea339c7eb0b8519c62438ab9091d19be15b82c9150119b63de87ab0f3d19ae17a82ee8cb729dc28781f509411966537850f00ee0f6a32bc7c314d919560ff81fd0391194603980c68c9b1f2c15e879a8c9710c421781c884671ef43d58232892b12545384645928629c2321c03502f200ba320c60308ad18fe4a5894d03951016489840514dd150e34087ad0f45150653380cf153e0322295cddd1bed14a66ee8df08a2336dc6e5450b9b1a368213ecd8d1b4d080e13e82028a0f33ac67f44ff99d63412158c2b119a913f665f8cd489eb32fc66d44e398e6322a26bcc73190912f625e852b1a0112f625e852919d912f6158851119ad0ac6158850719810ac615884ff19610ac614c84fd19350a6614c82b1190d08060e9801305b2080214cc2a5053231d2236c17702f614cc53543a7874e223444a839d09ad0de6345894703aa19943258378879707544a687230795105e523891887fb105c1fe446b897a11b2180c4bd06010bf62a1846a84c3150417e4207840e2ffc13084f5182d0a9610382a509c630021e1c3c30a15145628a850a8c7b39dc743463b9cea3a1a31cce771d0918de73a8e848c67394c73246319ca6398a30cce2105a1185e6ff8e128c2b37f470946139bfe3842300cdfd1c2117fe6e98dea8bfb37546f445fb9b5a370a2fccdaf1b8517de6d68dc48beb36bc6e245f385763662003cd0b000d17c668680068bdf338c67b45ed99c233da2b1cce319f10b2e65b8cca8017002c65342078596081c5ed42cb97ae2fba14aced705290abe76a829485473b5c76d42759daa3b6a057c0af191d002e057800b1921085e13a8c76815f158c15182cb055e02bc10b8c3e8ac709d463d455784ea31e214aced905290d7e765835e8a173ae4285452d9d6a158a1e1ce910785145674783c285a73a3416942d19c5e0b42167ce2d059d0eee71583bb0a2a38da1ddc3bb1c850aee6ad82ba8573356415c42ad9aaa0ab2101cd510405001e68f800685573474155429f9a320a7a13ecd1504f914ae674852999a6144665e8507995a13fe64b84fd99060ac614c8c70854b3054130429989ea13f415882a5186e304c14c44fd89fa318a27acbfd09c72f5c5f5422396d6088a16acb6904450a5616a82950a0e3b9214ac2951dd90b5616a84e30a0e3b8a271c2951dd50f0e1e18ea50a223a6a1e1c3c31d5d0b4e1698ea30a223a62169c3c31d590b4616885151c750b461dd8e46859f0b3c28a8e38859f0eec72242bb85760b3c27a8d6a859f14ac6bc42bb8a52361a15cc2b9057613d46b442bb8a5635da15cc5291b090ab615682b909ea359a15cc52b1ae90ab62948d828407080c15684f51ac90ab62958d72840714a46c040078406001c2ab8d2c800f001c69d42ab85a60aac2ab8d2a8557001c69c429f85a20a7c2ab8d28853f001c69b427d859e09f42ab8d2684fb001c69a427584ea0aec0578c3b055909d627e8c6684c3098415c82ab053e30e2130c4fd18c9088e13e84e309fe09d411182610a5917ae0208a66885b10b4539894914e117a674e84b11d3d17667138e250bb238942028e268bb3244c53741c5849e0712291c5210a4611ec539406380c629b20d4c1d3011606a208fc1d502e604f408f45c3800220bc40387e08b7f074c2e185be83431b840d0406d83a601cc03645d78f8e151a240c1d30152022c03643c983aa0f22220c48114ed04de5368137088117565188a73146a28dc18f8a6c841f083c535433b867608da2e8ca77141e252c4fb42e583aa0b9217dc2fb14ed0fb61f68a748413183c3878208814f075c05345018a0229da27cc4f914ed140e2818a768893112453945cf8ebe29b22e6c75b14d9172e3ae8a6c8b8f1d6453645bd8d5e) (q (ReplayFast.packedGroup 6 0xce4321442f94e614842974201801a080219ec33d0da90cc6217833085ab2234260889505a9112e73c8e7b09a2212209fc42b027d02e63f68a74813729cc04d80b90895191e38686470d0a163212fc25b04bd138e2ab84e2911f299c07e83048e131c244474897912e29b23c6c78d14d923060a28669048e0afc53648bf94e228340d148bd9426155245dca350aa922e6214842b039122de53b80d708b922c606b82ee915f283453b48ad901a29ca36ac4290da922ae70e82ce9153167436948a78bc20c4a017c04f005d03365338035019922760568a668c97192c36a489b946a233a44cc6e50db1225e15f82da912707c4448c2970459223e2e2885691131764318488787420e94540447f94d611fc29e8a7487e70fcc2ad8a6e8087010c023822c910b299c03c83208fef20bc418885a89db38241ddc7f71c320eea23fc6810bd220bc418847f0f8613ae42d879a88ff13b4267868114da13ac23f832a8d53008c00d8a6d081a0224354405b8d5229b202cc05900be08b202ac05500b608b23aec023003629b415f80628dfb1b943ae456b9926325437e856a90b71c6438b81ca831f063c0e7443f8046008400d840d087d1ec62f385e510b50fce70083f31c051e062f0834c8c7b29c472a8e5b1ce618f428a835f0f020eac29687b105a5220e50c8576910311fc3cf8b0f0f390e966d883a51b650e866d983a11b6121fe6d88ad51b6521d634087c10f45219e51e8a72883b20b420e4861925618823b9ca6d0bba1dcc2e58afd0b991cc65368ccf0aba1bd666c8cee854b299c5f482a484c705d437a425984c60964540443f85be1cc2206c24d087d0e3e1c7840c90bf299c056830490b7029c1278a6c813f112404f845086a30d4453648578bc6115a198c3ad05ea0cc436a485382fe003419c803510a5086e080810304360b7a42ac60b10a9154e67a8553199e336242ac9250ad11106518844090a70724197802e8e9b1d3439981ce9093118454047fd85520a5c19544e989d223f2016c3030ff900ae015802d018902a605480ab039110062008a80908f05d472f440d892611f43bb8401081a1092422cacd07bd210e53984af0891210653984af08a1118e23189ad14e520fe308860f039504fe0b9813e907b02f42b8483b9242232a41cc71b106f28d45004835905e17a22a7c7c30a9d20964128a708b6729cc2da8aff0b6520ae5388a0d12862092040c08114cd20a63bc8003039920962dc8af90af1208e38d8a3314012086091824d045502de05180b706cd207e40485ba903b08dc49084e9906213a240dca6d048a2a8c120481994ce00ec20180cc902f0aa4114481590620d5a12ac9d304a911ee490847a90271a04195481180760732405c9430ffb28c450045438f82150a3fdc07d07bd1fe630286b68f7f29dc39785548eb71efc3ad40678452019c116436b85ee0daa3c2c59d0c491dde0808103150118663e386a48a07271c199848886d329dc281843506d2035a281ca770a1e140428181f305b10da616c865a854b081c152877717f10d861b08ad106d117ce28783da8bd324ac30588fc8657182c19542d583b2073a13ac2d504e917662ec8618877717641dd45578bd2155a101c70104050ab638082ac85731c0415c42b18e0217ca10bc5e9042d02be2f480ae844717a411182b0897b17a411184bc853317a41118298854b17a411182a4840f17a411182068597002c165451585aa14521e1c2d507850b4e16a82d28c671e1431946318f0a18c2167c5d9059d0b462ec8e2305a11fde3c28e4e82eb1e147284141828216920b8c17102ea07223faca730fe3050c12247ef82fa05fc0e447ed89162aec24747e7880e33ca3f1c38f084a2a022dec0a30399126653585bd15f212621d3cdb1074e36ca3f0ca75096e05e41e347df806a031a3eec59d13a621c23edcce504e2339a187c30f11a51f661c9803b06d11f5e53b871b146a15ca3eac5dd11990f4633c894307a11f4e05e865304611f46084810708f9106638d84190f862c143cd47bb8f8e1b723dbc9430cf21612304c63f0c12072a3dac8dd02be233a3d8ce811d0608bc7348e6c8f5f39e43bc8e7a8f53088c2f482990ace10423d3c48715b612223d2c40512091e661b2838f871e0e44540479792422422222c07f010211123c9ca6701922a74066458b8b16160c06a479186be14b41d587808f1b171c584854e8f1726b42328a728f1301fc533460994e228343f58442801717a4636860900151e1653a8e49085a392a2f4cc33017a30d216ac5e914e9088e11185eb05a91e0676e82948c13085c05745878c12165c2c3477d895a11223bcc9bb1372073a3bbcc11020a303a3b6c6050c12072a0a4c14902a6188a3b5c627028e18823b2c80d13451b5618582ee89871b8432f86d482c7058c26147618dc2197411a475f8a4214123aec6e1039d058646586fb11a605840e7475b8dc61b5a3acc5e704791d5e51a87538bca232a0b1c16302ba188a3a6cce50ee2339a103cbe9040d1d2e6c88da48dfb324c37e8c948e8739e44dd8e7a805316b401480c682d305a4536474185d60fdc18988030bb6073a39fc5e1039504965398125159e114239ec8dd0bb6233a39dce5b1cd91cde3b981ce8e6b32ec661473399ca1dcc673410d821a07320c4c5cb0312153a0b2c3e902ca11120f7c32911a5) (ReplayFast.packedGroup 6 0x28666fa84ec942f28345004a139a060a7a508c411198a3362038c0710b411e464558637108e39c4740860385a61e4225ec4bd040516fe3e0876089a339e43498e7a81571b8432785808097012c05584d0881723840e5859901a90436083810c854f180c2df41e1854e102c0f04a0b815a0a5c2b74a098396190e2f08642940f1f1c2a48b0b0f3d28163a0873d02321592501c51913fb142428045118a1614424fdc0fb05d6176c1df47c98f9215d24fcc089039927de2ce83fa8d9f24c436749f58bce232a2b2c21f039e16442b249eb90060fda3eac8dd0fa927a65138a8285670acc14749e7827a072249ac9350ae92796125824692cf29c43f9896693c71cbc290856084db165c0e5415399ca09b46734147828e054c36b4977911a073a4adc92112091f9e40689310a5b179451e88ca875714b41d542639b8e25dc131463d92ee18f23d4c7e712b61ea2288cdc70a2117fe6e385fe877b371c1de422392b61f9c11144bd92b61f9c25e429992b60a62103c95b040d10463f3841085971f9c165400b8fce002c65b8ccc86bf25dc1af43ab92ee0eaa4f0cdc71b9d277e3f38cb493bb1f9c65949db9b8e37424ecc93113ab166443849c585d60f524e0c80d0b6926f651f88ca937729cc32f89ab0a9926e60f581fb0ad91bce3b386f28f2325dc1e187908d2724f40eb8778897f29b409d8a6d049a12fc3498240935b00ec06249a199e232ec27e499f941a01fc537419d8b3a111c0ce426984d22a0227fc4ff053d26760a286d2933724ac48e4999814a0f624cbc92b0f092656223845490ff21fc6ce497792ee29cc7628a3f1d8d25de76285271d8d09c666f855284db09c413681cc8fcf32a40f58caa8e3b29b46688cdd0fcd07ae38e81eb14d925c6154879e92df211c738496d905e20c40e5496b823a29cc08c896b0cf229c24b5ca73100616ca4b4c5eb06c5259e53889a90af12596283820292c729c44d4882484bb339412e8ce692c332ec2038cc30de9069e53988030b66069c1fb495f893a12222ddc5bb039525762068246854b0a944adcbd30c1a2f52499ccc519b224ca4acc7ed1b51239647281c892ab1c3438781ca8b0f20b42c3494f8bca23524a4c777022618924a0c1770d3124fe040807f0b5515361c18b1b0a991ab653687cf0d5913066d884c11b6518ce14f8cef1a050b566d882d51b65033e5338793019e1014222429f8c660a7a101c63304050aae31982aa8be318cc2f840078c66001a2fec4a90ac11156495819c807329d4213848a806700cc01c823c84eb050c22a42639b2236ac26e85f51ba217f46f286011bf2222470686371156098c13a473599e6154c2ae8734927b118c3c581cc885b10b453a48998b2a22622dbc2f30a4216da49dc49d098924e63ff88d907a924de2ce87c7030d22566d888951b6524ce2038cee92531a0453548298f1620a20c7c6f7031e15f20aec8dd02ba2342366c6cd0f9d078628681e0924f20c42cd88708b5f29cc2d78b230b6d24764878827120d150e382854284671f3c334876283df2834405402d875a29bc016800114d6247430582371242240c488890b0d0224842ce87c70466249c34e89d710b207ba493c681124216743e382330d3a1b5c0c383450dca1b3a0f7c34503dd1b3e39e86ce8f571eac3d98a82923b24641ab491b8b2a1b9436b491981e203a4308881c922b04a424c490d8e221862414c4631051242602a88848b0729ac372858309312406539877d095a23fe032845290871784310443f80f210fa40ac8030b691df63be8a728e2703c407a867f0c92198c389475d828a0f2a04bc0890eb900b653a84e5075a29bc04a80970002210c04b8a7509ca0eb45378095000200b45388a0d102a23da421ca6d108629b447f894314e123fe4118a0d14e1210e421814514d61c6c53883cb107e23d651a892104ae20742f188f510ad205611b8815101523de5398143108500b653a883f0c1e18441ab8a7114d628341e5802d11ed23ee128824b150123de0a2884291eb228c46748f394da093409d881a91e3299c14b88ef94ce03f444244018816100225dca7309760c7a319cd110552343a057c633015e23b464440af815e3282476cc93192a2afc64047138c7e1c4a475c5711646110a317c62f0c6a073a3dfc7bf078d07960f2842b0281089e560822691cf17943b54307860e0bba18fca730a420c7a360ca7705b21b0237fc4270dfd2396054820091c3180c30381ca918f0734206807d00aa016402180a6918b1f2c2ce86d68d33078c34c441f883e1262461c07f0451212617581cf1006234a0fcc7cf03f117be49288fc8ac717bc2b18ce519ce33746688ac9199d1fe648789088f330a5c0f8828e87f7274c1fd428597f20a14103470182aa052c314411594e21b9c37186950dc20bb40e789b5022918c623e87988bb329c41d48a83142e16e20bac5d902e90b461688174855b0b44318429f853e0ab2319c0af194505d60ba8632857705d473042b985721c0415d8d9a8feb0ae46cb47ed85723652167ce1f059d1abe2f586ae8f7f12c453a45279482149c53642a98552299a325c0150c950f461e88a728f6f1edc53846098c1229c22e2c5c50ff11b5629087be8d0728d45368a310e5e1fd22c3c6830b0d09e613c8a6c8b8725142e146438e1e1714320452f94ee28344a189f689a3)))) (q (q (ReplayFast.packedGroup 6 0x14dc0f48051009e01242cf860b0062096c25b89251206242c48884e5026e006425484cf083e028c05282f10142023c28484a913f6182c47e81d3070e182c481840500a2167c418896d0d22192441284430cf2271c29881b1035608f414484c70bce1f8c31a8628811f072433d813d040a091200cc327011a0f1400c8327006e06e411e401983920ec409e83b7047a091400c824f011d14ce52487ed0bf20ef430088890c6e178472a855b1cce08bc67d860b1d12145414a83ab05a63a047388847115638346fc89df1b7e36ac6c8886310ba25b450985af12c205b4299473d8f9a15d22bbc83110c6217427bc69114b913c62718567148913be492880d119508ae488890b124a182c1df862111421ef43e68329075226fc41e85710ca608aa20fc60b081a073403180790bce0efc310862911b61ef43e68329075226fc2b8864f0fa60bac154814d083d139630587c30a8e1d1431044df8f860882018c031084e29cc5388a7f0bd1108e0bb8a96883314f40568a9a85fb271c24740bf8e3618fc41b4031896e0ccc05f84ef006202fc2778333096e1aca018c397017e139427b83c5011a182c25b841914da0bf4539842f028602944928903080a097c13083b5076200dc01e803100b6108c20687cb12e200a21cbc689078d0bfe25b87e1153a0f1a05fc60b04b612dc05f853d083229b417f860b14e229fc2f742ff94e610bc25d880f0d02249429e841914da050c27884df05fe093c02d838904890bfe5388a0d124a14f42eb89f313e20bfc41243898bce19344f888ca85ff1cf441442fd94e2096c41589a5134e250c506860b0cda0e24392872305fa0bb449684e885fb26944d3860b1206247c49683a90f5615da05fc60b0666096c25b87e10d620f1c247841902e61a24536866d03d229c450680bf154229c205fca73085e12ec290875f014a030c05f880f01060f4c0e4825f124a0bfc533890305fa01cc48589110f6226dc4d98a83068a0024187873d1196237c1cb88288f6329b40f4882508ce27cc3268136872f1f443d843898c1619b43ce879b14021ecc3e68397123e0e22550c60b14fe17ba54fca7102360484327818f0ae12a760b981c88aef270c2bb4a9b82ee0b0c3cc4895814a1032446c79d15ea1e8a2fbcd9d0bf617dc6d88db3112a36a444687ed0e9a2a6667782aa840b0814108832694c329b451e8a6095270a945494a97865e1e62258c4b114e92a566df85fe8aa315446c44a9389c6291231ece5513be37e430a88890c792a462f188d4951f16744304a8d8e9a000c0a942a38cba168a14ac2a3052923364678b1711991b2653687c10e0a1b22134c26912c90cb6498832c9517203449887dc951316742234a878f8e1a2c34f88e110850b3e70482ce932b1f1c495899494a71f1c52947678fea36a20ffc1ff09011b26536865d0ece1b221d9caf3076529965068a648e7307fc17d46f38e0a1bcc39c49c194e628c44e04a8594e619a44ed4a7f906220bc0f74837941a20da53ec147039d1b261d98af30d911f5658b87d494f72b7422e4a79840e135a32dcdbf13bd14a66f68528829f00347598263029e196c6eb4a698a1e01fc11641139822044c60749fd8a2e27f2532c943104528b6490891c93b729cc51e880d0b5d214e51d8934873f2374468439991f60e7c1cc471f80460224031427394da0b1c173426999ca339c13982688d3739e44148e7a8c7b378431e414f85b228b208ac69b029e0452389c0f90e3e1c4a2f8c011001e214a15cc5f10571001e00382b8856317c4158435f800e0ac2151c35f054517fe4ed85fe94c7276c6f349df93b63792057c0af13bd0aae68482aa93bb327c4ee4a0394c629b21c7c497071d032e15480ca815702ac5354933940629da37fc6ff14e92436305890c8c970044325472783d61c9a2a6c54d14e51abe05e86ae87931c5c4a38667079104b605e812c8e6324cc3984797921e1e5a1a8ca6d0e32178c3e0835094c7334438e8933053f341c68182ab053d2986333854e94bf07d4039822894a301cc24047219822303c52887208a9f29b42f2854e8c0738346f68df8835329c472a822f108e18dc7388602810b01dc0d44071810a01c252eca730a9a16d451f84d28c7b38346fa863c945b37b45164791911238343c84603845e07bc7408eb30c05296e2068244808f08f402382448f9328e43e44a598f960afc3cd4a5799de13fa1ccc399081929566f68df494830bac33c8a41039d07be1ab81ee89eb0ca446a4411882213d2234c913080611a24fdc11b13f5294e2cb86d2870317841c04a4190061fcc2d8478d94da28f42f287cf0cd21e324f0cdbd13c1141e6088c0f14821c82101c50704052946002862e949f29cc4d488010b69151e3e18546949b0aec73845079446141a4bbcdb11b6622544bb4a4b900e1f7215ac2b503da0a3a144ca6d056e0a22524cd070555291e73c893d1cf512fe47984be948b32744ee436b871a0daa31ec8ab1c12211c1dd863c948736ec4f04a4183b218ba51bc90f107e095a106c9a7134a1f1c2ce8625088e083433c4399873223ea519c4d7082128be0f981f503910a7e3f6829f04c528b66eb8262847f2b0411f4a2b88223312512c7c71151288e20884fc9443364c6d2499d933a090250fcdf5134336ec4f08de0870719e41c14731998a333c3988cd91341) (q (ReplayFast.packedGroup 6 0x39c442388ab1c1a37e44ef8dbf1b5636445098961054a13c20fbc2b713c9030e24b849308fa116c47d80c303ee15c225dc10f0399116e230845b1501124653b81eb0906155404185d4813302642c7444194ee1c4445e44238776287c704441f94260ede6c884dd1b56277c2fa8df90bfe185c3c84227844e205a1dac44114ed0ec60528099072729cc0a1844e8717006453b8a6d146a1c6c2aa8a0d14e10bce495896d11f90b860bb87a2853f183c384423792da08da137c9250c1615a2135c179153909a6137826b0399098621389fc840b29b4163838683233a241694149874a09a209bc5c70b9a2c3c53640198032299a09ac5e505d6200c51e88d481df04d40a4858081273a2413180ef142500f60c581910b8d00c62f088ca803304dc2138a730fce3344536840700320b1c5fc82070aae02bc00585ed057a33ec0f48925026e29c42138a73045e2b7c72a8e670f96182c01885690d4236241af89250c1615a46c488fd1206155c0578cd114da156c6f68e151d6620d440688311d1200f44aa8c6d1bae024a09bc137003212dc0da83ec83c306d41f641838c161fdc35886a0826f249400c87cb0a7a182c35081370fee23f209bca6d00320b1c29e8ded0f96157c0188e8918da182c49285691b1233ec5fc82070aae02bc2788cc90e3a29243f68be911fa240c6688a6d03621a845388e151d66096c41a8831109e21944aa88610c4a111c65d89610bce056c509896d0d0e3644324816d03061e7c26e81e11caa156c6688a6d080e081c2ab80af001617b41af84f119921c7452487ed0bf217fc300888914e218f44ef8a431bf209f47068965115613f442387a9181e18d408884d10c72145414a83ab05a63a047388e671cd21484520867900b6162412986970b4503be4b08c6d09e1024e65d84f1198e1c744b0829e80330ccc00c4079862a072a00cc019124a109c53980790bca28f440688ca80f32fa41528557015e002c492860b0ad23624481801901262b7c21a8423036212dc2138a7313f633ec72a8a711cce10b470a803114da334420385ed06be01e400c809315be10d421184270062074c492860b0ad2362467d8a6d080e0a942ab80af001633442f6835f120623f42ad8ded14e229cc1178e551cce38547598e8918da13c4664871d14921fb441a88310d0e06dc4b08a1304c6053c210852280f3035c0bc804b17f2334453682a50aae02bc2ad8ded045e3acc744848918da13c44068cc90e3a29243f6803d1bae280c13187a91426304460789610c6a287433c82f8807b0f4c1e288a509420bcc1fb401986661a0400c860b096e249403c87c3026e123c2f280a106aa0d241ac84930fce29cc01e82f30a3a145c465880f10d60e2c310894901dd00f649c85e5096e123c24e87c30c1600c412d820b011a0bfc0fa8073007a140410284a9153e1e4c317862d10d6164c4e242058552031a0d5c2a90a9504de305853d11fa1fdc2a340ef81de1e4a03cca6d03d2101c66889250c1600c447e89030ad210146c482a50aae02bc00585ed040a31b42788cc90e3a0ac41da8dd700f229b40f48cd11c2a182c75980a3014a380473c8e55106a20c474486b1036e37b467d89611492284c3f682630356399a03cc079072600ec1b2849d076e29cc25d852102860bec04182e104c101e60188a6d03d208141da8dd7124a182c2b48d89080e33441528557015e002c2f68c6d09e2332438e82b11266157c481840511fa385475984b7081a37b40dc8a71076229cc28f82f3098e179c09b831d02ee0a5c0e6849100f20d6420f44c7901a232a0d5c1430355107e3e880c4876b0f4c1e2845c87631404105806307a6023401b826184be0ec413083b4840b249430585691206101447e8a6d03d2096c25b820500060e4c01d836514e212741db8a73085e12ec1c3880f0bce234446e841e840b29b40f484b7098e156c6f689250c1615a46c48a6d080e33441528557015e002c2f6853d19f60d7c2af88fd1c2a12dc7448c6d09e2332438e8a490fda17e426480a505ee02646eb8e55077a20d44188601036e22244b08a131b2213744ef8df91c1a22ac0d482051ccd1326492860b0ad23624536840719a20a942ab80af001617b429e8cfb06be157c63684f119921c7452487ed0bf23a242ad8ded120623f40f48e15006210340dc8e67106a20c40db89611426364426e85ff0c02395444481a9115638346fc81e113bd131e539842f112a06e220fc77904550ede538800314da07a412d89fb0cf208ac45383bf0bce0e1c538857714d90e1e536852104eb050c11e422b94e22284175864f0ae10816290827483c3375c21083d3078a148c19341b994da14843f841b78f5a25543ce40198d0200620d8c1eb03d2195c350401980a2167c305801914da249426f404999861bd4509401980a201242cf860b096e07a40d884b7003206dc1e341b194e610bc2908143014a249426f8a5a8357148417d82e1011a0bfa09bce671caa156c1178cfb0a65028624b81e0811f0d643c9401983d2101c0288bf9040e155c057800b0b3e385430580311d6614f467d8a71045e006429084c91bda399c2ad892509be0bcc47e89030ad233446c485ed0abe0d7c04782f71bae395463684ef09e2332438e8532811f012420680510c16167c49284df04b608ac2f381b9048d0066538853d0a6a) (ReplayFast.packedGroup 6 0x6a434282f28353157c3058925120600dc29e818304de1f9c1c485e71b120a942ab80af001631b42788cc90ac633ec1af871d14921fb42fc85350a6e06c470a855b1bda39547448397113e228421083bd03c2180450988891b2213744ef8df91c1a22ac1798a6d14e2002407880f90c92251c0d484431cce127429083670722016a1cbc9250c16240c4858009030627ec01b853d04de10143ec87e70712179c29a85371222064c179439187220e620e2c4f103c1064e53681b114e219244a3880d0a460fdc02d8a39081a0714002836706c2127449d85eb0b02063c0c983a88713182c0cc868505e506661df860b124a240c21088a1113e09bc6c48cfb054a31b42788557015e332438e8a490fda3344536800b0ac60d7c70a8e8905e629c41178cfb0ab637b472a80f101f2251c0f781b7104a3acc4b08a13076e066473341e199a229b45038960833326044be88ca830709bc6c482a50aae02bc00580090c1624944818c6d09e233242b180370a7a33ec1af84050fb206c470a855b1bda395453884b714e639a40c186430bc232ec6618cdf0aa629243f6809314da334418f85210286258440783091426234420688a30842206c0dc86b70f961c943b58eb309a23a241db418394e600dc29e826f0012182c4928903080a1f6447e81b114e212dc0c1860b124a00dc29e88fd0f861fdc350418394da0c7c21785210286203c184840d103606e402d87cb0bce1a843b5862111a21a4c095889f114220940cc841281271f0c1e94037854a155c057800b0c1624944818c6d09e233242b1826f1b1206c470a855b1bda395453884b705fa00dc11787e714da334438e82b1030603a407b86430bc2229c0f78961113e22842108eb3055607843f686b319f6024c73384610af220344c388ca8307182c53880370306251c17941838c16249453888fd006e29fc1378d89054a182c4928903006e1f9c48589fb14da33440d88e1505e612dc3598cfb14e208bc1cb82fd0ab637b472a80f101f219240db84c508b626a44d289a7031e399c3d5897912fa1cf201bc4b7072e09bc004860b124a240c20287d9036229cc01b89250c1623f43e18182806f29b41c4831f0a420bec184830b081a016c01b82fe899f28e449a438994e629b418f8521101e0c2420681b90712016a264c76b068d131e21a82fe892314f43cf447d83d61f1c350446b94ee155435087cb0d05119e0198a6d14e629dc47b85d513c61554392863e88c30e1c4be898113e9116e2038557015e32ec6638cdd19e629243f68eb30016158c1af84b70fc20f1c04981730d82375a0d8c1f103610f4e38c86a087631eb4329857c871729c432789ab09890dfe0bb832f057a1e621a2c313062a236c46b832903961eac18c89148603172437942d38dfa1b7a072c0e50541089e154822684bf1dac1df87bd065104a624e848e81cf179c1c340dd85d627ac0e740db94da216c2a740c386120732052c80f08a5026653886790b0a259c1bf400986660022027c47d091500263408008806729dc38d88ba801300245334019814a0262004c01900120ed45384009803229dc3058a71141a002421684fb0e461c941794009803229dc48684b707160ec400c8a770c162494481840514e6050c004807303ce013c164852511ee203c3ab8245006610343fe8028809f0e2c00481d3003229dc25b860b124a29c450689031222242c539814304b6013c0928129003229dc25b860b124a29c41c5804f11ee203c3ab800903ce29cc0a18289024a01cc0e9801311fa240c202845b07622834488890b04b6127424b83590926030c07380db04be0b4c14b80dc85a729c44928a770cda14fc1a28545136611ac41284670c7e04ac25f425f83a629dc5388a0d0c16155439182f281b712745168d89003229dc1528557015e002c305892514e231b42788cc90ac632ec6618cdf0aa60ac41c588f7101e1d5c668896105561fb45398143024a00240f380731d12283472a89031222242c70a8e690ab637b4758825b0d6233ec3368a1301b60d144d98e7b104a20f413189ed1bae22341e98816825302e43368129068a26cc41289ed0bad04a653b860b14e228342aa872305e5037619780c681b7074c53b8561123218fa027c38b0012074c00c8a770c1629c45068a7313c625341794009896e00641c58a770c16249447e890308b629c4506890b14e6050c13582ff0916127402780090a76037409280db03a2175c41a835681b729c412d867b107a0b4c195404f89260d6424e80db096e0ec400c8a7714e2283430589251206244448588fd14e6050c12d812911ee0494407875708c2074402785f10cda14fc2a2830104be22941fb88d1068a17844d984c888c30d6424e80db003229dc5388a0d0c16249448184051222242c0a1825b096e124433d8289107a030c23089b3098e1e4c146866d0a7e0d142a2830f0602229412f42d3936e0b4a264c63f1049131e3e8810f127904a65388a771206101428d89e30daa252c1ab81d1025604a433d80bd0af60aa43c1877b0a7e25242a280c5060201fc12f445b94ee29c450680830baa1554391872512d90b4e4d987aa856f33ec65d82cb080e29dc506855b1bda3ac4293843b0aaa39e4744871b18da334410b85ed015e0d7c6638cdd19e629243f685f9077a180444486370a2a0a541d582d31d02))) (q (ReplayFast.packedGroup 6 0x13ea253c4a7096a2a0231ac5ab0102031a314ca67052e16b230bc5e70bca0902289c513039d0e5630880f101d220721b2c3590a9508fe11f823c81ab21c443e80d5072a0d92294c3bb0a52382a0b3c30f0bb6059c31445eb928629c22eac5dd11ba28d43ea889a8ba729dc53d84a08b9b1f041fa45c794ea0024535442b94ea10ac1e343178b3a274c18b438992560e222e0c2c700a2070a15ac521056916be2e085d308ad168653380a911dd149e2938a3f14e515de203873314d915c619989688ac302bc10b8c6c87f329bc46f83f88a6729bc5338403122d0ad62998a768457227c115429185220ad2017c011005d0bfe17f8a7480ef07d403b443b928a10ea1d4c7ad0751064e0c98a7483ef07dc536426184c229da27cc73914ed10c64e887c8828310c40fe8140877329dc1dc84f88aa727fc53b41ff875e07fa1d9ca6d0766173a0f3c1e714a10abe1578e0089e313c4535454f8f961f0c11e45478082031a2a2c6fd05c50a261448a6e87af09ac1eb4541947a1d4a0ecc1d9082914fe4ba88ca8a771bf411a45338e5e1b5459285728a631dac0e7452d8fde0f1a292ca3111a5114e4198474836f1a1c0db444f94e6114c55a844e8a37096c1ed42af9c060fcc15745138c9e1eda24dc5970c0e126a283c6fd0b010d962f5836487df0164068428985ea0f6a124ca6f0a260fbc3fd405f94da07a4144405380be014c12444fd8c1624ac47e44ef8f3e2c2c3cd44e58c42041431644dd92ba29b2264ca7700662c943eb44c7941a13ea243ca7502e610d41f64483916207220ffc07503fd067e0cf81a510e50b9632482e488fb271c538447594ea1274243446b948a159c5354467990229ac63685671465118647f844888b7128c255877688a30a5c28781f11185110e0f8850f00cd110647188e9150510ee3f4881e883f29ac29e860b106a17a441883570f8e1a82209c405076d0f762ad8dd887a729cc4e985ae860f0bc418343b794ce00ec07f80c8876b24841ea434192420d021d4c2a90f1208a21d1c96d0bd10e6e53382f505ee02a40e682df10310e6625788ac862b249418a4345849a093c1cc839b0746073202bc05706890e5e347848a8727246405f4391813e07321c6ca0f10150e2641387f880f7299c03d83ff021203120b8c07d00b20f8a017c171005d0dfe537884507b90d16537805f108a0d121bbccc30e3a337c39a436394e6274c542434580be015c1ee429b94ce0a6c2a0430f9262176c46a4077801a0b6403b85a085af159c53542b794ee28c42b94283901a26f212fc257120e091e417883e83c3244444141c583d607c435041a98fde282a004c33300110196135806480e329dc5068070832f209c3cb40718c7e13ea034c071039101960348065038501c651780a900e1021e49284c8806f29c43f989628013299c538803714ee283400483b5006629cc5368143038a09bc30589250bde240c20287d9035210b423a842b085213ec4f1836306ce07ac01a838d0392103402d881b048a179c04387cb05ae1dac31081d902560bac0cb83568353299c13780090c1600dc53b8925120610143ec8d891c2a07145388a0d006629b41da8a73028639a42af8e55096e0784123803714e229dc50683b514e6182c0f0826f1b1200cc536840717d20a942ab80af001633442f6800914ce24944818c6d09e2332438e82b1080a1f6470a81c5028639a42ad8ded1d62097c40783090876103402d881b048a179c5fc87cb050623443b58cfb11b210842688a490a0e06a212fc03714e229dc50683b5096e2464233424788a20e4c293880f0612110418788cb081a10842f382b70506091a0cbc19711a107860198a6d03c611f20e2ca71006e29dc506860b124a071421684fb0e461c9427441c584de29c401b8a77141a00cc536800914ce182c4928903080a1f641da8a73096e1acc3f083ed038a05cc0f08309061610340e4846b03a61c8c27441e1896e246423341c594ee07ac2418555061617520d8c3bd0c0100de01b8a66814314d405041a99caa243c6c48c6d0fda1ea43988e89083d06664e587aa8327004c00b84c6830728bc360414f859a0a8201bca71096e182c4928903122200dc2168adf084e10cc53989fb029e074c2f088a701ae09ac44f88a10096140c41280990ed626943e6825e829f182c0a7868505e5053e1378d89054a155c057800b0c1624944818c6d09e233242b188fd006e10b42138a7303061c741588adf086610d4536837f19f629243f68a71045e399c70a855b1bda39540e28e891426053c210826314fe3aca0a7c037084e29cc3058925120623f4216818315be10cc21a8a6d06fe06642f38e8905e609bc6c482a50aae02bc00580090c1624944818c6d09e233242b1871d056200dc56f8433086a29b41bf8cfb14921fb42138a7313f607145098a71045e399c05084050fb224444858e150ab637b472a84b701e203e40c981ef0a3e0b24150814f06ee035c01a8360830724444928a710f860f242f28a3d0a5a0efc18a889f11421a1c41289a512ea214c1a24037854a155c057800b0c1624944818c6d09e233242b1826f1b1238542ad8ded1caa29c401b853d19f60d7c0c1822f035203a407b86430bc2229c04981ef113e22842108a6d19a21c7475989611492284c3f68e89076e399c40688cb130e25f441241a98c16) (q (ReplayFast.packedGroup 6 0x1f7e5368cd1080e0a323ecccd114da002c20385ec8faf002c66485628e6b332466e87348aff15fc535468b901a14921cec00914d509966d88db307420e7413243178d160c5a3eac68b0a910c5e3e383168fa3274c44c4077802601da12ac66504a90cf633283ca82c300b419e414b829605823e6c9d31236087c0e746c38f960af435045a594ee0e2616c86c28263182c1c44123824604c421a85a48f93249448347b78c160b923d8c0410af510ee21d8a768f53179449288ca8297052c438452d94ea14f429647978a1e1e46193841f084e14120d4c53d0351142e52189e110fe142a25cc3e50399103e03f80668543103c25c82a08de71bcc537478f94de1bcc517478994ea05fc1f846058c0a177c5474783947a253a2bfc57f0b011dfe533807f08060a5c3ef447380fe11ca3bdc91b15fa22623bcc1ff01ad02d625b8009090e0b645374085816a02123b8c52714620ee23acc60d01321e6a3abc13302560b8a3a9c77104a629b221dc4270875133e4e787cd099d1cc63e38a3913a224d2238ca6d0a4211c2379c40305111b5e0f6806c8da3274c53944bd9902159c25e46a386ee292233bc47d04750c3e46e830e864f128456f83268cb3179c1a64635894612ac540462d8036008c46345fd92be29d20ecc1d9055d17e640689d3124d17d6406883a8bd729bc1d786588b7717d42fc887f1b5116d633180da8af324ac403896d10e1135e15284d689ef1794498862c897b3224522445f88be29c2177c33705dd12ce03f822d14d217f2015c02b00760d8215bc943056d129e53783e9122618d2123c60f0c22091c2dd44a580b62672235ca6709ca16b21faca3114010f4625884af0d021b5a192c8eb14e10b963e383f485a7248440288ca851b3374679428b8da2233a143ca7703f610ea110c7cf0441088e34082d282a3054453841859976101c25e41579222242c1b74151817a20f459285888227179c24d40a7877224745374099813202b453340998c1a29c40c2892505160a3405383ed096229d404c84b7022629cc406815102ae17ac518833f1381055e3068a71030a2494145828d014e0fb42588a75013212dc1408287064a29b40898a73101a0b940a8882f1062114c0ab8a6b14e6203449283b90a4e13fc01885b503961a1c32482230dee1dfc1ba42238772149c492833e82af29bc175822282a3164c1ba88730f1e1dfc0a8815709310dd608c85930e7a21ca172c60d0bdd088e539892513f6229c1df867909ed044e53a84af07d9026653a832514da0614053828d05160a1c140860d05ca29dc5338be9015a38543e383ed04de362404c8521151e16742f084d30de502666408561054a155c644846b19921c745fc8cd114da29cc733826314e208bc640856100160a942ab8c8908d633242b182b107da12c449287c71d6629dc7448a751caa10e449484a50966127424b8a6b18da119c34b8731082a0aac3f680990ace37b464085270a3228140898dd9044502661dc850114de12a417589fb114e0efc04c84d314a61a42131c9250f8e2a2c547859d106220bc2f08a87062e072a111c22304c50b96533828d014e1834535892905160fb4258832514da06145388287050202b43e382e5123220d454788a906ae0ad426942e5924a1f1c4948a7114e6250c518869705ca29cc5188a71128624942f787c70256111c0d381ce85cb0b94404833f0b690b96492835705ca0dd40e54097812e29b2192c325015a299a192c60d0d99052e0a5887a810f1f0c2f28086864717944928322831329b43e185e5031106164908a75030a29b4053828d051618341f68325113a12c453685790f861794257886703110c963fb88fc830b299c05680a714e20a34145832514ea0fb42588579095e29cc0c289ab07a10c9653380ad14e20c9425384b114ea15e425789ba894f029c146828b07d90c9653b8a67015a029c146828b14ea0c94407880d14e6148447b87530af10c96143828d014e299c53a80ad124a0a2c14083250a4e0fb42588579095e29cc51e8676864b029c538828d051629d41f689250062129c2ce87c70d4620bc4b6869f02de0c923a9c4b107d919de2ce81bb0eb2127a2bcc925126e167441a8a8689ff251c490880d00621a444b689d887a32c944e0418594e229cc4d5811b022e28c44a183d11382061453a848d0f6d129e539865f07a510ee53b8521077110763f281ca814f29d40538433086a0cbc53340b18396107421d40a794ee29d42168a67016602c445c8919106a29cc1ab82b680fb29bc02c807d00ae029a144ca6f00fe143c144445f8af22bec2c4431d885a29dc15b86768447088c20384fe849b093418e44598b3a265210dc21b08b2117c3bb4269926e29f2133c7c70c162a3a132c26904ce09a413284a684cf129c13381cc8e171c2c1e3473d888e18940aa81ce8cef19dc5394739906617a2399c9290bad15fe582857e837f21c40df88788e5f07ac2eb868114d51c2629e860b0d411bd630688fc8de712b425883250d3e1b5641783408d6f24c426f44eb8f8213aa359c60b1256111a1bac5e106ea190234bc5910dca0b8a349c5dd11ba2352017c0b3006a00ba18ac5e5147a0c52313c5e5124a1f0c30586268b77072c40285ba8cdb105400182ae891b1274258848c8caf0bac3ff83b48c7b18f453b444380fe110a31ec63f141e) (ReplayFast.packedGroup 6 0x121c2198201005d06fe53581bf0e1a1c3c4b685e8850b1e3c0ec41bf837e0e3453b87ad0a7a1eda11ec60b09bd06fe2ce880d124206fc386870f12da274c43841bf837e03c4074860b046d06fe267860b050a012c2ce8653101a24841c68a77037e0a1411e838d083229da11ec7f9101a248411e838d14ee1eb4142871d0d6e223211ec54114d906fe53786730b8a282434886870b1a199c5308145058e08f418786ab10e206fc3e483ed131a244433e87bd0c3e13d2187c5c50d2219cc419830f0ce108f621980d70caa022c039823d09c212023fcc60b124223f235bc38d105e20343438a7703d21dc4018430f88fa194c3d6880d143a1714504893b006e1a1c2c6897b061e063a142c28512422034387870d12da1f72142c59d0c161adc536838d14ee0a1430587ad05c91fc620280c68fd321cc5908876820f112c083869a801f10d4007467584d611320dbc7ad0fd213f441788310c16255433a81b70412179c11f47e98e0a1f0c38447e38cbe088a3d9cd9d0ece13e23d4cce70ea63392012c025004613023c7c0fb022e25da00ec01b003a1302236ca7514ee283c388846d09f617444a6883e89f3196c2a8842883bb07744d884f88f0b0cdc17e477d94de07cc16c878e8ef320fc277476985d61fcc25346278216189a09bca6d0e0a17743b481368e5728f42f185f48e53183c3f847278a16378238fc3130a46134a38ec04b0ef10a3e15e8099051d0e36388838c838f071c4f446d99bb2196a28dca430e69117e22f84a90a3510a66c88428882328ac20846cb92e60cfa32bccc30fd110a63518428889b29d4213844c807312bc01c405380a610fa326ca6d081a1a0a30eca6d00361c7a2bac92f0ae917ce3e3878484eb29b416382748707109c1c18a708ab31b942ac420394da334420382028bdf101c02445cb880e18ca28bc51d0a2e2a0206ec69701b916fe03f85f28b571f2c3e082428b17364432b45658a421ea4536411f8d0216fa007c00f0caa047a2a7c9310a8109f66c9827c8a67182c07b80f9103913fe28b85090f21137653689f909b913e64d781ce84e3167413887848943089425e8c6e88e3159c53c8a22889f32043f144298cb61f5c43f8da4882f375c4598dd887ef182c2f7402f805e072205cc4b101710f5e3e386810ac90c9653886531436270c19241378b961b2c09b42a58ca629c2112c2a5148a277447684d6843b087411280c6872f1e2c1cb43bb8952283c250414b9242052a1cfc4070fd90e5e1dd866d1c110cc66368206861710a4185877c850f29cc256844e83fb176c1cf41db94de28742d541818d4229aa095ca75095e121a094c1fd08e1004e4c48987002600c434840139312251c4c181811306262c0948a751286004c4c48817128a251c3b687f9085a2bc4095882d11f9060649581f882671a34529412b94ee1db45788a750666060423c813311fa04ac1cb413394de076c198871d11fa09ac0998a5283b71794536418194ea0ccc53b85370a6a0744074876d0bce122c53584930d0e294c0048a6f0662179453685210caa050c30b83870a9e19343cf84ef0e4e1ecc39488fb082e076c299890280271fe45788983131229d440b894314ee262c4a3842d03f2060419980128303260c4a3898903f229d440b87f91316250c21682870301004e00b801314ea0f5c3858a52850f29d419981d114ea29dc3858a6b14a602d427c85e514d907e6074896d13a906064c1898914ea205c0e8894314ee262c4c3842d03920cdc3858a5309fe171c1988a6e825325144a3876d0ff2250c4c4898b130e260c591842d025226244c3803082531a440948a7714ea14f4419813302561bac36986d903f229ac30e86e514da1b84143872b14dd04a653a881714ee14f449289d90bca29b41438a6f07ee24141f68333030229ac094858b04551cae3958848902f12b4495892690170b643fd471d875e1fea1d8c3b114d50e760188690872f29d41ce87c7072e1b4a2efc5df0e39201e53b853d050d1ffe72a88888ff714840f487968ff3261c2fa47f589ae288a3f8c92111f9168e3a985a28fdb333c51147e999b22a6222cc60b08b1081e1038a4513ba23b453c47e38fc232244ee84bd18de29e23ecca6b18da159c54940078596001a3ebcdc113bd1cd66e08a628bff37042ff45bb8fea16ea351c7f51b551a663f685ba8caf1fb46d542ab99e20aaa320ccf1142515862b08cc68c5b1584664400b8ac2002a057c0af198d177e0578cc889c702bc00542a5854a138a2abc2a50aad081e10384e285c31274258848e82f705ec170402b8056299a2bcc0f90af10dd608b837484ab254412a412382e6048a278c0210c590ade15b8a76898f131c53b424d849a29b2233c1210cad0cd607b8070805f0cd40174327864e29da1afc5df0e321902018c925006109c62238268800f158c3518006806729ac01980af054a155a019c00b09e21a643eb82b108ce32ec1af87d714ea0ac41388285006629dc5078a7088cf333c39a84668d331f6415887df19921a62278ccc70ac60ac41bb82a509e231b23f0c2070aad1a6615284f118d9119e15284f118d90a160bb82970a7a026434c4271921a29dc13882a508cd09c613884bd0fc60a142ab42719992331413847d78fae1f823f1c419097a31b410b47e1854a13c4636435f99f60d7c3ec85431975))))) (q (q (q (ReplayFast.packedGroup 6 0x44c058472794ee07ec21d471d92562a222c3ca770a1e07c42e94323946a0c8a1cec58707391bbe2f086ee8e231f3c3b046a58d321a92387c59d09851a8e3348a3512420e544e9880d0e561f4418186a28e1b222424046cb8e560e5418146c58eda0bca352c1b108521a92240c96f0706120235ccd9d0ece1a222a0c54107951ade73384f4890317f4187848084bb292412e46b18322395439d433b9bea0cec45582d109da0aec52683c08d570b5c2e546a58e0e17fa27ac96f0bf909763d9825d09e9002e2b0800a8c5b18b40054331866218b2320ce550bfd052628d83a10291108e1d384228b9710442e587ed0c81054e012801d02a5052628d81490a15187e38385850ab6187a218c92308611a8e19f89a28d2724c413845f9924217e2344cd9d0b8a17442a8c5510e95142e6ce8a210a15165e4b2859684b317142e8874b07420e9412c86328b2f14442cb467d84fa1c9a2e0c55b0b8119563da88488c7b0684575821e872f25bc31d8301052a09cc2fe81911cf61d0c1cb873a878317f417e83c08a17146c2a8850a8c73165c2a885be8c3f37644d045ff91560b4431b83010bfe0a5230ac73b0321178e6f685e28c2710441cf46018fe626d42d845ff92de17f413941358232048409a41919d060642187ce81061d0bf674082fc8bfb3a040c845ed9b261a8a180ce8906010c76744831c866b2a5419a45e38bfe0cd21dec3bd0669174654a86008b8b17fc30045c3952a184a2e0c5ff0c25142e28587348b7f142c6f145979486378a2c6c2a9052e1e722a3c54714cd14ae2958a728a8712b42a1442b885629d2007c017001d0e3615c838c800f2924003838c8ae724844b688fc810b0ebc04241659cf61a6c4a98164894b16ac25243e587ca0f6204bc01b012d08862cb822084bb0974319452994ee14a42b945558d8a2a1a2a9ca771462250c50685528a532c942aa43dd89da0f74294452b93a620344dd865f085a1dc41e945298a5614a22c2ca55067515e604c89408ac71d4c39b454f94da1c6c3564543896226ea2a0c14504250c6618c8328876729b40e5885b0cc60eca142c01d050914fe5368cd1080e138c52b4515831e0eaa271cc8109c5025e53682bf03c600840118097156a1372277c8f309dd13e618b82f289eb3674524895909f2196c31987a9074d0e7e54c839f055513be04b84c089c729ac63685670fe9130e4e984c2885705f42154415882a1c1a270c5170f2d137e1c1863b045e39a20a5c96d0295128633489d30b3a1f3c1a542d385a6072a243c55709411206185829488bf28d422f41f983f2072a02ec11100b911f649288e6826b249409a43eb947a0faa236c793110a2042233cc6d044906360c68740889725cc29f410f948e043c225444182ee11321bec8d906f90fae40689210d250f961f283eb150110be3a78751119500be0178a70878720342a743c184e60a521d5c9310e7e0f021b9ce5b06e50e366ce85fb0aa21a6215dc2bb0c710e0e423863886e7211c739433b9bf6383a19acdf90c290b2e16585ec8657138c2b1400b8016158a18eceb10a290c3e75883c286173ac41d543019d66145217eceb3078509ce75983aa84cb10b41c140e781f6039a0c1c9750d9501f60c18a7680ab007413240438086015403e403f807e29b212ac5bf14dd07e607881f8847f03dc2bc4213847e29b20dfc30b14e506de3d38a74825304a4536412383e6048a0c7c25514e505ee08c8466828303cc19a4137877a184a08ec441119900fe045803f05b5039e08e8300816b182c3e186a0805f00bc42a4045907e1a9201cc925108500be53a802f14e612bc01c8a770e22283c18e84fb0ba211b44a6883f0676122c535849d0d4a1a0405a4039807229b453580450a7a150a03ac47d091501ae45283b4808b0114017844d14e5011601c8a6d14d605dc2a14039805e29cc03a8a6b007224840178a6b0f5a011438280e702f501160178a73095e109c18f807503d214840a18273103609ac04a82190f2100e6226853d0a8607a453984af084e14840a1809f085e0b1c535881b008e09cc0358681039a01140e186e9076211f401c82e904260502073c7510e9e29cc21384af063e203c46540b58d720ec203ac07514ee1c4448c863d0bc2099a03ac07514da29ac0178a730286148405a8a6f01ce14f40db40e7889a06d40bb8a6b00ea1eb4305802f14e60b9413381eb01cd02d60178a6b0d0229ac3d68a73016a29cc0bc8173101502d6226853d065501d6492823d0b3900be53581bf005e0bf418787050f5a0e3453b80750a7a21d203aca6b037e0c3c51e804b001229bc20186530f5a0ccc25b838d14ee0fb42fe80b5085a1c7406b813703a601d41b989a9031e1a1c53784030b8616fa22fc5e311950dce22f8584861f29ac340838d14ee12dc535800914de29b438e8333078e14f4245847d03fe012c32987ad0afa0de435c86e909de170441f813d0e590bf617e81770a8629aa17ec02f009606fc535800914de0e3453b817305b21a2420186530f5a0ccc536871d03fe09ac17a866b05fa29ac0048a6f08060e3453b8a6d03fe09ac17a800102ee1a243d684790ae212641bc86b90ef10bf61998a6b096e0bf43d8837306c100be492802f0b3a08f2017ca6d0c1606fc535800914de1eb419984b7071a29dc4098267137214f435880990bce) (q (ReplayFast.packedGroup 6 0xfb2017c02f14cd0b4e26684e700cd0b3e15482970f410ace43a8a6a83031f040c04049951a01220f6c2070cad04263bf802903da24240e6410783ae042408342a5925610dc1d141dd939a26fc0ee429f99760b5c1cf429b99761f84057844f06ee32045358c6d0ace29e43094293844a1bb45088cbb09ae00bc64042118422206a0fdc65b134207ea143c40d0c2d07464d081d084f705fc23b817d0711076e5388e550e86076a122ce5514e236743d9870711561d2c4d08df509da0dcc26f83010e6a0a520fdc5e30b0a07ea11fc55f0ba101166408044840310a43a58707134222ac6fa8200843b009c53587ad102508266ce8d890e961ecc0d2c707115639a4104896f1cf2137c0d2421994ea0fb4244833901ad0806276820083a30ab46fa8637059e0742107c3d10de108267348a730e0e22ac4b7863b06020a5413985fd032239ec3a1873b08ca108a100c2d1149a0aec0d241fb911222ac0edc63703a325bc0d2c301034906be4908906834b17f4139829483171c1c455896f031618ec6fa830113420a5400e878f04e613442fe41a38c1a02a40ea8236833b244c12b418b872e25bc73c84df0781060e305808682d30a4c15940b98b3a02e4367409182d2024206ec6810f8e03720b7c9d307f504ee53a84930946123a092c60b04c5009e0138a6b12190366081810101b21ddc28b82a0818729cc09282870276030a0b2c9250b3a274c406896d10f9056653589bf0dce1602058c92b0b3a292c3ee8801016104564198a8b14e624ac2ce8a7506720ba445c81d507da12c41a0876d033a1bbc54740b18eda02c2089c6fd039e062c11a40b98f9e1d541a540b18622130c39e404d9066114c1b681a30dfa231201fca4708260592013ca6b0c1629d401f8027022629b43828618804f29ac53b815903f629cc01f8a75022a29c41bc80990a7a100c34087ad054a01344928027085a02e40c183af040202c40b785e70a4e25cc24f83bb0b721aec17c825b0ae212620c1c4b114ee10cc2168925005e1a043e38697054a1eb41bc853d0c16035c3f781d10be2140c2cf820f0306127c22385890bc210740e740b994ee29d4013842d009a00fc538815903f6026405c802f0d0229cc31e89250e621f1c34b82a506f2182c0e885f10b3e0b8c315849f088e1d6c37385e10cf2073c0e58803034e1f9446483250bb206bc2d840b981ae08042f38266804f29dc01f811514ea0ccc538815903f6182c3e38681124a0a943d680990a7a100c1dc851f0a32009c05c87bf05c2125c249827b0f620ec435d89490191009e0178a7314ea29dc29e8115007e29c4026815903f61dc40d289250d0229cc3e386970666182c0e885f1004e167c3df849f088e18f42f08679039e1a4440a41a5834a05f42d241a5805e1a04539804d14ee00fc08a8a75066629c40ac81fb0a7a1dc41dc85190a3e0a943d6840308720fb423a849709261ec44928681013229cc3e3860b0b3a2034349837b070a2524527862905360e7421283cd06c105be0e982010bce126c03c404d82b200fc53a8115009a039a0acc78d14e50456535868114e600bc4e9859d047e0c5c49587c70c162a2c2fc880d12da255443985af07c2069426540e794ee07fc06b81fb0a7a06a400b86c0809b01342f8404594d631b4238403f94d629bc01f809914ea0ccc53886530f5a1a0453b853d07d207ec07384270a4219dc1f88501041e1bdc3d8827b05d601142e484690439039e5398a71005e0de45378681143a19cc490883f0f8e167432189fb0e620b8c4b686a7022a241a022c0990ca61eb43408a6f143a19dc1d886f70f621cfa01fca7714ea14f41f481fb008a109c290850101ce056425883ed04fe05bc53a8a77008a109c29e815909620fb413d827f02fa2bbc073892101320fa429081fb0a0229bc17d8a710ca61eb43408a1d0c16076c1748219007d076e17083b1041e1bdc3d882eb094e1fcc37e85db0b9211a406487c709c905be13385e704320b6a0acc92107d229dc022852114e2194c017868114de287453a853d03f605643e3802f07d21a0402280e714ea29dc15f8921013214840fd853d084e140453782fb14e2194c3d6891b052e15bc10c817f02fa225c122803f0392179c0a2800104120df41a582350b361b8437e81cb05d61724323846903b608744ab87b082b31b2422c860b0f8e190c512849d04e225b40b781a281cf0fa453b80450a4229d429e81fb084e29c432987ad005e1a045378a1d0f82039c08f829f02b212c41f6827f02f6073c37e8583046a198c269875505a5056608f868114de1dec0bd81ce808b29c432987ad14de287453b83e903f600bc5398379008a19cc41f85f9101a098c0e58955057e08240ac85e705ba2304121852707a51b2622c8267144a20cc269827f036d0fa604c8a7514ee1cdc213853d14d629c432987ad005e1a04536892107d21dec37b86e509620b842468785093220cc13d87ef0082241c03987f087d329bc5368a710d9229ac3d68a1d0ca6039c49080990f820bac0e787f307d2076c20280810c1616742f2829708d51cfe3b486fc8e6f29ac5388a6d14e601161bc87c10e0a29bc33980448df3248437c473584e617f40c8822f1cd21cea1fdc59d124217e41fd823f03961db42f086208e5b2484413890f120d044e53b8427100d02c649281d30402) (ReplayFast.packedGroup 6 0x66639187d4831f06641eb41699296285a0aec297110105562f282eb1135052e53782d90de5047e0518254822b159c535410594ce01fc14b836706d60bd408440fb8e0e1d2c0e8407b87fe01ec25d80c481670ccc1f840918122299a053c72b0cc2199c0a5409194ea024453580a7022a029c537892114ea024420c8a6b0d0207c429e87c1023e05ec1b180b3084e055466781a90a42000406082fb012a041407d88dd0df20f545148755147608d437386e305da06bc42c80b882ab29d40488027083229ac0538a6f0d0214f405687c102f602cc7348363084e047c5168d890066156c6f68dd70ace32ec2b082971b3a38540aa8a750122009c20c8a6b014e29bc34087c102f602cc5168d890066156c6f68dd71976158470a85770baa121c14686ed153217dc72a81b11112082452b84e282ab25dc0e786fd0bf6165411a81b107a2198c1f687ef18da000410b88ef107e12f414984e30d3639541bb82ab12b2196c38385ff0e3623d208aca6d03521f1c6eb8ded14de156c0138cbb0832002c2b087df14da101c6688c6d042e12f43768a99071a06c46ce8a2d1b12256419b843312420a5c0f880ad0a7a38540aa843314da0afc53789211bda106434081f10a7a2374291815d124229bc53688dd0a46375c2ad80271976106400585610fbe101c6688c6d042e12f43768a99071a06c419b8433052e07c4056853d06da13bc08a814682bb29cc4e9871f0d162034218847b0a02057451384a90b52055c36d415582aa29bc6368217097a1bb44908ded0d02274c10f87cd12ee2364345814682ab29cc734809706da1484277869b0cb61c1c3208115805a0454183875f028a0b7c40d82150641051e5378a2d1b1229bc2ad8d9d12b2375c32d87071c2a22ac1688407048a138c52b4115805a0f2c12f8307080a0b7c23641058d02073c37e8595041e08d2060c7130e3620fc47a40b387d61f32053c0b3014e009c0f8829714d201fc2878a6b012229d420180350076035c06081a9081a0eb417a82ef013a0f8a060c02708321a0402081f1052e29a42218451015a29b43e0811f0e3628d4389888f10be07340828921000a1dcc0e786fd0b2a246c35785a710a21e1c22f84e8816729d40488027083229ac3408451014e07c414b8a69088601fc28780ad0a7a02cc01a80a68167035c2d2836901ce100c00b817d0a4e0304536829106c6047c05080b308de116c1f640b380760d8c49080bd0f621abc24e848d08ea114c37282190df60d0c37c8635039e0f640eb84b8814f01fc04880ad052e100c0634091812220c407882a48123182c0b48a6d0122167453a8155084e24ac29e80b314d6029c3fd83ad0fde1f1c31085e103961b5408a835c814f02440b48a6d14ea029c0aa80b314d6182c2ce8427125614f4537814702fa07943e380bd0c42045423a85e10c11051e533809102d229d405381550166182c53582e9036e10140a387ef0002072c3e3859d125617843104147884e14f409d80a114da14842ce829703e224ac3e383c706ba1884255834b0bce051412082511292051c197818f039106de30580b312561674482896d0f8e1784310418f806a1e4a0a3c521084e00b41838791081a08544d640b394d61f1c32480910cfe029c4a681d50b3a24ac533815502d229b43058a75088e18940598621088e192433f894d03aa148421381f10a7a05fc4058a6f05d2063c13f84d2816702cc213853d05d206dc23a835d127622fc0a38112816729bc40580b30efd063e1a586dd05c222fc37e41698c161b32048ca67014e24ac53a853d02ce29b43e180910c16179431040918a7a059c53685930e3614f4495816714da1f0c51a8a6d0bca02420aac155014d059e14b857882ab14cc0b3859314e6203449589d30fba063c439876d12da05541c0416794e628c44068943125616742d9818f0cf21db40b340a794ce029c53a853d013205a414b89410fce29b20bbc53d088105a60538a7514e614f422040a794d60ec47348a750a7a299c01381f1072e0e7429084270a0239540bb8a6f04c2101c5fc844f066232ec1bb862d1bae24ac70a80a70f8e167435940a78f8e099c14780a70d0233446c486ed05622a640b4827f008a134c52b8ded0ab2156c3d786a482d3099c2f3892b0132182c533850d03e214f42138521052e16743cc816907da0b0425884a3094a252420082150b590ec653a853d03e20e5c1ce8521084e1404254817714de004c535803714d60e7e4e9859d0f8e1acc1eb439d824a29ca1cbca6d051f1674495823c82ef24ac53a828f14ea14f40f881770b3a24ac11e417794da05dc14b8a66851f1674147853d0e4e0494539428f847a29b20bbc177051d01661ef802900b216f20a9c4290cb6054c52b40f994da03e42da40a586260294468438b94e20e2c2a1850281b729b42f2849b01b509e6536871b04f10e2621684270da226ea143ca730bca29b4290809f050d0e162f385e514da1484109437d8cf21bf40e7865f0b45079e0f381a886f729b432e87530b9d0a7e208829e86f30014068436d94da1484479435d89620f1a1a0c9d7147615d219cca6d0a420c1c0314325808a295a0f6ca6d080e334465d87e1015e1f7c0f643118cb61f5c43f8550800f0ddc00342f98bc22a3a16eca770e3628d429440b192da02c2159c2a905650b6e216864506ba))) (q (ReplayFast.packedGroup 6 0xf6c1ef883904b607041238685079619243d1857b0f8a1ee43a489bf023901de48c806f14e6109c4908a6700060034536841f120e097c12b883301ea0754306867114e218fc05f804b014204ec41c8a6f0efa12a44cf840305b21e4427f83db0a3a1ddc047406f94ce00345368a350c1614cc36583950e56208c2fa847b0396179c0ea800304ae1014450825114de012c51788e480b3000c20c8a668007000c538403d8c16021a001ca6b001a29b403c800d14da1f040018a6f01a6299c22880bd03e2143c03f829700ce01bc5398893084e00345368a35083e00f4340871b06f61dcc0c180590cee100c03b40798e3602d203bc0bd052e01fc2a3830505be0014283405981a607c4537850f00fe0a5c033809108060ebc02c85ea807b29b451a80ad0c1a11f449285e506460d1c01e85630dc20a8a037c00d14da1f04340820e80070034536806f14e6000c38d80770f821a8203bc00d14da1c4c51a871b02d220fa037c00d14ca29b2036c7c704e1013605e837c80631f1c4cb400d801a1a04535400d801a182c0cc85490e4a15ca006ca67001a10cc21a832f09e6079c53881f1009a29cc518892500de1fbc53581d300da0cf42f3849b00f1003614b804d14e6107c04c89410f8e01dc5378031001a074c51889fb083e0fdc39c892914d60374370863d0eae0b8418180ce801b107c3f7800c806301dc537841f052e02644a0804d14e628c400087c713f603641fb892914d6037401881090dc21d5c0e54077809a29cc49280770022044a03bc41f052e07c40698a69013201dc0be806e80ef01dc0bf806e80ef143c0f881c905b201dc11c85048227100c03f850f002e00b40a583370cd60bd440783e311be1492018c925146227ec19b802d114e00c42f088d9061a1bf412d882b089625fc20d410994e628c44fd866512a2069c37e89d30835036653985f90a29013602680d914de1fec1d7802d02121fbc20f8427095a0fb2084c9250c1624a413085d680df107c04c806f0f3103be06181cd0176266206cc60b00061ccc0cc87250745034e10e8a66819f29c450680370d2e144a064c8d911b6063a062c8e11086072a060c1450a75013648c83f7105e0d5c494804d07ee2464417835714e20314399404d8bae000c04c804c8007109c20f83f710661bac53580030962032406083f7018a29c2064c59d0192033c536852103e201bc2698266819f1f1c1a540c98b3a1f3c302834b0cc625b2062ca6b03e202440e9896d0e2629b415f875d05cd000e060841f084e0fdc41986eb14d620c41e3842b091e05fc24e8a71141a02440e9896d0c7e1c4c3248a6d117e1314290880b0006022c15f8540800729ac4198a710122074c4b686490e162c840f8859d0f8e05bc062853b02260514001828701dd03060608a6a818b058c47c844681830fdc4198427083e1bac3e381ef083e109c53886770192299c14b83f7106612b4060842b0e161e244928a0d018a21944318186818b073c17581550fe629b449f880b01a6074401d840511f2031408880ce81a7299c14b8027141a07c40e78155000a1fcc536840d04621f4c0a888bf033627bc19f40cf8b3a18aa064c3f71066107c256842714e219dc060870b124a28340f881170232000c37285910f8e1a5c36e8a67028a0a5c14380ef0ed6188c324860d11f218bc3b683210fd61112060c109095a0fdc41981f1084e107c3c4842b0dfe04ec24b8a67052e009c05688ef01a6299c0568297092e29c450683f7106607c4213841f000200b40b080c909fe096c1aa8359019e0edc06080d90671034e296807306420404081851704c6034c056850909b2036436b40d380ce1e4452f889105be0b640968309025e034c1fe83f9084e08ec1c7851d058a0a82131c35506c9042620f84ad07ee20cc37f8349069e0584533841f084e04220f7c3f7124a21740fe400d801a1e62064c2c506660284056829703e2109c20f802d0c9613fc11d813b06aa0d643bb80c882130a5c247842b0a5a0d4c1978650816327dc058410589620fb2055c9fb124a1784298406f94ce29c40068a6f080609443e5806f057a0b0c5368279146a060a037c3f704de1ce4537840304fe107c0138451017a0a5c221850f00fe02ac30580a114de100c13f82810a1e009c03f81f1052e08b4037841f0886153c50582c104c60d1408240ab94e6109c229892914d62494305828102120c842a3800501c602ac2bf862f0d8e1bf2026ca6f04ce179c03b809114e1003613b827f05021f2c20f81ef14ce0a244a082bf04ce16742f488350bce1acc4188a71141a0244006801503a629ac36b86c50c7e1a7c279864900990a260f78a6d14e202440e9839283df0ccc13f87cb083e0b6c1f885c714e229cc506828914da0afc49283f514621e544b58a6b146229c434b838b05d6073c2ed849b11aa20240f74289941a28d438d82db14010986391872509d104165378109020a0bdc24983e484a300b4144421f83c61cba10ccc6d052508564e487aa83130f3c46f8483101e0ed2043ca6d0312021a053c9db147a029a108ca7714da07a4108850081f7009400e84dc80bf156c6f68217005e32ec057832b0fbe29241c681b114da101c6688d9d14ee2fe42f0820705061bb402f863304ba221c07d420f8ec21a8a0f2c7450e8e232a0e8ca6f11b213520dbc2970565) (q (ReplayFast.packedGroup 6 0x5260a48a7082eb248412f880d02e905261b1814882eb23f42b987f710ae228c0d94169885e07943cd414994ce052470a81751b1229c4539822f031e32ec2038cd1059631b410b80af0fbe14f467d8a49071a29ac6f68e671caa06ec0a7cd9d12b237643d9874b038e053c444801d0f1e07640b441bb8ace334467d82930c6505d6539832c829314f45168d891b3a33ec0c780771492256465d840719a20b2c1c6855b14e614d429b8e1514d607ec6eb8ded18da08940dc81751b3a28b46c4818f197631b411281b90e9601dc524895919a205240c78a2d1b12367403b8a4912b224840f48cbb044a06e40a58db1068a182c0dd88a504ad0526271814882eb069c38388ab02ea062a0fdca6b18da063c65d840719a20b2c29e807719f629241c6822503721ecc5168d891b3a25643a585c10ab6399c70a84fd1bda1c1c45581ef1b66212c27e8cfb031e01dc5248cbb044a06e43d98d9d1cce29cc70a8707115607bc6d9884d0f8e27ec03289768317399c5398a711caa08bc0c541ef8e9626846fa84ed02ea293431d8e550c2a04e20f3cdf507b9078628d861e83bb174419a855b0db1071e6ec8ded077906fe63684d6837329b466885ee82ef31b411284d70d55051e537807f0a1e1df4033411194ae0454511410b924223f2082ca6b18da085c25e85671902135c208853e81ff38546f6855b14ce00cc34c86b90e0e22ac0ba8d9d0e96041470a8ded0ab6299c01986990d7205d453680f3014203fa082ca711caa058a07fca6d03d229c472a8161045e0e841d28025003a0e0c337840d027206e435b40e598da0892071c02f197631b410b80af038e0dda06cc02f197631b410b80af038e001a061c0d3197629bc4988a7314ea05dc64085610a7a266c5358c6d042e12f41bb8a671b1200cc0f880d90a1a02643e38aef022a182c2ad8dd71bda135c0cc84110d3206c408284e501862bbc3e38a671256182c272868114e629d421384b10a3a03fc07180e481ff17cc38e810b022217940f040c3837e179410d80ff11e229b466884ef0186000c0a341bf8f8e1a044988a7314ea109c57784b114ce099c11e860b132e1c74536810b022207a40f041058a7a0414535868f14e224c404c8a670f8e037414b860b064201cc3f78091012a06fc4318869120205143d281fd03ba047a0f0c287097e05140e681dd800a14ea0edc67514e90746154829705c9071e6368224816b216c05a41bb901a148c3c1805b0bce0c4a0d0ca710c1e03dc074880d034229b442d81b310ae228c48141a18376183c0d041bb8bc2099a0d9ca3d152106864d58117101a274c32f85b7034207a416381d314ea299c02580d70c9e26ac090811b101a07441be8a3d1036090c0d9813d0376196417480750456240a0d0c1210236203432f8351086229c44d581d10aa616dc0f48a6b0c9e1bf41b886810f9a06841be85ab0cb2235c0e389bf03ba08ac42681ae838f289c0e387ab138607820e8c65f101a26ac1e980130ec9015e537850f08fe015a0e7c88902c1053e6ec814e831718dc27a81388297146c188874b1bb200246ce40178022005c0a5412f831604bc1874139831604e418e41c180061a9208fc46d14cd01ee03d8a66821f043c53340f982fa047a078c0f101f1069e11f8688834b11e4001827a830f078c39741658006161a099c4270006201a079c1e9000624ca013c0271121035653a818702ca274c2cc80f301d203c430387c70d1a04cc35382e3130a25ec4c980d5034a24ea06ac0d50666115206ac0d51226256a06ac599126203520c3c0f101d225b20b2c59913a61a343e3818701d203c40b287030d9d069634a8a6a83372724194419999760a7a0c5c18b0529009e0138a66831f0874533418b8616000c139418394ee1c94153406f80de29da0bfc003042105f651a8a7682df000c0ed41698006062a0b1c00303490586001824482ab000c1004151800608220a7c00303f5039e00180e68277000c19d413980060c02097c00305f904b61d58a7680fb000c03e411f8c9a29da08ec0030875046600183268227000c2e9410980060ee2081c99f14ed040600186c081c3000c45b40df8d0629da06ec003041503660018500819f1c9453b40bf928629da051c94d14ed023e001845c810f1c8c53b4083842e02bc3ef83c280f3149c14540778aae177c3ef8487015e00bc65d406f8006154c5384065823604843f14003800629d202ccded0ab6286201ec06707dd00363b78a82800700340018a6d0e3628d401e402d823e0f7a001c00d14da1c6c0168a7100b2299c001800d14da00b40378a73084e107c49088fd095e20cc385815d0256012c538848f00ee1014287807f05b2098c12a83e30726074c0c4405994de0e4c07a88f4805b299c02c807f00590166006860f14da29bc1c98a70805b000c0378a73083e016401683af04d6113202cc07700b2299c03c80a100c901e6287800d0c1a10145338a6d08de1e4c020807914e10196533806f14e601dc307800301fa021c0818101095e109c20f808f01c2147416684e1029e07d40f980df073629cc257813908c221040418064811f299c0378a7300ee183c001802f0a1e021c2028427001a29b438d821b14e20e4c1ef80a305be04e442081b705a5021e202800d14da09541c98a7080f329ac307840512321c6c51a83930c7e) (ReplayFast.packedGroup 6 0x128438884270a42030c3bd80b8821f29d420c80d319760412042c0b514ce012453a87c7052e29bc03f8403021e046c5368011810a004208dc59d124a1794235410f81a629d429e8bf90d9a038e6368207197629b4668840702ce1bb4192404994d60124340856701a633ec4928a7514e232ec63687d90372172c1b184d7084e148464081b502d101263e38cfb14ea299c05a892514da333c2f28a6b01c632042ce84e5021e056c384832100e60122087c7190e2e0bca024ca7514e20d8c0ed83c3009102d6492810f0d9a299c05688fd106a20c405a8a6a821f034c65d810d03721f62086c09919f5041e5388e791cf61e2c231811f020e043408740dd823603720d0ca6b0afe126405e83a8833702ac70a8e551112062c08488aa8323109c0c5418d84a629a2073c61f050a1c1a008c1a90022039a0c4c5bf03cd05de526863b0d6204e2090c0d3080e32ec54c86ed097a085c63640f7824204dc36940e981d203dc30784ea826f218c43688fc8243219443788fc81e328f402d8a6c81cb26444c788ca81c731b41128a6b09ae038c2ae86330ace2842071ccbb02ed0376090864f06f902560d88a4902a902365368a3d06a203c4046831504d9023634087c713f61512024c43314e60124257831f14da00040d98a6a8093203c04a80dd0a4e159200ac015001229aa00aca6b14e2005404880010092014c53681b280930cdc2198671069236c46ce835b1b1200cc2fd808d01ba29c400a809119f60bd46eb8e5505e2156c70a80e31492256432d81371112062467d80e3149238542ad802f197614846f680e514da333c0b0817b009106260c588ab1bda1c1a0bfc07f080607d40f982e903d229b4561804b145e0b6417a818907c5031e0f48a6d03e21df401a8a6f00fe100c0f580c702b70aa42e68a6a825b143c20741098ab6180a07fc429026d03d66f681dc81e7269c50a88db144e06340ef40ab8ab604da03bc2c50a721474150406f8c1a1e4a032c8ef0c4e221202fc60b08fd016e5388a75031e07a42038a6700de019470a8cbb1b3a19cc02f8cfb0ab61cb40558d8903aa0f246688077062e0b2c52482c700960e344ac805b0a4223cc0a1880b01f637b40ec8dd703ba1ffc0b0405b831e32ec203806f0ce602ac1e48cd1059601dc53a805f19f629241c680650e5a0c5c6c4855b0d0e08bc5338e151b3a399c0a480a703fe37b44fd805b1bae0b540d8815503b102ae41f823680b7203449081e914ce006c01181d7049e022421f88df08f6148c1ea8a271472018c02d82410f9605143e689d3094a1f4411a812102ae290442681ae814f012c06b800e80df01bc53a892b031e32ec07a8557015e0cac07b8a371b12299c307825703a6019470a8d9d014e1f7c0558cfb14920e344ac8e5503b21d2c6f689fb114e156c0d085c512ee10840e740ab812229c2053c1b308321282032c92b00ca03d412f8911014e182c49588a7101a133c0d085e111b20bac05585930e021ef40cd87e881b31a04133815b0bad029e27e883100ca03d4417812c80cb13f441786c50c161a1c12b84cf101a182c49589d30f8e1674018866506ea1b7c0328655144e055a02fc05f14da02440e986730d8a0f24535405f8122074c5338673032217e40e5831680ab06c44448150801f29ac539880d14ce24840c88a710ce6003c21783d50e56079405388d711b61a1c3d189cf0429003e0c781e914ce248448e8d891b3a064467d8077149225640018cbb18da01545338921123a362403b855b1bda03cc70a8225001d01561f6817901ca04040dc8dd7062203fa007c4b51b3a064467d8a4912b2063c65d840719a20b2c1c68e55014207a40dc86ed0e961ae4444818b11561c1c28d825d110e01546eb829d14d1000e5338921123a36240c88cfb1c2a36740ea8a6b027a003c0b980d901c629c45248959090a0fb425884b50732029c5388a73045e19cc7338e5518da156c6f68a67014207a4079819119f624842038d9d19a2000c14185230bce15ac0fb8219110e18cc12c814b00bd029e0538a7280bf222438388ab0315000e084817f1bae07e4001805e832314f40b3416b9b3a14f45168d89031e07643a58053190231b426b856719f632ec2ab80af090e0ddc5248959000e2b7c29b8535029205ac2ad8e5514e214840f48e15032214f40dd419191e6080c260850b035a06442e18511115639a44448639045e0e0c02c812e832336743a58e5514e2142c0d685c1115622244b7863b027217f40c88a470e76007428881bc80a72b7c29e814914d6299c0a1852103d214dc29a816b058e014c3408a2d1b12156c490818f1976155c0578a671caa33ec70a88350c160e143e3859d03661ff427284bf00ee09d40ec87d9098237b452480eb000e1ae4190888900fe375c0b041758ce60f2441f8174836b203c40688f682d724845338a71106a13f430587391062095c488890b14d607ec257814303fa004c267855504ce1f1c2ce820d0bae0e1406281b502d601d426241fd895e01720dec63900b106b66f6870680bb050c305852103d2099c0188617070a0a1c1a281bd035a00ec02e41fb9062182c49082670f8e167434085db0d42031434e816d144a1eec29d89d710b2212c1b783190c010766636822514d633ec0c78cbb037206ee41a81b2825f39541b985fd025d06ce27e88310169)))) (q (q (ReplayFast.packedGroup 6 0x143c53a8011009629c408980e106c607fc536401594ce001c0698a7504de00440bf80170042100c069850f14ea004420c868109e205c4536801501d2068c0324021825a143c08c840300fe24843408a710a96010401d81cd000a0bdc1f188df016e01e424e86fd0341005e0698a7514ce001c008817f080601fc004804b14e20eb41d782d901ae005c53a801114ce012c16c83af01ae001c20c80090d0200841548a750022299c02582d9075a001c0bf840308321a0453881d701fa006c0bd836311021bf409f86af00dd00860018a6d1102182a00bc0170036017c010401781a6143c114806114ea048c1e2826f14e2000c5368363095e01cc01584db02ea0e42001c16b0005001e53a801114ce106467d826f009636240198ded0002034c65d8e1514de376400b877d18da085c05780070abe0ccc25b805100ae333c01683f30fb60a34524842900ee1c1c45582d1032200f41d782ff00bd00f65338a6f0806034c03f850f14ea0044025877d002e01a4021837f0492023c0b9829d07ce14dc027402d94ce29bc069801714ea0044025877d000e0ccc25b805100ae29b4201807f0a1e1064340802d14ea00445338a6f002e012c3be8007066612dc028805714da1f04201807f0a1e1a045388435024605cc0c980750916248401e804100760d640d081cd04aa0f6435a86bf0d7a001426d80bb024e088c2ee80a4807b100c03f854b0c160572016c0a905b200b41bf803d0c16220202bc40300fe143c53a80110d02012c53882c703fe035c13581c90cf601d409e80bd03861ba40d0857d008206aa003c05714ce1a043fe800104de36246ce874b01a632ec5338a750022012c6368217015e106467d8225000e0ddc524858b1bb210a40408e1514de37b407388ab05a2100c03f81470a96130401d82af02c1015e53380fd07e6075c49080d3197609bc53a8011009631b410b80af14de100c3be8dd908321a0467d8ded000236245388e15044a0ddc0038a49036210a438388ab05a2015c154807d0f8222043d1861100de216c020880509320ed435f86bd033e1bf203eca6d0d5214840c540579c2a0fcc6f6800104de36246ec8a750022299c20c8cfb01a632ec0258c6d042e02bc1128377149210a438388ab14de1df400b8a690c16168402b812b0315008603983628037008c010801b14da0b1c0ff89e709b900460088a6680ef1a642c580f480ab29bc6eb8429021100966f680e6802309bc0088a6f01a6005c6ec860b1b1200cc65d85610002385405a80251bda015403b808d00ee0154008860b0b3a29bc201807f002e1f1c4928a7514e217941b184e5084e032c53586810922033403e408d94da1f7c0ff8a4903921a642148035077a39544448a6b0c161f1c53a8a711c2a1a0421e8491023a29cc295818b0d2e10544554077802229bc02a8a6b0d0207542ce840300fe182c3e3892502161ff44b685e108d50156008860b004a37b453780b50b3a09bc069850f002e37643e38d89006632ec2b080011c2a03b407580a914d631b410b84bd06ee292434c8429077a01540088017015229ac0ea80990c16024c2b9405594da04a44108a73098619b438388ab05a2062a012c01703e602a406340119bda00943e38a6b00ee167404680110ab6182c49280d319761584538848706ee01542f284e5037602b4048819d063501561378d890066000453a8a711c2a29b466881e9023a04846eb8e550d320152012c00104de362403b8d9d0e9629ac340808d1cd200442ad860b0f8e29d40698cbb0ac214f40e284870ffa06740dd8cfb06ee001c5368cd106da292420385210b1637b42e280b3000209bc6c4874b14e2034c65d8e15003e008c0128a470a36138c2cb813a81670b7c08f80ed0c3a05aa03bca6b0d0229d430587c7124a01dc38488fd0c1603dc09b885d02da246c49b83a305d61e0203bc0d3197632042b080110fb20ddc53a826f14d6159c0468e69084e156c0508d890066000470a8c6d01860a5c05680771bda02e4202810709ae0664059823b034a39546eb81c0818729ac0618cfb190200445358c6d09ae395470a800101a632ec2b087d906ee29241378d890ab600cc34c81e914ea04746eb80ff111206ec000826f1b12034c65d856100221f641bb8a4903d229d408e8dd7085229ac2b3808d1cd2385410181090cfa22ac02c8176818706ec53640b98c162494481408d8c1602342f084f8811b29ac008892513f603941df88d907ad0046305892514e6004453588131206242c3e386810d2e10c44928a7113f60324189861b05c603cc0ab404983d607a4356401194d629d4539826f1b1200cc000808d0022375c02484290d32066a046ca6d026a023205accfb14ea14f4538801114da0d8c0b283ad075e02443f7833307e10216538869b057604ba040c5c1038d01ce53a8427089a04ac0bc81008093034c65d8a750a7a059c6408561022a29ac6368217097a0ddc26b81988003182c53a80d314ce012429e80c3010a02d4533804918da085c14b8a7514d61a0406987c7124a29c465d8419190212f405c8a6d199e179437680e3084e167427b893909ca0c84040807309ae0d7c0488111066612b42bb874d0a5a14ec134814d0002198c431840a81c702e4536836314e1030e5fc86cd01c502e65338049010a29d4008841914d61a04538810f06c6) (q (ReplayFast.packedGroup 6 0x29c4015804b14e200f4533800914de100c03f8015009a050c00b82130072179c01d854b04cd0026533801514ea01342578a710036050c016842d0892203c0248cd11cd200f4004819d1caa367400b802f080e32ec6f6855b032e087c6c48a6b18da00cc3618217042600e402380af0bce0b5c00e87df069a17ec46e869b044a0a4c0148a99021a25640dc868902961d2c01282ad0c6e04e42fe896f1c2a22aa014c3b704cd005602682b514e10026535860b0d86005c00a8a6714ea0024537840300fe00a200ac40d030e005401e8a70809b29cc01b8a708053299c3e3868103a21d640144017802e29d4257814314e200dc53382b5013e001c2168403005a29ba00bca73006e29c2003ca67013e0064216802d000e12a400b83d9017602742c7404b8d8629aa000c0010305012600082dc808b00040be404380021c32020c001090100f600085288073000407c403780020ada016c001098d00ae00084c8804f00040a04021800201c200dc0010a5d005e0008102802b000406f40138002033a008c001017d003e00080a2801b00044574007800213ea001c087000329ac069860b0006003c3668a6d03d224940088013001a29cc2ce8521097e39a41378d89000221fc533803319762fe43f080af0fbe101c668844f0dda2a6403b8c810ab637b453a8a711c2a159c00a8013002229d429e8006802b04746368e551bae0154444842911562fa40b1816f04fa1c840c240139b3a004453a800914d5003e3058011000629d40098a670142003c009801114ea0024535400f8d9a099c53685e703d2003c21384af070e0b2402e805b14d5003e001801104ce17842ed87c70c161b34536892514ea29cc0a4800f1516274c406896d06ea1994132401394d61f1c53380130c16000c366401384de006c00b8dd701a600442ad8ded1976000c5fc87e1015e0cac6c4844f06ee0ac434c80010b16069c70a874b002a157c0f088ab05a229d453680130266062a009c00317f2034c65d8cd10036005c6eb801514da07a4022840700fe00442ad8ded0fc202bc195826f1b12113c1bb82b10d3200042c581a71c2a1d2c2af81e111560b44287860b124a29c467d89650a2206240bb8e671cd2004c4818021082e00da010c68110261f1c3fe89fb044e1a5c026822c802b000c305801114ea00543668a7314da04cc003401b81a6000c5fc829a802f395400080110ab609bc6c480d31976000c5fc87e1015e0cac227837705621a6407f8e150852042445582d10e9637b45388017000200442ad826f1b12034c65d800317f21f84057832b089e0ddc158869901fe3854214810911560b44538822f13f60e0c09c85fd06e601644d0870f12ed005e73481510abe07ba00ac2f9016100463058a6f0006249453a8a71002201243e38431002e29ac00180110092299c537892501a600542f28221062a19a451e885b01b608cc0e8818c802b0054137855f000600440248a6f14ce36240198dd91bda2fe400080d31c2a31b40f6842900ee006c53386810f8e00440248a7114de034c03f850f022e0374534802705521e7a00dc01b0d021ff4533401b825a19b472a8707111222ac0c54017951604942fc859d0d9a274c40685f30e3a20bc2aa8039018a29b443983750cf21a443328a6b0eca15341118a27023a222c481819509210056008804914ce29bc53880d314d61a043fe8a69002a045c06e4015800609bc5338a6f01a629d40088049002a29b408e87fb08fe29ac09986810ffa04b400b85db17d23624000855f006632ec5fc87e1015e1f641bb840719a21bb454c80771c2a39544448dd90852159c6368cfb1bda1c8433682990e0e080c455867d1bea13b404240178f8e2a3a00aca710026000c3e38049124a29d406985e504420c543348a3d10b6036c3b1813304a6056c2594011802207ac0f881e9030229b2008c00300221b345364011802a299c53780d314ea29cc213801104de100c03f80a10a1e14843fd811d08fe14dc53586810ffa29a40968473049603bc00f803b00f618c200ac00314ce29bc0698a7514e61f1c734826f1b1200cc6f68cbb17f21f840578925000229c470a8d9d0b3a1b3438e8a6d0fbe07a429087fb0266047425f847f19f6130472a869b149217ec0a74011924a20cc47e400d8006182c3e3826f14e2167438e8673062e035401c81ca800f000c305892514e223f44818835121624440fd400394d629d40088a67083206ec0018dd714ea00445338419000e00244908d9d0ab633ec1378d89006637b40008a7101a632ec70a8a6d03d20b1c006842706da08140a1852118da179c04480fb036a085c46588d10bf602bc46e81b10fbe1a6c524815501e239a2006c01114da0b1c06981e90006375c53a8a670832001c0048d9d0ab633ec1378d89006637b40008a71197638545398e67029208bc053800f01160e2412683a718da17ec0418094800729d40088a670832001c490868114e2034c03f840302fe005441989071216244445280030f820d8c1ea8427095e203c402880d11fa20fc18f802b0dea1ca41a086110c9229a42a383b302b21dd4006400394ea004453380070012005419b817f009629b400d81ff01ae000c174401594ea299c003801102fe10640048681002e0054010802b00a629b2015c921110206dc308871710b6097c402806a8043) (ReplayFast.packedGroup 4 0x29c400a801d14d61a042c68c6d002e085c05684bd0dda2a6415c85bb006e100c5398e69012e007c4908568803f36240688429003e071c52382af1c2a010c4558ded0e0d0076535800794ce0024133803102be100c49587c70022000c0038a70802b299c30580090022000c53880291bb2063c3058cbb0ac21f7c66884070016000c53884670dda2a6415c85ed0b760c440e3802f14ce100c0c7807f00061f1c167854b1256101c65d85610fbe334423386ed153217b41888e5514e200dc7348e150ad222246c4801514ce3854455896f0076137c5358139003a1a82017c03714e500a613380310f8e24ac201815f14d6001e34086a101320c1438a8005073e01b429d8a730962051415a8006802b19f42c24011831e29c400180150c1600443e3401594de006c016802714e6003c41f8028802329c4001803d008a29b400a801114e600a65388003007a011453685271256167425f8186802b299c167807f092a019c00a8a6a804b32ec0048104803b17f404b8a468033299c359800914ea00141cf86fd14e60f4400c809b013e0d8401a88b88027007453340038026000c1d1401d8e2a047a00bca6b0ace32ec67d81bf040500560f581e30d4100260048a6d005629c2004c0090026000c305881c8013182c533800905520a5c2b64009843e))) (q (ReplayFast.packedGroup 3 0x1bb454c82b9005a003c00d8e6914e6009c0068dd71caa29ac01284e30d0216ec2c68e15146e36242c581530156222400280ad012e00fc0208109115500160018a6b0d02175a000c0310f8e04c400082cf14d600242ce87c703a6004434080d90132004c00280c10031001e533860b000629c4003818f0049001e00a80210812001c5338a71000600f4293807f14d61a042c68a590a9600ec00b85e708ae22d412b40178426051400b8a6714d601fc0118a6700121a0400880030f8e00042eb853b015a0de200bc063030d001e0038a6a802b299c6ec818f00fe182c0048c81197615843ef8cd1080e002c00880031caa) (q (ReplayFast.packedGroup 1 0xac536400194e200ac48c8a67000629c4305800714de008401e8527033a0004533860b000e29bc004818f1976002c2b087df080e33440018a7108ce) (ReplayFast.packedGroup 0 0xa710002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400040008848000080080009000000000000010044020000020100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400040008848000080080009000000000000010044020000020100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400040008848000080080009000000000000010044020000020100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 77, 86, 90, 100, 156, 159, 175, 187, 207, 210, 215, 219, 234, 250] 0x400040008848000080080009000000000000010044020000020100000000000 hsat ?_ (by rfl)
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
    exact (j14.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j15.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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

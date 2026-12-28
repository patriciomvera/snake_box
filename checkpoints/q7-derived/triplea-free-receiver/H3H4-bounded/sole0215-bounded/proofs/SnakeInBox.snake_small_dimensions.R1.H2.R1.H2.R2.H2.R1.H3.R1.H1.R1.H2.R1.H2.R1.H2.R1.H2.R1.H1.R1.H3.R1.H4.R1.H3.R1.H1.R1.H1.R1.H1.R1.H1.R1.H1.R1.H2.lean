import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1822fc5d83f)) (.fork (leaf 0xd219431845) (leaf 0xc758730c))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13e2644b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235469895)) (.fork (leaf 0x1fa1f43d85d) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x1322240c809)) (.fork (leaf 0x15229c43827) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xe21bc34851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x13623c4688b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x119802)) (.fork (leaf 0x16e2d459833) (leaf 0x158900)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19a32462885)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x17627c4e89b) (leaf 0x126e4648a)))) (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1f636c6989b)) (.fork (leaf 0x3043085109211421842083) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1ee1e43b867) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x10ca17) (leaf 0x42004)) (.fork (leaf 0x1141a1) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a626c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xbb56f238)) (leaf 0x17e2dc53837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [96, 93, 31] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 83 [84, 67, 19] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 63 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 65 [66, 67, 69, 73, 81, 97] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 59 [60, 51, 123] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 1 (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 3 2 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x1822fc58841)) (.fork (leaf 0xe21a433849) (leaf 0xce595242))) (.fork (.fork (leaf 0x820c416811) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b22844c897) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfe1dc3783f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3346588d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1422744c891) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x20238450861)) (.fork (leaf 0x13a2344280d) (leaf 0x133836))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xb5d642c6)) (leaf 0x1ea2d452895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ce32463847)) (.fork (leaf 0xe21bc3582f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3746685d)) (.fork (leaf 0x3185309611021c41006) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x16a2944a885)) (.fork (leaf 0x15e2ac5388f) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e234466851)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x7a0b415825) (leaf 0x1de3ac718ab)) (.fork (leaf 0x16a2644a885) (leaf 0x115623444))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xc0d7a2f2)) (leaf 0x1f62fc5d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 1 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 30] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x17e2ec5b83f)) (.fork (leaf 0xee1a433863) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x16e25c49887) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1b235c69897)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x3a06c0a813)) (.fork (leaf 0x1d22a4538a5) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0xe21a428831) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x2023fc778bf)) (.fork (leaf 0x1be2844f88f) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x1c2374688a1)) (.fork (leaf 0x15a2744688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb355f2bc)) (.fork (leaf 0x1762cc51893) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1181c5)) (.fork (leaf 0xfa1c43682d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x13a26c4581b) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xc214426811) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2944682d) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1a233c668c9)) (.fork (leaf 0x10c177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x43)) (.fork (leaf 0x1c62cc51883) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x16a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xbdd742e6)) (leaf 0x3d85f0b816e2c853096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 75 [73, 67, 91] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(up h 112 [110, 104, 80] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(bitC h 33 1 5 (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 3 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xf61b435863) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1b22844c819) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x7606c0980b) (leaf 0x1ba36c698cb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1762bc5582b) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1da3346284d)) (.fork (leaf 0x108175) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023fc7e8e1)) (.fork (leaf 0x1822844c891) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1da394718c5)) (.fork (leaf 0x15e23c4380f) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb85692d0)) (leaf 0x17e2dc598a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0x1a232463889)) (.fork (leaf 0x1de1fc3886f) (leaf 0x12581a))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744a88d) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c237c6b89f)) (.fork (leaf 0x15222442809) (leaf 0x1318b2))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1ae35469853)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x18a15422805) (leaf 0x10a20c02803)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13783e))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0xc3d8023c)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 5, 29] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [127, 126, 112] (by decide))⟩,⟨(up h 80 [76, 72, 96] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 2 3 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5b83f)) (.fork (leaf 0xea19431825) (leaf 0x120890))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1fa1f43a83d) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19214424809) (leaf 0x13e23c0f80f)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1d633c668cb)) (.fork (leaf 0x1e21c436869) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1c237c68861)) (.fork (leaf 0x15626c4788b) (leaf 0x132834))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xb155b2b4)) (.fork (leaf 0x16a2cc51893) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x19231442845)) (.fork (leaf 0xda1ac2682d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d893) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x3105209411822042804) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xe21b42884d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1be33c6388f)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5a034)) (.fork (leaf 0x1c62cc538a3) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1a62cc4d893) (leaf 0x13583a))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xbc571238)) (leaf 0x3d85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [96, 91, 31] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 3 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0x202304588a1)) (.fork (leaf 0xf21a432849) (leaf 0x122894))) (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b22844c895) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1b235464899)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xc21741081d)) (.fork (leaf 0x1762b4558a3) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3446688d)) (.fork (leaf 0x1ea1f43c875) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1d639c71863)) (.fork (leaf 0x11318d) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x11b886)) (leaf 0x3d05e0b816a2c84a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b2324638c5)) (.fork (leaf 0xe21bc3382f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1422744d81d) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0x15226444885) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1422744c895)) (.fork (leaf 0x1622bc568a9) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1e234464851)) (.fork (leaf 0xfa1ec3583b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x15229442825) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1aa2744a885) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xc1d7c23c)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 24 [22, 56, 88] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [99, 98, 108] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [84, 66, 18] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 5 1 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1101bf)) (.fork (leaf 0xee19c31847) (leaf 0x121892))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1131ef)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13a2540e815)) (.fork (leaf 0x1d22c4548a5) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1fe3ec7787f)) (.fork (leaf 0x1822844f89d) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x2023846c861)) (.fork (leaf 0x15a2744888d) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb4561234)) (leaf 0x1161b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1ce35c648c7)) (.fork (leaf 0xda1942682d) (leaf 0x124898))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x14e23c43883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xe214424811) (leaf 0x15229444885)) (.fork (leaf 0x1622bc5588f) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1a233464891)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x73)) (.fork (leaf 0x16a2b4528a3) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13a2644a885) (leaf 0x114621440))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xbed7623a)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(bitC h 30 1 1 (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 127 [125, 119, 63] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 1 2 (by decide))⟩,(bitC h 24 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x10b133) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x125e44486)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1e43b837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023f4788e1)) (.fork (leaf 0x1c230450821) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1d239c718c7)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x10615d) (leaf 0xba56d2d8)) (leaf 0x16e2cc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1d234464849)) (.fork (leaf 0x10716f) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x1422744681d) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x2023fc708df)) (.fork (leaf 0x1822c454831) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ae34c49853)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x16e2a453887) (leaf 0x153ea053e)))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x16e2644b893) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xc4d82302)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 2 (by decide)),(prev h 2 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 100 [104, 116, 36] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1822fc5b89f)) (.fork (leaf 0xea1b432863) (leaf 0xc8589310))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b45686d)) (.fork (leaf 0x1ae2644b887) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x12c828))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16e29c51827) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xe21bc28831) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1c237c6e8a1)) (.fork (leaf 0x13623c45883) (leaf 0x107607262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb0559232)) (.fork (leaf 0x1762d459893) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21b43582d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x13e2744d81b) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3846e8db)) (.fork (leaf 0x113183) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xc214427849) (leaf 0x19a32c2684b)) (.fork (leaf 0x15a2ac5288d) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1de3446788f)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x4e01c)) (.fork (leaf 0x1c62cc528a3) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1a62cc4b893) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xbbd70238)) (leaf 0x16e29c4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 0 1 3 (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 3 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1822fc50841)) (.fork (leaf 0xf21c434865) (leaf 0xcf597242))) (.fork (.fork (leaf 0x1621041882d) (leaf 0x1e23b458871)) (.fork (leaf 0x1b22644b819) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0x1b235c64899)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x17626c1d81b)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3446688d)) (.fork (leaf 0xfa1e43a865) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c22844e899) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ce39471863)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xb6d662ca)) (leaf 0x3d05e0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xfe1c437867) (leaf 0xd8daa248))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744d88d) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x15226444887) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1d232454889)) (.fork (leaf 0x17e2bc5388f) (leaf 0x181efc5f6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1c234464891)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0xca12422805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x11e80c)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(cycle h [13, 29, 77, 93] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 1 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0xde19c31847) (leaf 0xcbd90240))) (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x16e27c4b817) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x420740c815)) (.fork (leaf 0x1d22c4548a7) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1d63346584b)) (.fork (leaf 0x1e21c434831) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237450861)) (.fork (leaf 0x19a2b44688b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x11a884)) (leaf 0x10f1b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ce33c648c7)) (.fork (leaf 0x1da1c43684d) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1762744d81b) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746689d)) (.fork (leaf 0x18e23c44887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1d638c35863)) (.fork (leaf 0x1da2b44682d) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1c2344668c9)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x64048)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1e23a4648a9)) (.fork (leaf 0x16a2744a893) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x10aa13) (leaf 0x11d88a)) (leaf 0x17e2ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 56 [52, 24, 120] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 1 1 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 54 [56, 38, 118] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782e050040)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x820f41882d)) (.fork (leaf 0x1762ac5182b) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da3344684d)) (.fork (leaf 0xfe1e43b867) (leaf 0x128820))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023fc788c1)) (.fork (leaf 0x1822844c821) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422444788d) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2b83703e05d0b41502601c) (leaf 0xb956b2d4)) (leaf 0x17e2dc59837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d2364648c5)) (.fork (leaf 0x1de1c43782f) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x2023f47687d)) (.fork (leaf 0x1422744a81d) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x19226448889) (leaf 0x105603262))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1a2334648c5)) (.fork (leaf 0x1822c454891) (leaf 0x188f0a612))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1aa34c49853)) (.fork (leaf 0x10117b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x9211404805)) (.fork (leaf 0x16e2bc548a7) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13e2644b893) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xc458123c)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [22, 24, 30, 32] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 46 [45, 42, 38, 62, 14, 110] (by decide)),(prev h 2 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 118, 62] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe3045f89f)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae2644b817) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1b235c698c7)) (.fork (leaf 0x1fa1f43683d) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x19e23c2780f)) (.fork (leaf 0x1622a4538a5) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d636c668cb)) (.fork (leaf 0x1e21c436851) (leaf 0x12689c))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x14227c4d88f) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c50861)) (.fork (leaf 0x13a23445885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb255d2b8)) (.fork (leaf 0x1762dc598a3) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xe21b43282d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1762744d88b) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3746d89d)) (.fork (leaf 0x3105209411021441004) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622b44682d) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1de37c6788f)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x18210418821) (leaf 0x5d03a)) (.fork (leaf 0x1c62cc558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xbcd722e2)) (leaf 0x3d85f0b816e2c853036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [96, 79, 127] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 23 [24, 21, 7] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 62 [54, 30, 126] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 56 [54, 40, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 80, 48] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 3 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x20230458841)) (.fork (leaf 0x1d21e438869) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1fa3d45a875)) (.fork (leaf 0x13225444819) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3b03e0700d91ac3504c058)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1c228430821)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ba3346284d)) (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1d638c51863)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb7d68236)) (leaf 0x2f05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x19231c62889)) (.fork (leaf 0xfe1c43784f) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x1ba2744d895) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13222442809) (leaf 0x103e00260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1822c4568a9) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x3a03c0700d119c33048050)) (.fork (leaf 0xfe1ec3583b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1201c02803)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xc2d7e23c)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 108 [107, 106, 112, 124, 76, 44] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [16, 48, 80, 112] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 5 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xcd593242))) (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc76871)) (.fork (leaf 0x13225c4a889) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee35c69897)) (.fork (leaf 0xfe1ec3783f) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x16e25c1b817)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1822844f899) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x20238468861)) (.fork (leaf 0x15a27446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xb4d622c2)) (leaf 0x1ea2d4598a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ae32463847)) (.fork (leaf 0xfe1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x7a0ec1581b) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fa3746a89d)) (.fork (leaf 0x18e25c47887) (leaf 0x1005f925e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x13a25446885)) (.fork (leaf 0x17e2c45788f) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e2384688cd)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0xca13424845) (leaf 0x7c078)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1aa2744c895) (leaf 0x114e22442))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbfd7823a)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 1 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 13] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 4 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x112a23)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x126645488)))) (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1f636c698cb)) (.fork (leaf 0x12621441803) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1131ab) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf21dc33857) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0x10613f) (leaf 0x2023f4708c1)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x11c888)) (leaf 0x16e2cc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc36869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x1ba2744681d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x19226444809) (leaf 0x106605262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x2023fc788ef)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18c711620))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1ec3a83d) (leaf 0xf15db256))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x9a11406805)) (.fork (leaf 0x16e2a453827) (leaf 0x1546a1540)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xc6585308)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 62 [61, 58, 30] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 6 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1822fc5b8af)) (.fork (leaf 0xd219431825) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b46686d)) (.fork (leaf 0x16e2644b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1fa1f43d83d) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ce2a453827) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x360680c918c31044048)) (.fork (leaf 0xe21bc34831) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x116a2b)) (.fork (leaf 0x19623c4688b) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x119882)) (.fork (leaf 0x1762d4598a3) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x19a32462845)) (.fork (leaf 0xe21b43584d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x110a1f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe21a428849)) (.fork (leaf 0x1622b45582d) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1be3446788f)) (.fork (leaf 0xf21dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x820fc1e821) (leaf 0x4c018)) (.fork (leaf 0x1c629c528a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee39c718c7)) (.fork (leaf 0x1a625c49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xbb56f2dc)) (leaf 0x17e2dc4b837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [96, 91, 87] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(conC h 7 (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 16] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 3 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x2023045f8a1)) (.fork (leaf 0xf21a433849) (leaf 0xced96242))) (.fork (.fork (leaf 0xe21041882d) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1422644b819) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646b899)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a32c4684d)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1822844e899) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x19a2b446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xb65652c8)) (leaf 0x3d05e0b816a2904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0x1de1c43786b) (leaf 0xd85a9350))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x2023f47d87d)) (.fork (leaf 0x1422744d895) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3744e85d)) (.fork (leaf 0x13222443885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1b23244c889)) (.fork (leaf 0x17e2bc5588f) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16a2a452885) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13225442815) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xc157b2f4)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 24 [22, 32, 56] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 1 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 126 [125, 128, 62] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0xee1bc33863) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x16e25c49817) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1a624c29813)) (.fork (leaf 0x1622a453889) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0x1e21c434851) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc6f87f)) (.fork (leaf 0x17e27c4d88f) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237468861)) (.fork (leaf 0x19a2744688b) (leaf 0x10960b414))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11a804)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1ae33c648c7)) (.fork (leaf 0xe21b42682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x12e23c44887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x1ce38c33863)) (.fork (leaf 0x1da2b45282d) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c2344678c9)) (.fork (leaf 0xf21dc3a869) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xc3)) (.fork (leaf 0x15a2a4528a3) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1d2394648a9)) (.fork (leaf 0x13a25449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11d80a)) (leaf 0x17e2ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xda1ac3182b) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1762ac5188b) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x19a3144684d)) (.fork (leaf 0x10a175) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c230450899) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1da394718a5)) (.fork (leaf 0x19e23c4380f) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb8d6a2d2)) (leaf 0x17e2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1d2344648c5)) (.fork (leaf 0x1de1c43784f) (leaf 0x12589a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x2023f47a87d)) (.fork (leaf 0x1ba2844e895) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1c237c6b85f)) (.fork (leaf 0x15226448889) (leaf 0x104e02262))) (.fork (.fork (leaf 0xea15429815) (leaf 0x2023fc608bf)) (.fork (leaf 0x1e2304588ad) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1b635469853)) (.fork (leaf 0x2f43e83e07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x3205404805)) (.fork (leaf 0x15229c51827) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x1da3ac668ad)) (.fork (leaf 0x114195) (leaf 0x1378be))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0xc3d802fe)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 57 0 4 (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 71 [67, 103, 7] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 2 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 126 [128, 122, 62] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 61 [62, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 5 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3045f8af)) (.fork (leaf 0xca18c22825) (leaf 0xc958b240))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x16e2644b817) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1fa1f43685d) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1131a7) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b428831) (leaf 0x12681c))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x2023846f861)) (.fork (leaf 0x1962ac4788b) (leaf 0x108609264))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xb1d5c2b6)) (.fork (leaf 0x16a2cc49833) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21b43284d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x13a26c4981b) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3105209411821441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1da2c45688d) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1de33c6388f)) (.fork (leaf 0x105177) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x5b036)) (.fork (leaf 0x1c629c51883) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1a62cc49883) (leaf 0x1358ba))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xbc5712e0)) (leaf 0x3d85f0b816e2c84b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [96, 87, 127] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 56 [54, 40, 24] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 112 [111, 128, 48] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 89 [90, 73, 25] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 103 [99, 119, 71] (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 3 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x1822c450841)) (.fork (leaf 0xf21c434849) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1621c420831) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1422644a819) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1c236464899)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1422741081d)) (.fork (leaf 0x1762b45588b) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0x1da3446684d)) (.fork (leaf 0xf21d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c23045089d) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ce38c51863)) (.fork (leaf 0x11718d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xb7567236)) (leaf 0x3d05e0b816a2c852034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d2324638c5)) (.fork (leaf 0x1de1c437867) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1fa3ec7687d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x19226444885) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xba15429845) (leaf 0x1622b4548a5)) (.fork (leaf 0x1822c4578a9) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e238468851)) (.fork (leaf 0xfe1ec3585b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xca13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x16a2b452885) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x13a25442815) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xc257d23c)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 24 [32, 56, 88] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 2 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 100 [99, 98, 116] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 126 [125, 118, 62] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 5 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x118a2f)) (.fork (leaf 0xee19c31827) (leaf 0xccd92242))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x114a27)) (.fork (leaf 0x1422644b895) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x13225c0c817)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da344668cb)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c22844f89d) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c236450861)) (.fork (leaf 0x19a2744888d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb45612c0)) (leaf 0x16a2cc52895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1ae32463887)) (.fork (leaf 0xfa1b42682d) (leaf 0xd75a7248))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1141fb)) (.fork (leaf 0x17626c4981b) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x14e25c47887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xe218428811) (leaf 0x19231444885)) (.fork (leaf 0x1622bc5388f) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1a233464851)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf3)) (.fork (leaf 0x16a29451885) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x1f63b4758e3)) (.fork (leaf 0x16a2744c895) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xbf57723a)) (leaf 0x1f62fc5d8ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(conC h 11 (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [108, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(bitC h 60 1 3 (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1101f7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1be36c6989b)) (.fork (leaf 0x11621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x820fc1e83b)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023f4788c1)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1d239c718a7)) (.fork (leaf 0x1a625c4a893) (leaf 0x1348b8))) (.fork (.fork (leaf 0x10915d) (leaf 0x11c808)) (leaf 0x1ee2dc59897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0x108a0f) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fa3d47687d)) (.fork (leaf 0x1ba2744a81d) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x15226444809) (leaf 0x105e04406))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x2023f4788ed)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b634c49853)) (.fork (leaf 0x10c17b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x5a09406805)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x1fa3c47686d)) (.fork (leaf 0x13225c49817) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xc5d84306)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(bitC h 58 1 1 (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [29, 30, 31, 32] (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(bitC h 45 0 4 (by decide)),(pinD h 3 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 6 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3045f8b7)) (.fork (leaf 0xea19431845) (leaf 0x120810))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x13225c43817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ea35469895)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1921a428849) (leaf 0x12223c0880f)) (.fork (leaf 0x1ce2dc53827) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21b434851) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c688a1)) (.fork (leaf 0x15623c45883) (leaf 0x10760740c))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1762d459833) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca32462885)) (.fork (leaf 0xfa1b43582d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1fa3ec758db)) (.fork (leaf 0x13a26c4988b) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23746d89d)) (.fork (leaf 0x115183) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xc21742884d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1be33c6588f)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x54028)) (.fork (leaf 0x1c62ac538a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1a626c49883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xbbd702de)) (leaf 0x3d85f0b816e2984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [96, 91, 127] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [11, 59, 91] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 0 1 4 (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 3 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a03404805) (leaf 0x2023045f841)) (.fork (leaf 0xe21a432849) (leaf 0x122814))) (.fork (.fork (leaf 0xe20c416811) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1422644a889) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x820f41081d)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ba3446684d)) (.fork (leaf 0xfa1e43a855) (leaf 0x12789e))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1422744c821) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ca38c51863)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x11b806)) (leaf 0x3d05c0b51642904a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce31c43847)) (.fork (leaf 0xe21bc3384f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e89b) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1922a444887) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1de2bc5388f) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1c234464851)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x16a2a452825) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1d638c658ab)) (.fork (leaf 0x16a2744a885) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11e88c)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 66] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 24 [22, 8, 56] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [14, 16, 30, 32] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [115, 67, 35] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0xde19c31827) (leaf 0x121812))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x3dc3f8780ef1d43385706e)) (.fork (leaf 0x16e25c43817) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1622a452889) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc0780b) (leaf 0x19a32c4584b)) (.fork (leaf 0x1e21c428831) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1fe3ec778bf)) (.fork (leaf 0x14227c4e899) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c236468861)) (.fork (leaf 0x13a24446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb3d60234)) (leaf 0x1141b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e32463847)) (.fork (leaf 0xfa1b43282d) (leaf 0x124818))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0x10f1fb)) (.fork (leaf 0x1b62744d81b) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fa3846e89d)) (.fork (leaf 0x12e23c43883) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xe218428849) (leaf 0xf21d434865)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1e2344668c9)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x6604c)) (.fork (leaf 0x15229451885) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23a454869)) (.fork (leaf 0x16a25449885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xbe57523a)) (leaf 0x1f62fc5d8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(low h 119 [120, 117, 127, 103, 87, 55] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 56 [40, 24, 120] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [125, 119, 95] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 1 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x400608be1782e058040)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2642c83903a0680cc11012) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1be36c698cb)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21b41882d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xfe1e43b857) (leaf 0x1288a0))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023fc708c1)) (.fork (leaf 0x1c230450891) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1622844888f) (leaf 0x10e615266))) (.fork (.fork (leaf 0x10215d) (leaf 0xb9d6c2d6)) (leaf 0x16e2cc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1d2364688c9)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x2023f46e87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x1922a448889) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1e2304588a9) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x1b635c69853)) (.fork (leaf 0x102a03) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x107145) (leaf 0x11221404805)) (.fork (leaf 0x15e2a453827) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13225c49887) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc4581300)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 25 [26, 29, 17, 9, 57, 89] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 100 [104, 108, 116] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 126 [128, 110, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0xde1a433863) (leaf 0xca58d240))) (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16e27c4b893) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1fa1f42e83d) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x3205c0a813)) (.fork (leaf 0x15229c52889) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1b63346588b)) (.fork (leaf 0x1e21c436831) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x2023fc778df)) (.fork (leaf 0x14227c4b88f) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x14218410819) (leaf 0x1c23746c8a1)) (.fork (leaf 0x19a23445885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1762dc59893) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11202403805) (leaf 0x3883906a0cc18a30842044)) (.fork (leaf 0xfa1c43684d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x108177) (leaf 0x1298a2))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x60040)) (.fork (leaf 0x1c62ac51883) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1d239c648a9)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xbd5732e4)) (leaf 0x2f85c0b71642984b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 23 [24, 31, 7] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 56 [54, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 48, 80] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 68] (by decide)),(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 3 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230450841)) (.fork (leaf 0xde1b435863) (leaf 0xd159b244))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x14226444819) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1111d9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1c628c31823)) (.fork (leaf 0x1762b45582b) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da3346288d)) (.fork (leaf 0x105175) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023fc7e8f1)) (.fork (leaf 0x1c22844e821) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x19e23c4580f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c852094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1b2344648c7)) (.fork (leaf 0xfe1c43782f) (leaf 0xd9dac356))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x2023f47a8ed)) (.fork (leaf 0x13a26c4a81d) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1922a444885) (leaf 0x131832))) (.fork (.fork (leaf 0xba15429815) (leaf 0x2023c4608b1)) (.fork (leaf 0x1622b454891) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1131d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0xca15422805) (leaf 0x2a04c02803)) (.fork (leaf 0x16a29442825) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2d44a885) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xc357f2fc)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(bitC h 43 1 2 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [127, 126, 120] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [99, 104, 108] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 82 [90, 66, 18] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 5 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1a02402803) (leaf 0x2023045f8b1)) (.fork (leaf 0xf21c434867) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc748d1)) (.fork (leaf 0x13225c4a819) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x14226410819)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ba3346588d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c23045089f) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c234450861)) (.fork (leaf 0x19a27446885) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xb55632c4)) (leaf 0x1ea2d459895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1ce32463887)) (.fork (leaf 0xe21bc3584f) (leaf 0xd7da834e))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x2023f47d8ed)) (.fork (leaf 0x17626c4581b) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1fa3746689d)) (.fork (leaf 0x18e29c47887) (leaf 0x130830))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x19a31446885)) (.fork (leaf 0x1de2c45788f) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1c234466851)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x7f07e)) (.fork (leaf 0x15a2a452885) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2644a815) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0xc057923a)) (leaf 0x1f62fc5d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 6] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 1 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(up h 126 [125, 128, 118] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 4 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1ca334648c5)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13e2744d893) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x3043085109211421841802) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xa213424845)) (.fork (leaf 0x1622b45588d) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xf21dc33837) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x10b13f) (leaf 0x2023c4708c1)) (.fork (leaf 0x1121a1) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de39c718c7)) (.fork (leaf 0x1a62cc4a893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xbad6e238)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21bc36851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1922a444809) (leaf 0x106605408))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x2023fc7e8fb)) (.fork (leaf 0x16e2d459893) (leaf 0x158880))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1fa1f43d875) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0xce12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1ce2a453887) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xc6d8630a)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(bitC h 15 1 2 (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 3 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 6 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c4600400f827e003a0d2c13f034b069c5f7413f827e06960b78bda827f069409fc16d027f068c09fcbc5027f2f1c09fcbbb027f2ef409fcbad027f2e6409fcb93027f2bdc5ca400f801e04fe0d3813f836204fe00a813f836a04fe0d7813f991204fe055813f98d204fe643813f98e604fe638813f97de04fe600813f982204fe610813f986e04fe628813f986204fe619813f984e04fe614813f983e04fe607813f97fe04fe5f6813f97ca04fe5f3813f827e06de3358ac481570054055c1a5015705bc055c1a7015706c4055c1af015706d4055c023015702ac0dbc0fd036f30d40dbcbc5036f313c0dbcbdb036f31ac0dbcbef036f312c0dbcc01036f30c40dbcc111841005600a81b7836a308a00ac015036f06bc60940158362005600a8c028363069c0d8c1b717e5069e0d381b182de2f720d3c1a5034f06c45e541a582da06960d38bae82db2e9c0b6c16d175103f662c80fd81fa315a007c00f034b06d40d2c1af034b00540d2c1b7034b05bc0d2c1b1034b31b40d2cc6f034b315c0d2cc59034b008c0d2cc4f034b02ac0d2cc35034b308c0d2cc13034b300c0d2cbf3034b2f740d2cbc901fb2eec07ecb01177902ae62c80ab98ae02ae61380ab962e30a2011cc590047315c011cc3d00472c6c61f400f8046003e0db800f802a003e0da800f835e003e0b7800f834e003e629800f98aa003e61e800f987e003e055800f97ba003e5f9800f9806003e609800f9846003e61a800f986e003e613800f9852003e610800f9822003e600800f97de003e5ed800f801e03f65d780fd978a03f65dd80fd977a03f607e81a58c3a2b0a007cba7001f003c5d440ab836202ae0d380ab979202ae5e580ab977a02ae5d780ab81562ea2011c1a5004706d4011c1af00470054011c1b7004705bc011c1b10047069c011c1a3004730e4011cc3b0047309c011cc230047304c011cc0300472fc4011cbf300472f94011cbdd00472f24011cbcb00472eec011cbb10047008c0dccb93173106de0b781b7836e2f7a0b7cbd302df05bc5ea41a5836a06960d28c24836b305c0dac003183106960d781a5834a30520d7cc07035f05c460441a5802a06960d28c04802b06fc00ac1b7002b2fd400acbf7002b2f9400acbdf002b2f4c00ac01517a906960d281af837e2fe20d2c1af034b06945f141af836a06be0d78bd0836b06e40dac1b5177106e60e281b983722e920e2cf91038b3e3c5c841bf834a06fe0db8be0834b06bc0d2c1a5179d06be0da81af835e2eda0dac1b9036b06d45d141b99f1e06e67c68b8e836f06940dbc1b1179906960d781a5834a2ed20d7c1b5035f06bc5d041b59f1a06d67c58b8c836306940d8c1a7176506960d781a5834a2e7a0d7cf8b035f3e245c541a7834a069e0d18b9c834b3e240d2cf871711068e7c381a39f0a2e1a0d0cf4d03432b647a4400b8016389a0cfc00b1c4906760058e228337002c71041998016387a0cbce1d00172b4470d40098012002e5aa800a832b00240cacb530015001e004800796a2002a002c005000f2d3c0034193800a064e5a68006831f00140c7cb4b000d06260048189965e002a001c00500072c4c00340018002000e586800282ff00040bfcb0b000505d600081759612000a0b8c00102e32c1c001416f800205be581800282db00040b6caff000505ae56d816b95a62baa0b4cad902d32b44574416795a6059e56d8ae682cb2b440b2cad915c9058e4f3800a82c32794005415f93c6002a0aac9e10015054e4ef800a829f2774005414d93b6002a0a5c9d9001505264e3800a828f271400541459386002a0a1c9bd001505064dd800a827b26e400541379366002a09ac9b1001504ce005813393560022098c00b026326a4004412f801604be4d28008825b2504003412b9276001a094c935000d049e4988006824b247400341239236001a090c919000d047e48b8006823b2454003411b9226001a08cc911000d045e48780068227243400341119216001a083c905000d04164808006820723f400340ff800e03fe47d800481ef001c07bc8f9000903be00380ef91ee0012074c00701d323d400240e7800e039e479800481c3001c070c8f1000903763b3800281b31d8400140d78d96002a069c6c90015032e363800a818f1a4400140c38b96001a060c5c9000d02fe2e38006817b171400340bb8b82001a05cc5bf000d02de2de8006816b16ec00340b38b6a000a058c587000502be2ac80028157154c00140a9887a0022053c4390011029621980088147105c00440a18826002204fc40f0011027620480088137100c004409987fe002204bc009012f0ff40054095801202561fd800a81270024049c3f900150246004809187ee002a040c00901030fd40054079871a0012039c389000901c61c1800480df0e04002406d86fa0012035c37b000901a61bc800480cf0ddc002406586de0012031c00500c70d8c0034061800a01861b0800680bf001402fc35f000d016e19f800080a30cec000404f86720002026c2190001012610b8000808f0854000404584260002021c1a3001101060d08008807f066c004403d8332002201dc195001100e60b58000806f05a4000403381720012015c0b7000900a60598004804f02bc00240198152000200bc06f00010056033800080230194000400f808e0002006c0390001) (ReplayFast.packedGroup 6 0xc0418aca3515950c4e1958ad6862300fc188c1cf159906ee0dd8168861f1a24562430d95ba0c36075830d81b60c360b2830d894e1362185c0c5060b033c0b243038d560fba180c4c515b9056e0ad8ac485ff18ec56142fd8d562b12127c24f05fb1e1c56642fb95860bee08582fb95e6043a127c24f15950be626c82f996ae135a17bc4d715b90bd656b82f585d20caa179c2df06550bc649382f19242059a177c15115890bae22981fe826704cc175c12f05850b8e56582e38ef60b8e40887cc85bb042456142db94860b6e3ff82db95662aa2169c30b15a90b3656282cd8d0a0b365b38688858f2824163ca0702d509361268aca858b03340e642c3941e0b0e509816a8573190415cc64d15c50ad656282b584de0ad60b382b58c921a1211ac6f104690ace59a82d085632b04158c59f056321042a442af869a1262156c6e7158d0aae11182ab88a21262154c5e70f450a6e13a849e846f2b2c11bc2370f990a662f382998dc61eb214bc28d052f088c14bc45103fd00c6560803195fa00c60188ac084bf257c12f428385063b3a140c2811e350a561418ed085270a0c769428985023c72143cac5050f251c142c6530d050a0e765828383263b32140cf170503065478c427f877a09fe1ca83ee84fb0a8413ecacb04fb0a8413ec2a904fb2b3413ec77b0f95099e1338ee084f7099c771427984ce3b9213bcac504ef09bc13bc16704ef1924340427588ca09d622e816884e71ffc41b42718fe22b32137c5d504df17b40b3426d831e09b6253837484d72b3c135c6a3106106ce37e81b383662b2a134c94504d3253c0b342679dba099e0028ede84cb1b5c391422f8e6a08ba131c2a105b10986567826183160b3a12fca01150109764a5825d92b6059a12dc779158d096609282598c12096608f8259959609661508aa684af2b24129c77b0f55094606682518bc209462ed825182a2092e0428ac080cb1dec3d54027804e0196124806580ca0fa2051c0a302d1015e02b824b8ae22b02124c3eb04930fa4124c06b049301bc0b242479406091e22a8ad6814b0294123c0a7093d060e0c182478d4e2b12122c3ef04872d1c1f5423b816a059a11cc96702cd08de11682358df605aa119c42d04672b1c119c5790e3506b60d681fe810f1acc043c6ab010f2b0c043cac5010f021c119c0c902a108c60468ad6845f1ce4117c1c9045f05ac117c19502d108b6565822d8de208b63be87cc83b32b3c0ecc1d9106106160c08185830a08a64188ace844f3e0c7c9400180023aa2110c0011d4d087e0008ea4843b000475140ab8156357210dc0ab1ab508660558d58842f02ac6ab421581563552109c0ab1aa5003e0078cec81f703ec66c421181f6335a107c0fb19a9083607d8cd2841703ec668417582ea32c2104c175195d08060ba8cac83fb05d465541fb82ea32a200ac015193d07e600a8c9c81ab035464041f781aa31fa09dc13b189107c609d8c4681a3034461641ef81a230aa0dac1b5183907b60da8c1a835f06bc60641eb835e302a09cc13917f9023e0478bea83cf023c5f4416f82de2f620f2c16f17ad05b60b68bac83c705b45d541a383462e6a0efc1a3173107767c28b8483b72b6426441d98d6a07660be8ac283af20dc5674035806a2b020e7c77b039f1e1c0e7c2511595073656481cb8dba1e8a0e2c357038b11440dfc2230931069e56481a78542069e56581a7959a069e3bd87a8834b062c0d2c181034b2b0c0d2cac5034b15e40d2c5db0c6505fe379817f8e0605aa09fc463027f11ac0b440019d3e00060008ea08157353c055c17f1aa1005606a8015990a005600a80aa81ab04ec06ac0d5027d005606a8015802a314209dc0d1027704ec61740d5827603560d38c3281a3309c068cc29019b0334068cac501a3177c068c5eb01a32b0c068c0d11581033606a80cd819a069656081a58bc62b0a09fcc4d027f319409fcc67027f008c623413b827604fe0da8c1e827704ec09fc1af181d04ee09c813b834a2ffa09cc08f027304fc5f6408f97ca023e5f3808b811e022e562808b8b42022e0458ac0801f03ec007c00f19b503ee66680fb8312333a007c00f01f7005407dc1a701f7332407dccb501f732dc07dc1b901f704e407dcc6901f7313c07dcc5101f730f407dcc3f01f730c407dcc2701f730a407dc0fb0277186c561413982ea04e60078139827e04e60d28139835e04e60d38139836a04e66648139837204e66658139996204e60d88139993a04e66418139827604e65f6813997fe04e609c81bf981e06fe60f8c32837332dc0dcccb50373315c0dccb1f18b106c665b81b1996a06c664581b19656323209cc13f0273069409cc1af027306d409cccb7027332d409ccc830273321409ccc71027331cc09ccc650273313409cc13b02732fb409ccbff0273303c09ccc1f027330bc09ccc27027330a409cc1390363198c562413b98e604ee638813b996e04ee65a813b97ca04ee5f3813b827606c63328ac4801f05d4007c00f196505d6652817582ea329a007c00f0363069c0d8c015036332840d8cca30363322c0d8cc8d036306c40dccc31037331440dcc0ab0373320c0dbcc71036f2c8c63940ab815631a20d8cc8d0363322c0d8cc2703632c646144015834e005600a8c36834f069c0d8c1b51841069e0d381b1835e30420d3c1a5034f)) (q (ReplayFast.packedGroup 6 0x15e4255c57f0643033416e41a58d6a0c820c8c19103490dce2d2837284971b7412543cb8bb62b221dac9f907950c562bc83b485530c54567429985522b2206cc299159101960328ac8810f1ae404340b181b202c2254c4d515b90be617c8adc894720dc5674031806200d2250c7f51599126e41a8ace89271fbc566448f89aa2b72245c685158900be0178ac0890f1f1c56544858fe62b32241c7cf159512063e68aca88ff1eac564447d8f522b2223dc6811589076e18081da88f300144a14477801227a2238c0030b9911ae0c9891e88d321fc56a4467917a2b5a232c88515a905c600389b6821f043c56140ad82e202b2168c2d1159d0b5e16b8ace88c31c84563445f89b62b72167c2cf159d0b5616a8ace88b71c7456344598e462b1a22bc71b158d115638f8ac6889b1a0c562444b8cfe2b12224c6871589111e2a88ac0888b153c560410b82162b0a086c10d1585110e3198ac288831e8c564415782ae2b120acc159158910fe31c8ac2805b00b4560443d91062b5221dc87d15a910e64408ad4886f21ec56a422f83aa08ba21acacf086b1aac41a4433869e1262218c8b715ad042602a8108885f294c566442d93a610b64e7816a8853036c214c0eb02c9109e0c78908865f2b34521407380de01ce039832e884712e41db41cd959207362ed81cc88430e8c20ec34f07d1106e3bd824e82db05b45e1441982da2f021c6c38d1ac5105e1c68d64882b0e346b344139b7636fa208cdbb1b81103e6dd8dbc881b378c6f3440b9bc637a2204cde31bc90e2e1c58df6880f0e2c6fc4405871637d21c4c3891d890e1e1c38eea870b0e14789438387063c8a1c0c3811e55100e1c68d6888030e346b543ff9b76370a1fecdbb1b890fee6dd8dc687f3378c6f543f79bc637b21facde31bdd0fce1c58dfa87e30e2c6fe43e787123b1a1f2c3891d910f861c38eec87bf0e1c77743db870a3c521ecc3831e490f5e1c08f2c87ab0e346b643d3871637fa1bfc37f1ed9005600a8cea87a33d447aa437d86fa3d72007c00f1a0508c64fe8230879b2b241e6c3a1079b1e8c1e6c5ef02cd01b6561806d80da043a132c05504cb0174132c26515810f2e4fd83cb93ee0f2e11881fe878f1b8c1e3c6dd078f2b041e3c08503590eee3718ac0877304441dcc117154d0ede26c8adc84971b9c125c6e30497092c14b43b595860ed62b783b58afe0ed656083b581920b721d3c7770e350e8656483a18f560e8605c87a2872f022c1cbc085072f1a0c1cbcb690d010e46561839182e60e460878391806e0b621c7c9f715ad0b1e0c583e88547194c13841f982aa05aa0e5c1cb1591077e05c8270837302ec0dcc0bd04e106c63bd87ac834719240d1c65302cd05d637281758daa0b1a0b7c54d158104061518101902a2b2a07ec95301fb2ac454240fb8d5603ee35782ce811f03f4630400f801e005607d8015958e00560ba8015827600560688015836a00560d7801582720056047801582de00560b68015978200565de80159776005600a81018af62b0a00ac175002b04ec00ac0d1002b06d400ac1af002b04e400ac08f002b05bc00ac16d002b2f0400acbbb002b0054080ccc5020332d4080c1f10203040461e417582ea068e06a81a3802a068e66281a3837231820bac01502eb331c0bac20902eb33140bac1b1193103f607e8175804605d60f88c6281fb03f40bac16d02eb2f040bac16f02eb023c0bac13902eb06bc0bac1b502eb03440bac023188505b60b68175834605d60ee8175970605d65c0817583be05d65c9817595e22e5200ac175002b00540fcc1f703f331cc0fccc7103f307e41c7cc8b071f2c8c646438d9abe0e361128d6087172b341c5cdf30717204c6f843899d820e260c78ec2870f0e1c1c4cac507133ba41c4c3ab1dcd0e1e774838792c63b9a1c2cf0f070b001c78843839e420e0e1b08f1e87033c9c1c0c0091e510dfe7b3837f9ed20dfe5268acc86fb3d5c1becf59060102c6058837d815e2b8a1bdce2906f7210c71543799c860de6722837990c60de642b8ae281bf037c1bcc0e515c10cd636e871a818b031419ac0cf06690dde3e58aca86eb15bc5604373958a0dce04583738b460dce177837381922b021b7c39f06df033c136436b959a0dae3fc836a867b0cf41b7437183520dc60d5827486df114419b436d8f5a2b221b5c77b04e10da60c883698d5a2b3a194c77b06510d9e31b8ac286cb30f41b2c60b187d027e24e809f813e12621b1ccef06c71bf46784337866e081a19fc08d067d0d862168adc86bf2b5c1afc8bb06bf2dd445c43558a922b021a9c30115510d1e0b7808e868b38a41a2c84d1c550cfe56b833f81160cfe042833f917a0cfe4208ac0867717e419dc60902cd096e045825b811a0cea112c22504b7096c56742fd851a0bf614882fd85fa2b3a19ec73915990cee45d8ad6867318d456143338d462b12197cad7065f0cbc199cafd06650cde57d8202866b0ef419ac3c102c90aa637182a886630214198c1a903fd0cb6561832b860a0cae075810a846710ac119c23315a90ca656583298ff21f32182cac3060b0bec182c2dd060b2c3c18243278972135a192c889064b224c571432390022b32190c6a306430ea41774151811a054218dcacf06370a84168431990a60c6642d82b8862f249418bc92902cd0c563ff88348603) (ReplayFast.packedGroup 6 0x130e44884c38bea130e2ff816689833ce4260c13f1e6d08e673b82399cea08e625f823991162b8a07cc96f047103ce07c80f381e605920ddc1b3037506260c482c285e72b5c179c08905e512fe73b84bf912e39d2179c2f315ad12f611a845a88cf022c23344af883e12be212816888273bc4209c1e51de5103e79c840f85863cda144c08b05130234144c08505130d54144c84115ad07f65008a8c83cb25f425e416d841a05b60b681e58402079610781e599ce07960fe81e5835e079668781e5870207960f381e5881e079610881e599d2079667e81e59a2a079600a81e5801e079668081e59a2e07961a381e59a5e07961c481e58826079614481e59a5607961c381e59b0607966bf81e583ca12be6cc84af9b2a12be6c884af87ee12be1f084af87b612be1c284af87ce12be1fa84af87e612be1f884af882e12be0cf84af833a12be0cd84af9c7612be71b84af9c6612be72a84af9ca212be72684af9cda12be73484af9cca12be20184af9d0a12be74084ae897b25e40b344bb8bee059a25ace77096b224473a44ad9cae12b672984ad895a12d225bc60715c50fee11783fa896b39b425ace69096b3a0c25ace7f095f1004257c3ff095f3acc257ceb1095f12bc25ac409096b3c0c14041bd837a05a2258c34f07d1119e3a881fe87f71dec24241278862049e23381278206049e093816687af2b5c1ebc95307af237c21843d39cc239f21e8ce611cf10e367178e48841738bc72741978416065a0fdc1fb032d0e166c683d683df36340f741e383c635d20f2c1e51af50e0e6858d228703342c69441b599c633d20d7cce319f504ee09d81b4833306bc0da413987f604e609c81998332082e105837d87a60df61e88289871a07960f28289870a0a261c1820d870208361be81fd841a04ee09d81fc82db05b425840d1851203420f8c28903e1023e144808e89670a2425843fb85120fea09cc28902710666144819884170a2410543d385120f4a1e8c28907a10e36144838c83cb0a240f2438585120e121c1c28907050e06144838086fb0a241be420d851208320fec28903f90a4e1448292852b0a2414a413b851204ea160c2c109a1035626684ca811f023c06a44b1811e31ea0f8c1f109610a4e1498c76852b0a5463b40d181a231da258c0d118f904ee068813a86ff0dfc7b941a19e7e0682205cf3d03410a061408f3484f309e42054405880a102a257c2791df50006744800088073a2420144ad9d0e100a20cce5b1ce1105e72c8e70882b396c73943f99cb239ca005c00b1c810f9e1fc8e3e84330f9c10c43f787ce0fda1f2c3e507ed104e6c38d9c882336146ce438b9b0a367a055cd3301550d1e69a80aa841334d41c5400f801e346a0fbc1f70411035606a8346881f07dc1a3429385263172068c0d118b90a560688294881b3ddc7bd41dd97260772203cb9503b90a0e5ca828284f709ec799426784ce101a205c2671df910261338ef68437086c77a440784363be2068c0d11885023e068808e85270344149437f9ec60dfa0d0cf4503410a06783828084f33ae413c44059d6e09e2000ce9d0001100e74d800084433a6411044019d2e088210fce95043d0ffe749821e843b3a4410e43fd9d1e08721fdc3fb1c9504e609c8e3087f704e4716400b9c32002a1fcce170015067e709819e833b383c0ce419b9c16066a0ccc3f90331065e7038198827304e40cb43f98272382210ccde104310fde6ef8218842f377410b43f59bb6085a10acdd904290fce6eb82148427375410943f19ba6084a105c3f1041507ee6e7820a827304e40fd43f1827237421f3cdb907f50f966db83fa87c336d41fe43df9b660ff21edcdb107fd0f666d783fe87af36b420843d59b5610421e9c3d3082507be6d38412827304e40f743d39b5204e609c8d8a87a3363c09cc1391ae50e3609c8d768157352c055438b9a9a02aa0f6cd4903d90e266a381ec83d735140f543879a8607aa0f3cd3f03cd07961c381e483c734ec0f241398272078a1c3cd3d027304e469043859a4a04e609c8d088707343409cc13919e50e0667b8139827233821bec13919c908466608210841f32fc107420d86fa08320daccbb041904e609c81b486fb04e465e4209993608221a3cc990411080664a820083fb0d1c0fe41af992207f209cc1af02710d1e64981af835e31d209dc1af18f1023e09d808e83e307c404741af835e316a14acc5f035f06bc6204293835e31120b6c16d068d0a2620c8346844f3dfc11341dd97020772141cb8303b906861be81a183420f42140c28107ad09ee13d838085030a041ec427b84f60e0a140c283051109ee13d828085073c341ed427b9e160e1213cc27907bd099e13383e08437086c1c34279852609e2133c28304f5086e10d826685270a4c76d428385063b6210dc21b1dad0a4e1c5829285070e2414a421b84360a0a1c5cebf07c90e2675e83e684373aec1c441979c0a065a10cc3f507a5085e1fb83f0842b0fe41f942138816101a105c40d071507ee20281fb9b9a10220f7cda5081d02ae05583d483db086c20041eb8432100a0f3c2170829079610a841683c70e340f1cd39042506d665c820a8273323c0fd40d1827203420d7c1af03dd04e609c81b4835f078c0f64139827206ba0f1c1eb03c72fec0f1c1e703c72efc0f241dd83c607760ee8b968957))) (q (q (ReplayFast.packedGroup 6 0xb1416e452b958614ae500852b95ae14ae0c5852b8a9a14ae562852b869e14ae163852b873a14ae1c9852b93e214ae4ff852b958e14ae11a852b959614ae14c852b885214ae17d8ac087db1d4c1f644618af2118656a8461885603d21f6ca0107db2b1c1f6cadd07db2b5c1f6c3ed08c31184295c7130a5715e4295c23301e911863a7845687db27e41f6ca0107db28141f6cac707db2b741f6cad707db11841f6c45507db08ac1f6c57907db062456a405d880e01721e0c52b07d500ce1f680338782157a018c0330061009e01382dc8aff116c2bfcb6b08a915ee4308e4287db0e4c1f6c3bd07d9157e0b2853d873a0fa2039cad700e701cc2af44cd8a7a13362668ac08aef3c0c1404575948613c22b9cd6f0ae735c42b9c78715990ce63c1847e83f3050c0fcc1f9154909ee561827b867209ee5b4836683433c0c0d0c1a104f73c0413d43258dea0c9637c8325864a08d22b8c28b078d05c64e981708adb39142b6c85d1c8515ae565856b8ef6120a2b3c1bb19dd159656185658bb61596352844285130214144cac105131b8c14443c187820faa2b1c4ed0ac7034c23f45618c92158632983168abf0e4c1f640bb8176112a2aec089158102ee05d830e8ab70bac2adc2030ab700ec2a14551848e126228fc25d0899028e01f80a28967113c21944ad958612b602a832c86fb23a41bec8e307d10d1e06683478bb60d1e16e834788ae0d1e02b8ac282db15440b6ced50959017628f805d9daa017602e816d8aa205b2133ced504cd04e628f813980ba04e2106c51f041b01741be40ab8a3e02ae02e820c801f003c0554295801e0d1a104c00f0411034602e80d083e301740f8429380ba0a4a108c05d052906be28f81ae8277017409d408f811e084224ac05d0965101676a840484f33b5413c41b58a3e06d2140c551050109ee2a8827a88133b54204421b9daa086a0cbc05d032f147c0cb44898a3e339a1c7c51f19d1005600a8d0082530e94094c38f02510eae24a83ab891206b2094c3ab02530ea454040bb817604a609481668ab32b242acc77b01b1150e2a1849880af015c56343b195aa0ec642083b0840f07fc103c2070ab300442acc04515c1155e02b845a8aab176c23e45539026154e3ff82d0884f2b14213c1a30915028e05380a285cf1b740d641c185ce07064218ad4837b07040de43d19cee0f4644a8e7483ef20f421341b78a4a0f42007c015001f3414007408f80ba023e04781b7991a06de64581b7836e07da292ce8b0a4b149474645519e6215461238f2e802b005428fccdd0a3f0ab466f405d977a017602e851f95aa147e563851f8afe2eea02ecbbd00bb147c02ecac300bb01745dd451f977a147e5dd851f8af62b1a0fbc4b303ed1336266851f8a3e2b522a7c57908850ed656383b5876a153e268854f855a1152298c531159903ce61e80f381e630fa224ce2908930b9c71540f595aa03d62bd80f58ad203d622480f585be2b02078c0f101eb03d40b2450b813e142e285849c8a9b0e9420e454b8856152e1ab84988a9312742a4cb43093d030624980c18182121205fc0bf0a93030c138454780da0bda1d9c3b315ad053e0a78234876315bc21b42e185c22b521cdc39b07630ec421445458f0a11f228ccac70a3314642304543813e150e24e8543884a142a1a6cacb069b203c11bc77b046d0abe1a682af88a612620c4c42b055d04fe79c813f827e3cda085cead02170d747554027804e042a09fc189027d13ee1ce84fa8a5f257c297c52f15ad15061718acc8a7f391429fcb411c8514f6714853d85da38aa29dcacf0a770a8416a45378daa0db229ace650a6b3ac429ace8107fd14ce63985338caa31c2004ccf10013002467745319a3e14c61178d1c8a5f0d2c294c4f90a53255c1f44527987a149e0768c3e8a4b39dc292cb451ce9148e5608523811207fa28fce290a3f21247154143954a050e0a18aa68a3b273428ec9d102d505fe678817f82fe33ba28dcacf0a37088c167451996ca116228ac32f150d144e1f885139d62144e0cd851387fe144e71985139d0214367268e648a17029c0b4450785de141e591815c8a0b2b1c282c4590a0b115c282c9d10469054627c815192a605464ab815182a22b5a1d7cac3075f015c16e439987320ebe1d781648a071b94281c6d502d513de46b84f687772b1c1ddc057077701541ddc3bb08ad0c7e73b831f863e39d2280c429021d13fe61e84ff8c2630fa27acd9109e913f65218a8689f70e4c0b244e795ae139e46a84e689f3258c27cc96109f32b1427bc3a515ad00260bf8009801206ea27ac3d509eb0fc40cd44f38dd62b02041c845084d01ee03d808381062b82278c0f9154d13be1a78ad689db27c4276c9ff02d50c7673b831d863a39d2275c08b09d7023423d40bd817a13ae08c816689d33bc4274cef309d30efc274c3c302c9139e420843089cb257c56b44e3959e138e0c584d489bb290c54344db829205aa26cc32f150d135e06484d78776110226acacf09ab088c16744d193d613464fa8234899f102c1bf44cd9c5213361708e2a89972b24265c77d09971b5423f44c9839e2b32128c2510993176c56244c78e72131e39a816a898b088c16c42ad855a2b22224cad508930d34169412b958a04ae4a5812b82561122261cac50987068c16642399cee08e673a82398472) (ReplayFast.packedGroup 6 0x42e284810b88462b72007cad7001f257c007c1e9001f07cc007cacd001f290c007c5a3001f003c085cad50217152c56e400f84ae003e56b800f92be003e566800f9486003e2d1800f844e003e02e800f86d2003e65a800f8516003e645800f8a66003e24a800f8402003e107800f8912003e6e4800f8826003e7b7800f9592003e0f4800f855a003e1a3800f905e003e558800f9dfe003e0e5800f8aa6003e168800f8a26003e17d800f958e003e0b8800f801e042e565810b8ef6042e1b6810b8cc609c2007c1f3001f07a4007cadd001f152c007ce5d001f0dec007cac9001f15cc007cd89001f07d4007cd37001f0784007cd1d001f003c085c411021732d4085c08f02170e3c085c015021733fc085cd19021734bc085c38902173604085cd9902170fdc085ce0302170f9c085cd050217344c085cd2b02170e1c085cd7d02173654085c3e102170fd4085c19f021738ec085c419021706ac085c1a902171304085c31b02170904085c40d0217368c08545139592144e156851385622b1a0e5c05d03970ab40e5cb690881042e7a0810b9ebe042e1bf810b8816042e0f9810b83d2042e56e810b8a96042e72e810b8216072e1bd81cb9592072e2b981cb83ea072e69b81cb83c2072e68e81cb9b12072e74581cb95ae072e0d581cb958e072e68281cb8012072e68981cb99f2072e69581cb9a1e072e1c381cb9a4e072e6be81cb83ce072e6ca81cb9af2072e1ec81cb9b22072e1f981cb87aa072e0ce81cb87e2072e71b81cb8336072e72b81cb9c66072e73681cb9ca6072e0b681cb8806072e73481cb896a072e74281cb82ce072e20081cb8ada072e72681ca868f257c1a3cacd09f9095e56782579566095e56b825792be095e26e8acc80bb017456641cb9e82072e56e81cb9ebe072e2a581cb86fe072e72e81cb8396102a02ec05d0b3503f624a80fd840203f610780fd891203f656580fd9b4603f629380fd87b203f606880fd87e603f60cc80fd833a03f60d780fd8a6a03f671b80fd9a4e03f672880fd83ce03f673480fd9af203f674280fd9b2203f620080fd87aa03f6289827880bb0d1c02ec0fd00bb3bfc02ec1f500bb34dc02ec1e100bb347402ecac900bb07a402ec1f300bb0ab402ecad700bb0a3402ec28b00bb257c02ec59100bb2b0402ec1ab00bb06a402ecad700bb257c02ecacd00bb290c02ec5a300bb130402ecf4100bb341402ecac700bb2b2402ec59100bb372402ecc8b00bb3dbc02ec41300bb32dc02ecadd00bb3d7c02ec22700bb103402ec37f00bb152c02ec40b00bb2b5402ece5d00bb042c02ec5ab00bb2acc02ece0300bb169c02ec18b00bb2a0c02ecad700bb2b2402ec17100bb0dec02ecac100bb14cc02ecd8900bb3a2c02ec9ef00bb05fc02ec47f00bb110402ec25700bb1e0c02ec0cd00bb176c02ecacb00bb05ac02ec2dd00bb316402ec52700bb0fb402ec02100b916ae4af85ab959a13f22d4c23f05f5169e56185a78b42169e2ed85a781de109a2d1c9f70b472abc542434783d20d1e156834795ae0d1e2d18347851a0d1e566834792be0d1e56e83478b4e0d1e25c8347868e16a61b082f68b4f2b2c12b434795920d1e1a385a79586169e2ed8440868f2b241a3c18b068f0c6c1a3c441068f0d1c2d3c82d09f9166656585998ff21662089c4390227044c21b4237846e2b2a2d1cacd0b35168656185a18bb6168618b854e8b372b3c2cdcab305510ac656082b18bce0ac62b782b081fb03f455845998ef6120207ecad701fb255407ec0fd0b3316642cd40fd81f203f656b80fd8b4203f60b380fd81fa168e14685a3959a0aa207eca4101fb03f42d1cacd0b4725542d1c6530b470aa42d1c4790b470a2c2d1c8a1050d168656b85a192aa16860f485a183e6168607785a18b42168e56a85a38a962b722d0c8d50b430bc44d1459b93ee166e55c8a808b2b1654567417193fa05c641f81708b330a342cccacf0b332afc2cccac70b2b1ddc11445918bce16462cf844a8b1f2b242c7c5d50b1f0db42c7c78515990dee266837b86f62b5a2c5c6a30b17176c22544c38346130e261858b889a162e4a5826e8b1304dc2c4c13506a901ee03d8204837f091c0df4565958615962bc856489070224102423b890208ee11d848289e72b24279c0cd09e70324279c4f30881161e72e85878a7e0e322c2c46f15c1160e234858396ea10ea2c0c57906cd15fe1a483e883bf02dc0ef4221844215fe13c857f9d6215fe1ff857f843e15fe2928e7a878712e426f42e585ca05a2001c3c300050596069816a80070efc001c1e50007000c0b2457b959a15ee521848489ef13b427bc16b09ef28fc544437d89ee0df2015c02b02c915de1ab83e88ac715dc56e45359a0a343a240c4810a6b049424142c586ba0fa200dcac10037101c00dc01b050508ae1078488839714d413c40f593f203d650080f593e203d650280f5958e03d656b80f5858a03d656480f5839603d636e80f5819a03d623f80f58ac603d61b080f5869e03d624c80f5845603d62bd80f588b203d607a857f958615fe0c5857f80ae0b722b1c1410ac515ee216857b81a61462162c2c515610bb61768ac08aef10ac17b452b9a3e14ae3978d1c84f33acc13cc2790a5710242bb43ed8af63912162c3ed058b2b0c162cac7058b062c162c52b058b15fc162c057058b)) (q (ReplayFast.packedGroup 6 0x17c62e585f19ca617aa289c17b0a2517ae10585eb9cd617ae02e85e99d0a17a200ec01d158117a600082208bc310ac56e4007800e05a20d2c5cd034b17840d2c0cd034b2b3c0d2cac1034b0a440d2c085034b06942f4cacd0b210ff61fe85c88867114c21945c187e606760ce85c08ba7347c2e9c4c71a3916ee56a85bb9cba16ee1bc85ba86ef1acc1bb45cd8ba6173614585e88b7739a42dd458f92a6163a0f3c1e70b9917460ce85d1833617462e085d08bd32b3c2f4cacd0bc50fee56683fb8ff20fea2f2c0d103310ce636a83388bc72acc2f1ca430b55174e2e985e38446178e2e985e38302178e16785e39566178e2d585e394862b322efcc3d0bbf183461f45d98336172a198c33706630cc42ecc0a9095d174e56785d39566174e2d585d394862b322e8c5cb02d90cd619a8c708b9f0e042e7c1e70b9f17342e7cd910b9f0f542e7c2150b9f06742e7c5c10b9f05b42e7c5cb0b9f066c2dac3f11b91160e1c181e28a6b088c2a84449846a08ea208c53515810dee525837b92922a0a1a2c8590b05002e2da800b86f6002e224800b868a002a02ec34500b908ae224822a81fb0dec07ec44901fb0d1407ec5b501f904e61bd8139889204e61a28138841b0dec106c449041902ae22480aa8277112409d4199889206621c6c345071910162da840484170d14105419786f6065e224819687cf0d141f341e386f6078a104c20908230dec208438b86f60e2e104838a8b9b0dec6bc45cb868a38ca2e4c5b51d5d06360c68d2e811f023c67f45c7831a34c22e2c37b1af9170e1bd8d808b830d1471b45bf868a38ea2dcc5b51d61169e2da8eb28adb023c67e45659cd2159672685659d0a16e2286c56d0a190cd6639856484f30cd4563416d8b6a05b672b816d9ca605b6737816d9d0605b6200816d800205b613c816d82da169e75885a786da169a1d3c3a7158d16f62938ac28acf159c67845bb9c9a16e673282218b6a08822d9c2531591088674082208ae70d942b9c0f31595133637b8ac6852b209c2d94209831a08261048295959a0a5614a84cd8a5634da0c6c08f031b34140c6437b8ae62b221a2c37b068b2b541a2c4cd068b0d1456b42099a5e08221a8cabb06a31ddc0c2434186820d461a88ae08b6f07fc2dbc2030b6f00ec285408f811e112665b844982fa32d21a2c3450893112456041f3959207ce3bd81f28ab7022417544ef92be13be277852885630224158c45305630d3c2ad428f95820a3e37182b085072b34141c77b0507068c1384251851e09460c082518752094200ec407003b007414143a585160e960c083a5874a09422c2c45309a115963308acc8a7f395c29fce6d0a7f39bc29fce5d0a7f14fc72844b1874a12c2268c2230ae1116e18b845b8b0a059a1dacac7076b13441dac3b508b7089422d42ed95860bb64958564824f2104093409790920bb2048c097012302442dbc40d0b6f0dfc2dbc4c1081516d675685b586ba3aaa2d9c10105a116c614685b189fa2b322d7c85902d516b63bb883a8aab2b142aac44b0aab1554166414d950205360a68a868b572a1c2d5cb77151115f602b857d8afa2b0a2d3ce4d0b4f0ffc2d3ce6b1cfd1646567859195660aa22a0c2a10a81163e55e8a808b172b3c2c5c223059d055604581558b4a0a5a0a9c15502a7054c2424587958a161e2cc84c28b0b09740fb4569959a15a63fc85698ef615a61b5816182c212822aac95b034514d601a853595ea00ba289c3570a270ea41f4406b88a21522015c079005701ac01544c59076131624d84c5844a0b6200ac17903b1002e6d1800b811e002e67e800b802a002e689800b9a62002e1c4800b9b02002e6cc800b87be002e1fa800b852a002e208800b87ca002e0cf800b8016131671d84c5892a131610084c58456131667c84c59a1e131669684c5870e13166be84c59b2a13161ec84c587e613160ce84c59c6e131672b84c5882a131606884c5833213160da84c5870213160f384c59af213166c884c587aa13161f884c58336131671984c59ca6131673784c5880603f2244c58315a9119e2f281f6857b11b42c240d581aa0af2175c22305d51196553846596fa2a82211c14b0847053455043af887a0ebe5b28464871f25342134377957a08a21b6ce5f06db14fc72e41f9930a07e2151c7ff03ad060e566818394960a8a0bec17d0307060c561436995960da630c8376868f015c22b4015802a34620c6c0151a2d023e047838e82fb05f40c6cac5031b1ab40c6c18d159d060e35a818383062b3a17ec1b1159109662c88ac483eb162c56241bf96f606fa0f9c555159107a62b483ae83c30a3426241cb820209620b8c6e502e1042e1568466801f003c085cac9021717b4085c2ad0881003e156800f8b1e003e0078ac680bb399402ece6700bb161c72f400f801e0176146805d959e0176566805d821601763ff805d83c201760e5805d80ba07a617e81e983d207ce0f981f5855a07d212bc2fb041f0e54107c39f085107d61b481f5959a07d63ff81f595ba07d62a581f595aa07d656681f5959207d656b81f5888207d623f81f58cc607d63c181f58a1e07d60b881f5948607d61f781f5892607d60f281f883c3003c0f0c28d03c32acc56741cb959e072e3bb81cb956a128a085cacd02172b24085c2ad0217042c0e5cacb03971dec23f410b801e) (q (ReplayFast.packedGroup 6 0x21e0438179958e05e63bb8179907605e619181798b2a05e61458179844605e2064cac901932b0c064c1a501931104064c08701732b1c05ccac901732aec05cc5950173092c05ccac901732aec05ccac70173165405cc0c9017302e4115c58515ad020e2f7808280f3263c03cc07905e106ae0ba81ab90b209a20baca8702eb05340baca4b0b5d021e0ba80878192021e3598087810e06ae56681ab851606ae56381ab8eee09ca0d4c22b079906160d48185835605a2064c0c9030b0d4456340c9819206164fb81858a9a2b5a064c0c9030b1ddc5634129824210ea064cabb01932b34064cac9019304a4064c3e901932b1c064c17501931234064c0c9030b06940c2c087030b0a2c15140c99592032656680c99576032622080c988fa032624b80c9878e03262b880c98522032606481d680730fbc01cc3e90073013c01cc03915c105d63b98175957605d60c2817585d605d6561817589e605d616e8175959205d61758175958605d62798175958e05d636e817582ea0ca64fc832980ae0ca61d3832986ea2b52175cac905d72b1c175c6dd05d70694220426586522b2a0bacac902eb2b1c0bac6dd02eb27e40bacabb02eb0a440bac28b02eb17e40bacacd02eb11fc064c7d71511021e56380879592021e5618087810e032606680c9819205d65608174810f021c132c26506e9021e56180879592021e56a808786fa021e04382eb81920bae2e78ac082eb1b8c220408795aa021e043817593aa2b1a043cad5010f2b1c043cac9010f2aec043c777010f021c0baca2702eb2b0c0bac2dd02eb0d1c0ba40878eee021e56480879586021e4fb808795ae021e04680878b9e021e560808785d6021e565808785ba021e043839987560d1a175c3150769021e56480878b9e021e560808793ee021e56b8087811a021e3bb80879586021e55d808785ba021e08780878a8e021e1a3808781b6021e15680878732021e17580878a9a021e043859486eb2b0c1bac375085f2b04217c05505b90dd6563837595920dd637183758eee0dd655d837583d20dd62178375951a0dd651f853884cb2b24132cac704cb1ddc132c9eb04cb0dd4132c51d04c90dd6561837586ea2b22263c3ef098f0efc26345af8b5e059a2e7cac70b9f1b8c2e7c56f074d119e4ac8466885f13e4217c1510aed0eee17783bb92be0eee54083bb951a0eee22883bb885e1442132c26515850dd61dd82dc85131dec23e4127810a049e1ba81279592049e0458127810a049e1448127824e2b021d3c3a7158d052622281498292173e06b85fc874f27541d345bb82c61212267c4cf081914fe56a853f8a7e16ee00085bb9cba16ee72985bb82da16ee73485bb897e16ee74285ba88b7059c22dc5dd08b5089e0cf85ce81230244113440d881a089a263ca43098f1ffc5534007800e131a2e6ce670b9b3a040f645c994922a0a2e3c04b15c115965258a8284173954105c3f304170fc4105ce6d04170674105c5d904170004105ce510ac907b61e981ec827704ec105c5cd0415171656785c58d56126a2e1c2290b8720ec2e1c10102f10176105805c8b7334142dccac70b73349c2dcc3810b7316fc2dcc5670ae912f626084bd82d212f62ef840a880b1014563417982f20b62202c51d09790a064c28aa483db087c0f6c21d03db3c0c0f6c267036f0ff40dbc1b703d90876202828083db08742e4418d831a07b22b6c5c703d90e260c68388898b171c1c4408f811e34520dac08f1a2506be2b68d12833306640d7413b827606d210fc21f0b7107b60f685c287130e242e141eb83d617121c3c3870b890b5626282d48ae715cc56741b183622b2229ac9f70a690ce619c8ac888cf24a423343af875e2b52280c501158516fe68f85bf83aa34722d3cd910b4f343c3024239896a08e2001cef10007000c77945738d46126a292c5250ae512ee73684bb8a7e397a200c4010b4d067e0cf85be847312ec11c45fb83c617ee2e983828bd339942f445df863e05b2292c18f052730f4149cc3f0527177c149c5fb02cd08462ba838280470a4c011c023042112de61e84b7987e12de30084b68807180c2df4083924e020a000c40300030004292c5251d050c7656b831d9d1a0c72286c4130a190c4e045831289ff13fc303c1670c0f30f4303c619187d181669381e68977181425d4083929e020a2e7c4190b9d180e1fa819e8bff3d0420545fd93de17f64fe816a8bf32b3c2fcc76d03ad099636a826588fe099616e826581a60992115c26900f3292c543406f80de01e603c815684030804115431d863a05b205cc9f70b1d02de05b80b981721282278c58f15ad077e0ef84f08bcb17940da450d8442143628681668bef05f42fbc179093517d614581508be703e42f9caa50be72a8c2f9ca410be728cc0b3412795ae049e2eb812683fb254c0fe45cd83f617362c181ee8b9714cc06843ff87fe16e22bac199036910265638409939e102618a8456874b1404561426d85d209b20d2c409034b06941d2c3a515ad14e623f8539958e14e622b853988b214e6069851c86ef0ddc567427384e62b3a27acd1f09eb072468e4409834a1026566840995ae102656784098b2210260be84098d661532139cab304e50f3e1e7853884a313d42e5421b956215d20d0c4090343086c0d041a58b9a069612881a48be30894114419b8336) (ReplayFast.packedGroup 6 0x6ae13481ab951206ae0ef81ab954a06ae09081ab858606ae09a83ae82b32b340acc43b02b310dc0acc10702b305d40acc1ab02b313e40acc26902b305ac0acc1590437214c10dc85b0437292410dcae304371cdc10dc65f092508461938aca82f30c2416e41138056044e55e81138172044e2fb8113824e044e0eb8113822605e614581798bea05e617781798a2a05e61cd810e82532b24094c02b0253058c094c0b902532af4094c149025317dc094c12702530324094c2ad02531b94094c6e302530f1c094c4d102530814094cac102530a44094c49b0253075c094cacd02531c64094c71702530424094cad5025305e4094c425025308bc094c0b7025301e4094c1d9025313f4094c94f02532644094c269025304a410d41d9802a07660e881d98172076606481d9824e076601581d9957a07660a481d98bee076656581d9884a076620f81d9837a07660b181d983b2084616e8211821e0846029821181be08461a1817a816f2b3405bc785016f02dc23e41d98522076656681d995ae178a0e8c1d103b3071c257417b893a05ee2a1817b88da05ee0e380de82f300540bccac902f300ac0bcc16302f313440bcc3c702f31b940bccacd02f305240bccabd02f3126c0bcc29102f31b540bcc49f02f305e40bdc4fd02f7290c0bdc2c3050105e6565817989720bda065cac901970214065cac101971b8c065c08d0197032c56b40198932006624f801980320af20b1c24702c7114c0b1c45109e105263ff8acc81872b04061c5d701871ebc061c0c3088d032e1b080cb8856032e56a80cb82e2032a093cac9024f033426b41138172044e0158113957a044e35581138452044e14585c281af292406bca4b0891032e56a80cb8116032e04680cb810a032e56b80cb9582032e4a980cb91aa032e2b780cb9082032e27380cb88aa032e22280cb8872032e4f780cb81ae136a064c02b01930324065c2250197088c1bb40c98056032635980c9959203260d280c9957a032606480cb82f21102064cac901930694064c02b01932af4064c0c901970a2c065c0cb02272a04089c24702270f1c22040cb9592032e4a980cb95ae032e2c28440819300ac064cabd01931acc064c49b01932b343ff40b9805602e656180b98172032611280c984460dda05ccac7017302e4064c02b01932b0c064c6b301932b24064c1a5019301bc064cad501930054064c4510193152c56e40b9958e02e601580b9958602e635980b9959202e60d280b980de02e656a80b9805602e600a80b995ba02e621580b9855e02e656b80b98b1e02e6123854a80df2b0c037c92b0a9d00ae56e802b956600ae064802b842200ae0bd802b817200ae1d4802b87d200ae015806f892201be112806f87de01be289806f95aa01be0ec806f959201be111806f8a3201be114806f83ae01be254806f8f4601be253806f88fe01be066806f834a01be33a806f8f6201be03780cb874a2b2a064c291017100ae108802b822600ae065802b89e600ae05c802b894e00ae0bd802b8a9a00ae56b802b875200ae125802b845600ae1f7802b8a2600ae56a802b958e00ae064802b8056043a065c2110197044c065cac901970764065c0b901970ea4065c17b01971534065cad70197092c065c373019713cc065ca0101970fa4065c35d0197144c065cad501972b1c065c76d019705c4065c51901971024065c75701970eec065c0cb024f0cfc093c16302d5044e56381139592044e0ec81138172044e08981278f46049e0668127894e049e12581278456049e108812782f6049e2a6812795ae049e1d4812787de049e289812795aa049e06481278056043a089c0b902271144089c24b02270844089c17b02270ea4089c3e902270d74089c54d02272b5c089c51302272b54089c1d902272b24089c511022712a4089c36102270cc4089cac702272b04089c113024f1104093c28f024f15bc093c841024f0334093c2ef024f1154093c439024f022c0a4411395ae044e56a811386c2044e19881139582044e42081138762044e2b781138226049e09382a384060a8e0ff82a381520a8e01d84ae84970a4405c422b83b208ae564822b834a1102108cac904230764108cac3042306943d141d9958e076605c81d988a2076614881d99592076612581d9878e076611281d984e62b320bcc45102f30a440bccac902f3092c0bcc5f1078d02e656380b995ba02e656680b9817205e60bd81798a9a05e656b85e2817302e40bccad702f315340bcc18102f305f40bccacd0b3502e655980b9817205e6215817995aa05e65648179958605e62bc8179834a05e61b0817988fa05e623381798b5605e65668179958605e656a81798f0a05e65258179862e05e60b3817986ce05e6091848882bb0f540aec38502bb368c0aec1e302bb0d8c10841579596055e3fc8157949208da064cac901930574064c1570193021414740b9956602e656680b9817203260bd80c98a9a032656b85e28173005405cc0b90193088c064c43301932b5c064c32f0b5502e656180b9802a02e605c80c9844a032621980c995ae178a05ccac90173069405cc1d90173075c05cc4b101732b5c05cc47d01731f5c2d540878f0614da00acabb002b2b2400ac087002b2b1c00ac777002b005405ccac30173069405cc4410173021c05cc17d0171021e06480879576))))) (q (q (q (ReplayFast.packedGroup 6 0x560648015802a00660b18019810a0066065801982a200661e38019958200660f4801985ba00660878019818600660068019811a006624c8019810a00665608019807e006624f801980a200661ae801980fe006603b80199592006626580198882006601a80198bde006637d8019826600662f9801988de006600c804181be01060718041890e010618082f6807f2b5c01fc08b007f08c401fc84b07ad00d6046803595ae00d62fe803582d600d612d803582be2a32016c017005b2b24016c02d006b1b7401ac065159900b600b802d805a00d6564803584a62b32016cac9005b0054016c02b005b058c016c017005b2af4016c0b9005b0524016c5f7005b049c016c0c9005b0ab4016c6e5005b1b54016c6e3005b0f1c016c4d1005b0814016cac1005b0a44016c49b005b075c016c435005b2b34016c69f005b1adc016c76b005b1c64016c717005b1c34016c77b005b11f4016c035005b15ac016c599005b0994016c0b5005b09a4016ca87005b0534016c0d7005b05ac016c107005b0414016c195005b0514016c469005b10ac016c411005b0154016c0a5005b010c016c2e5005900d656680358ef600d601f8035958200d60848034807f2b3401fc4fd007f290c01fc1f90af500d656680358ef600d623e8035958200d625c803585ee00d620f8035884a00d60e88035837a00d61178035816e00d601f803586ba00d624e80358a8600d62368035814600d60208035808600d601a804780a6011e025804782f6011e5708047856e095201fcad5007f2b3401fc07902b1005e0158017957a005e0a48017802e00fe112803f8446075a00bc017007f02e401fcacb007f00ac01fcabd007f2b2401fc149007f17dc01fc127007f032401fc015007f058c01fcb05007f01dc01fc07f007f032c01fc499007f127c01fc3c7007f014401fc10f007f037c01fc04d007f11bc01fc049007f11d401fcacd007f0b6c01fc301007f073c23f40178056005e55e80178292005e00b803f844a00fe11181d6802f02e400bc02b002f2af400bc149002f17dc00bc127002f005c01fc76d007f20ec01fc6ab007f00fc023c2ef008f0cbc023c4f9008f07f4023c3b3150d00fe015803f957a00fe0a4803f802e00fe14585f8802f02e400bc02b002f2af400bc149002f17dc00bc127002f005400bc163002f005c01fc425007f2b3401fc03f008f07fc023c203008f16dc023c03b008f12bc023c1d5008f290c023c493008f0f8c283403f825200fe015803f957a00fe0a4803f802e00fe566803f885600fe56a803f852200fe145803f867200fe1d0803f888200fe24d803f80f200fe01f804789fa011e5218047929e011e4c88047930a011e13480479512011e0ef8047954a011e0a180478242011e0a58047875e011e09a816a807f00ac01fc149007f2af401fc28b007f126c01fc69f007f005c01fc42b007f2b5401fc291007f04a401fc0b9007f17dc01fcacd007f0e8401fc079007f10d401fc441007f0ce401fc361007f032401fcacb007f044c01fc775007f1dac01fc03f008f0d74023c047013b0c5404ec437013b04d404eca891485011e215804795aa011e1b080478bee011e0938047862a056201fcacb007f12e401fc02b007f2af401fcac9007f052401fc28b007f005401fc017007f10ac01fcad5007f126c01fc291007f04a401fc0b9007f17dc01fcacd007f0e8401fc079007f11fc01fc787007f109401fc361007f058c01fc127007f127401fc275007f011c01fc03f013b2b0404ec1e9013b211c04ec99f086d00fe237803f88da00fe565803f86e200fe102803f807e02760e3809d849a027606f808380a602b2023c45d008f2b2c023c4b9008f00ac023c149008f2b24023cabd008f0a2c023c49b008f1a7c023c017008f10ac023cad5008f0a44023c129008f02e4023c5f7008f2b34023c3a1008f01e4023c47f008f1e1c023c435008f1104023c339008f1094023c361008f0324023c113008f1dd4023c76b008f049c023c04701072b04041c1e90107020c04ec1a9013b115404ec159013b06ec04ec991013b261c04ec24d013b053404ec175013b03b404ec16b013b051c2354047802e011e015804782c6011e1b8804783b2081200bc129002f2b2c00bc179002f2b3400bc015002f00ac00bc163002f127c00bc203002f011c00bc499002f014400bc0b9002f2af400bc149002f17dc00bc127002f032400bc09d002f2b5400bc10f002f0d6400bc109002f037c00bcac1002f005c0adc29902b5027600a809d805602760b1809d84060276052809d83fe027655e809d817202760a4809d8bee0276093809d82a2027624f809d813a06265218189951a06260c481ab88662b5a0c4c02b03132b240c4c17103130ce40c4ca4303132af40c4c5fd03130b0c0c4c1950313050c0c4c2db031306140c4c11d0313259c0c4c3cd158102760ff809d8406027601d809d893e027625c809d84ea027604e845e82f300540bcc02b02f3058c0bcc29102f32b340bcc17903132b540c4c18903572b5c2f14179829205e60158179957a05e61458179893605e60948179888205e61d08179959a05e619c8179852205e600a817982c605e624c817986ba05e624f8179817205e62fb8179824e05e6064817980f205e60bc81ab842206ae27e81ab948606ae4a781ab930a) (ReplayFast.packedGroup 6 0x5ee564817b959a05ee0bd81e98df60b8a036c13100db0a34036c3cb00db2b0c036c1fd00db0404036c06d03d316b455a406d826201b6146806d879601b6561806d831601b60f4806d85ee01b60fe806d847e01b6066806d80da094e11182538722094e1058253809a094e29082538142094e0ed82538582094e15f80e88417114424f40cb819604c20d7c015191504c600a8ac4803306bc00cc4c5003334ac00cc3870033366c00ccd9700330f8400cc3f50033067c00cc38b00330fdc00cc3e70033105c00ccd9100330f6c00cc019041500fe0da803f898a00fe1c5803f9b3200fe1fb803f87ce00fe0cc803f9a1e00fe696803f83d600fe6ca803f87c200fe1fa803f833e00fe20c803f87b200fe1f9803f807e04c60ce81318aea04c60b681318262094e2ec82538ba6094e0ae83f082cb015c0b24181819a06060d2810e822b0ab408ac6dd022b1b8c08ac55d052d00c65608031861600c60188114802b00540c0cacf0303088c0c04251834a11020c0c01503032b3c0c0c28b03030604128c015059d092e0c580c283d70e1c0f5c1eb049734dc125c52b1a4d080e066815881971a8c065c24b019502f610180bd817a0bfa065cacd0195092e3bb8ac68463151456441b1834a06c635181b1891606c60d88231950e08c63f28acc83630a340d8cacd03631f542b9412980ba06c204acacd012b1dec04ac80f04e101be561806f834a01ba049c78508f901ae111806a81030254040c093010312bc040c08102531144094c223053502ae1c480ab892a02ae10080ab81a202ae0cc80ab811e02ae69580ab870e02ae6cd80ab815604a668881299a4e04a60f381299b2e04a61f0812987ea04a60cf8129871604a61fb812987ce04a61c1812983c604a66c9812987b604a61f98129833a04a672b8129882a04a6024812982ba04a6094822b815608ae1c1822b83c608ae0f7822b841a08ae1b18da282ef0a9c0bbc177043d089e2158adc843f088c16c421d848e0876229821d89ca2a0205bcac7016f02dc10ecacd0ffd02de56480b7802a02de22880b7958602de0d280b782fa02de41d80b7893602de16580b7816e07da10dc125087d084656e821189720846186841a840705f4101c18b088507f611180b883f31e1c566416588ae059622c8165828205920fbcac903ef069422041f1956a20ea0f4c0cd03d30f2c08741b19d0206820afc15f0b7506a60d281b0813b33bc04ec09d19e104c60978131826202920a8ce5302a105260a48ac480571754015415985122b22074cacb01d32b34074c80f0575035e0b1815880a3035c565404180a20102042c085035100ae074802a83c3130c5624043808614120efc32b1585021e0438ac883b3094c56441d78202075e3ff82d6839f0ab4220400783aa001a0ddc18b05b1005e2df8017863e005a0dccad703733a2c0dcc4b502b106de0808182834b176c0d2c1a5158905760cc815d8b4e05720d9c35703670d3c0d9cad5036707dc56b41ab959206ae2ed808683430f4c0d0c21f034306dc0d040078392001a0b0c16104e106a604581a9811206a60848ad683370c3c0cdc2cd062506263b68ac682ff2b0c0bfc015066505ee564817b959a05ee144817b8b6605ee331817b8ad2140a0bccacf02f30a34130417595ae05d674685de82c707c40b1c20102c733e40b1cd0f02c70e040b1c57502c7172c566415b9caa056e726815b9cda17a20acc1af02b307c40acc20102b333e40accd0f02b334b40acc56d02b336640acc3df02b307ac0accd9502b30f640acc21702b3067c0acc1e702b336440acc3d502b308540acc5b50ba1054673581519cd205461b68e4c829705f41814149959a05260158149884e05264a6816680572b34015c0bf005706e4015c1a30055051e1508147831607820a2c0cd028b176c16e40779a3e01de68e80778a5601de39880779a6e01da094c1fb0253084c0cd412795ae049e1a5812682130424562412795ae049e1d182f28227039c1c741098346147a065c7ff01972acc41d40b7958602de11280b78e2e02de08580b785fe02de22180b7819602da083c95f0b45041656b810592be112a076c1210911038e0b8823681972b14065c95d0197177422540c9958a03264a68284818713e4061c9570187257c061c41d15ad02e60c582d8816f046405d408d802a0236562808d92be023656b808d869e023205ac9ef0b9102b61de80ad87ba0e92052c17f158d02760d98ac6811b0054046cac5011b05f4294407f959a01fe0d1807f82ce01fe525849280cb019403fcae100ff0d6c03fc3c1093901e618c848880ef079c03bc2510a7d01961a4806588da1272028cb4700a30d04028c3c907dd01061f5804187920102024ce570975011e56480478dca1e8a021cac700871b54021c6e5080901061a0804195c201061e283ea807f0f9c113403583ca00d607c83ee805b0444016c11f087d00ae3c284708033315c00ccac300330f5400cc3850033368c00cc1e300330d9400cc5e50705005e73f80178706005e1ff801783c6005e10e801783de005e781801783f6005e00b8266802b2b7400ac015158d005e1fe801780ba39ea00ac02b002b2af400ac149002b005400bc225002f088c0eb40158292005600b8015805a00565828015811600560158015957a00565648015817200562fb8015824e)) (q (ReplayFast.packedGroup 6 0x7fc032c55b00cb022c032cad700cb0194037c31900df00e4037c4ab00df1224037c3b9065d019600a806589260196536844c80970754025c1c9095d01160988045959a01162f38045958201162f680458baa0116137804583460116042804594a201160ff8045892601160ea8184808701b4021c043008b107c56e40438022010e415804388a2010e14680438446010e0228043822a010e56b80438086012e0bd802680870054021c13100870044021c77700870114021c11500872b5c021c29900872b04021c18900870a34021c22300871144021c1ad008701d4021cacd00871c34021c10b008706f4021c037008720b4021c82b0087032c021c06d00870d84021c1a500871754021c5ed00872b0c021cadd0087161c021c4a7008710ac021c043017101160988045959a01160de8045853201165608045888201161d0804583ee01160ec8045959601160228adc800f001c24940459586011601b8045802201163bb8045905a01160c4804581960116228804580da01161b08045851a01161118045894e0116215804583a2011605c80438262010e56a80438446010e06680438722010e56180438bda010e16480438302010e2558043874a010e16e804381ca010e06d8043800a010e029804395c2010e13780438086011619783b880870d24021c49d008716dc021c249008711cc021c089008703e4021cad7008703b45514037826200de00880378eee00de41680378eea00de3b58037905600de0c48037819600de228803780da00de1b08037851a00de1118037806e010e04c80438532010e5608043866e010e021804595ba01161138045894e01162698045810201160e88045959a0116022804b834a012e561804b8096019623f806583b201965658065854201965658065837a0196146806585aa01960c38065899201961888065849e0196051806582d20196214806581be019627083ce809704c4025c5ed00971754025cacd00972b54025c28d00970cdc025c6e500971c5c025c1ad00970454025c79b009708bc025c08500972b5c025c079094101161468045888201160d380458e2e01160dd844280870044021c82d008720ac021c0cb00870a34021c0390087010c022cac3008b0694022c1a705a9010e56e80438262010e0218045802201163bb8045828e01165658045905a011601c804588a201160c48045844601161468045806e011614c80459582011619b804580da011604c8045810201160e8804581720116119804582ee01160de8045819a01160d2804584aa0192021c13100870044021c1890087088c021c28d00870a64021cac1008701b4021c777008720ac021c043008b2b54022c927008b2b74022c06f008b2484022c04500970ac456b40458262011600a804588a201160088045844601161468045959a0116415804592aa01160f08045856a01160858045800a011623f804583b20116565804585420842021c42b15b900e60c580b6806f0edc01bc011006f20b401bc0370073062c05b4037860200de00880378eee00de0c48037819600de2288037851a00de1118037843e00de13180378a2e00de290803784fa00de2a08037959600de11680378a2200de2a480378f6e00de37d803795aa00de01b803987462b5a01bc131006f2b3401bc171006f038c01bc5fd006f0a3c01bc157006f057c01bc33d006f054c23b4027802a009e225802782161102008cac9002304c4008c06d00230d84008c25b002305f4008c6a3002305fc008c011004f1b74132401184b600460bf8011851a00460f880118262004614c80119582004612980119596004612d801182fe0046351801182fa004600880278096009e16e802784062b32008c13100230a64008cac10023088c008c45100230a34008c06d00230d84008c25b002305f4008c6a3002305fc008c1fd00230994008c2e700230224008cad7002301f4008c33700230044013c10b004f1b94013c2fb004f00dc013c045004f094c013cacb004f1aa4013c699004f081c013c039004f13e4013c349004f0fac013c0270087016c021c05700870154021c55700871274021c04304cf2b54133c32504cf27b41af42538262094e0fe825384b6094e0bf82538d46094e0be82538532094e560825388a2094e036825386c2094e14682538446094e129826785f6099e14f826781ca099e10782678296099e1638267809e099e13282678dba081a132c44104cb0d1c1904207855a081e173820780fa081a12dc0cb04b720ec559423382b22b320fec13103fb032c0fec6ab03fb2af441d40cb9042032e0658ac883e3062c10f40cb819607c608081f180da07c656e81f1851a07c611981f183fa2b0a0bdc95f0261032e14680cb88a2032e11180cb8216032e15680cb8dba032e0ff80cb8dc6032e56080cb8112032e56b80cb819605ee561817b851a05ee080825281970054065c1310197257c0fa406d82f601b6146806d80da032e3bb80cb83e2032e0fe80cb81962b0a0f8c10103e101b600a806d826201b60bd806d80da096e220825b851a096e111825b8966096e228825b95ae096e085825b92be112a12ac04b05b9094e0c5821e83d309fc0f4c395098d05ee098817b82fe05ee146817b83fa05ee17b817b860205ee0be817b8d4605ee14c817b958205ee17d817b847e05ee098817b9596) (q (ReplayFast.packedGroup 6 0xe403acac300eb29ac03ac01100eb2b2403ac09900eb04dc03ac1ad00eb1b5403ac07501db01f4076c08901db2b5c076c5fd01db0654076c1bd01db2b34076c3fb01db2b2c076c7ff01db126c076c28101db05f4076c2fb0187083c061c57f01bd02661438099811a0266076809995aa0266061809881db091c076c54b01db27dc09340c3811a030e53a80c38022030e0be80c28133023404cca750133004404cc0990187126c061cacd0ffd02660468099850e02661238099866e026604c80c3818a2b5a04cc08d013329d404cc03901332b0c04ccac90133110404cc099018711fc061ca6b018727bc061c9fd01872b34061c783018708bc061c42d0187124c061c81d04c90236566808d802202362c8808d811a030e22080c38182030e55981c0811b0234061c0ed0187030c0f4cacd03d32acc0f4ca43151907065218a8c81db2b34076cab301db0044154408d959a0236559808d80220236154808d958e0236566808d95660236008808d95920236144808d89460236386808d811a03b656580ed8b3203b63bd80ed830603b60fe847c811b2acc046c039011b2b0c046cac7011b2b24046c011011b0a24046c4a3011b1ddc046c0c5011b2b5c046c0cb011b0a1c046c451011b152c046cad5011b0234076c71901db1c5c076c17d01db1b8c076cac101db2b34076c2fb01db083c076c2c501db10c4076c1c101db20f4076c36f01db10a4076c00501db07a4076c20301db045c0764289959a1ffa062c17d018b032c21040ad958602b606280ad878602b625380ac850f088c143c225050f2b34139428595920a16566828586d60a1604c81588497292c54340199a1e00663028018835f2b3c0d7c189045100660d78018807f06bc01f413189de04c2115c24b026102ae0d780aa835706bc115415d835e05720cdc1ab0261005600a819a836f06dc09841b9835e06e2083c1070261052600a8148805700ac0984109802a0422064c0150191035e09880d7835e035a0a2c1450261058e0988163835e058a03fc07f0261052e0a58130850706bc2dc42818b8a04c213dc1af0ae906660d78198840306bc100427785da04c212fc25f026109d6147813083e707cc098426f850604c2135c45b026105560aa813084d300542aa41f5802a07d2007c00f026103f60d780fc84b3005412c4183830604c2133c5a10261098e13d813084bb1564098425b802a109a12bc01508950956299813084a714bc098412b802a04aa09cc1af027108360d7820c832f06bc0cb41cd839a04c2127c397026108ce1e581308347068c09840fb81f604c2116c2990261036606c8130844f0054166421d802a0ad2108c2b90261081e00a82868407005413b41fd84de04c20f8c58d026107862cb813083ab164c09841d192b604c20e4c015091506ee12e81308363005423d41a78b4a04c20c3c95d026105ee4a3813082ef2554098415f929a04c20abc95f0261051e4ab81308227167c09841058b3a04c2081c6a1026103962f6813081c71a9409840cb8d5604c2061c67702610306339813081771a8c09840b996d204c205bc5d5026102a62f381308133198c09840858ca604c2040c015061d01e600a844c80ef0054225406f88020682036c13100db0054036c0ef02250196098806592ae019655885b0808b158409840438262010e07a80438496010e5418b7e807701d401dc1d10409002e098800b835e002e6d1800b8a66002e24a800b8402002e62c800b9586002e565800b8a4e002e068800b8332002e047800b9a1e002e696800b83d6002e6ca800b87b2002e1f9800b833a002e72e800b9a6e002e262800b8716002e1f2800b87ce002e6cc800b87be002e1fa800b833e002e20c800b95aa002e01f800b87a2002e25f800b814a002e1bc800b82c6002e03b800a80732b2401cc039007704c401dc299158d00e60988039802a00e60d280398d4600e65608039808a00e641d8039893600e60c48039807200ee165803b88fa00ee06181b0807304c401cc6a30073069401cc03b0073010c01cc03900cb0874032c1ad0881011656687fe80870054021c1310087022c021c089020900ee098803b8d4600ee008803b893600ee3ff8acc807304c401cc2250073088c135401180222b1a01bc015006f0bfc01bc119006f02ec01bc10308950046564801180da00460088037884a2b72008c1310023004401bc189006f114401bc28d006f088c01bc03700730cdc01cc299158100de0218037806e00e656e8039802a00e60988039802200e64158039831200e6065803988a200e60368039851a00e61118039885600e6025803995aa00e65668039807200ee257803b807601160ff80458116011652180458192011622580458182011612585a08073004401cc82b0073114401cc28d0073088c01cc0a90073144401cc4f9004d00de0988037808600de0088037905a00de4158037831200de065803788a200de0368037851a00de1118037834a00de2f38037958600de560803795ba00de20f8037959a00de0228037809600de01b8039855a00e60c2803983b200e60548039959600e628880398072095a01bc131006f2b3401bc011006f01b401bc42b006f2b5401bc5e7006f2b0401bc03700cb20b4032c77500cb1dac032c82b00cb0624032c0cb00cb1144032c36100cb0a34032c22300cb) (ReplayFast.packedGroup 6 0x21e04380d7820e035e11180d781ae04f662b813d8c5e04f6318813d86f604f6123813d915204f6457813d8bfa04f62a5813d887a04f609e843681af01e406bc1cb01af051406bce0301af00e406bcdc901af04b406bc33501af125406bc20101af2b3406bcd0501af06d406bc4c501af0e2c06bc0ef01af039c06bc0ff01af06ec06bc25b01af038c06bcd8901af366406bc3f701af0f9c06bc08501af292c06bc17d01af025406bcda301af0f7c06bc3f501af067c06bc04f01af088c06bc29501af124c06bc51b01af003c06bcac701af011c06bceff01af06bc06bc0b301af3a2c06bc37b01af075406bc08b01af292c06bc08501af12d406bc0ef01af03fc06bc1bb01af039c06bc41301af091c06bc9ef01af228406bc20501af029406bc47901af1cc406bc0d702cb25dc25b4149834a01b20a2c039028b2b240a2cacd028b02140a2c14b028b2b0c0a2ca4b028b03bc0a2c0ff028b06ec0a2c0e7028b209c0a2c82d028b20bc0a2c18b028b09c40a2c37b028b02d40a2c149028b05140b2c79b02cb27f40b241cb959e072e0768ab2829702ec0a5407980f2072e0428acc834f2b1c0d3cd0502b905866828d0e80f301e45644099834e0266077809981fe02660dd809981ce02660e5809880f3069c03cc0ef00f303fc03cc1bb00f301e40b0c1b102c305f40b0c0cd02c306940b0cac302c30b740b0c05702c3010c0b0c1d91599010e56380438dba010e0c48042825b03bc096c0ff025b06ec096cd37025b069c096cac9025b07a4096c189025b07d4096cac3025b04b40b0c07902c306c40b0c17d02c303340b0cac702c31b740b0c2dd02c3015c0b0c161068d04b6096820b8416083e077820f81fe083e0dd820f94022a0a105c02515b907a669b81e9959a076656781d983b207a607781e981fe07a607381e9813207a60be858a83b303bc0ecc0ff03b306ec0ecc28d03b32b340ecca010ac9072e05c81b0838305f40e0c0bb059d046608c81c1822e09f2070c0e701c303840e0cac9038307f423e40f581ea2a0a021c4590087010c13c4187955e00e20b0c04308b105666878d2c829b2b2c0a6c77b029b058411b414b834a089a0a0cacf02830c6c0a0cb350a7504de5618137807604de0c582fa807300e456640ed80722b32027c415009f1064027c36d1ca900e60278039959200e601c80ed959e03b656e80ed958e03b60768137826e0506561814183e605060d281419596050623e81418462050626c814182ae05060c3814182ce05060a0814b85a2052e18d814b84a6052e080814b865e052e1dc814b95aa052e0e5858082832b5c0a0cac702832b0c0a0c1a5028305f40a0c141017904de01c8137959e04de11584d881db00e4076c223159d030656780c183160c6a01ccadd007303b401ccac9007300e4060cacb01831dec060c1d901830564060c7f90183052c060c0c1026f120409bca81026f053409bcac7026f04dc11a40398072070656181c181da070606581c182fa07060e081e9958e07a611681e9958207a617d81e981d607a606d81e989f610720e0cad70bc503b607681c195ae178a076c0ed0b2105062308ac281a713fc069c29301a716f45654097812e0b8204cc1a702110236112808d84e62b32021c1c100870504021c71100870d84021cac9008711fc021c0d3008713b4021c25100870264021cac300872b04021c1e900872b5c021c08d0087274c021c4f700872acc021c043159d07a60ab81e983d2097a101c223086507a65bf8a82838307340e0cac303832b740e0c02503832b3c0e0c28d09c506f655481bd96f22a82004c363001106be0af81af810a06c20d6c15f0ac906a60d48ac8832b0ab4128414b9592052e012814b82b2052e02781fc8287035c20541339de604ce1df8ef0824f009456e40ed802203b626e80ed89f203b60a380ed869e03b601c80ed858e2b0a06fc3ed01bf17ec0f7400980122b2a062cf41018b103c062c52d099d02b628080ad80be157a04ccac901331bac04cc0a90881023656a808d85be023602a808d86960b4a03ac27b0b05013e0af824a8037034400dc27b00370e0c00dc1e3003707bc00dc001003707ec00dc05d003717ac00dce81003707b400dc4e90037006c09c403b81d600ee214803b861600ee1d6826c804b0044012c08d004b29d4012c0250077280401dc1af0077031456b4025959a00960088025804a00ee0628590804b01d4012cacd004b143c012c509004b0234012ca75004b00e4012ca6b004b0a1c012cad7004b27dc012cac7004b08b4012c339004b2b04012c5fd004b0264012c17d004b032c012c14b004b0a14012c3e9004b2b2c012c0250077082c01dc4df007702b401dc13300771ffc1a94025811a009653a802580ea0096566802595ae009604c802582fa00962878025819600961f4802586b600960a58025809e00965358025850a00965658025807200965638025845a0096560802585f6009619c80258bfa00960ca8025801e00965618025848e00961438025884a009601d80258ffe009606f8025837a00961028025804a03b613f80ed877e050a012c2fb004b2b0c012c32d004b10a4012c02506dd02660088099959a164203ac07501332b0404cc22d158d01d6563807580ea02662528099884a123a03ac28700eb023403ac24700eb0cdc03aca7500eb)))) (q (q (ReplayFast.packedGroup 6 0x10e56b80438842010e0af8043949600e2010c15f00432b0c010c03b00432b34010cac90043002c010cad700430014010c02100872b04021c1df00870164021c04300af0bec02bcacf00af10a402bc39d00af2b0c02bc00b00af2b5c02bc34f058d00ee566803b82f600ee01d80579496015e01c8057959e015e0c480578196015e55e822880772b2401dcacd007705ec01dc02100772b0401dc0850077015c01dcac30077002c01dcad70077001401dcadd007700ec17d40218152008202cc57d00b3016456a4057834a015e07181c8807303d40764021820a008604281b080232b0c008c079021d002e008800b80160086567802181da2aca008c00b00232b3c008c02515b9002e564800b801600465668011851a0046008802181de008607f80218376008600f802184460b3a00fc0e7003f03bc00fc17d003f062c00f400b8446002e0058021828a00867b780219592008601c8021959a00867af80218042015e206805786fe015e5578057959a015e7a080578816015e79c80579e6e015e54880579426015e0c180578f06015e2fe837a80430c6c010c2a1004305f4010c149018d002e046800b955e002e056800b959a002e564800b8042002e560800b80ae002e0058087889e021e1a78087810e02661468099844602661558099811202662ad8099813616da043c0ad010f2b34043c00b010f015c043c08701330e8c04cc09901670b1c561408781de021e07f80878376021e04380b3959a02ce04280b394a202ce07380b381f202ce23c80b3801602ce45180b380ae02ce00280b3821202ce0d880b382fa02ce05c80b3819a02ce56180b380f2043a056c057015b030c56e408d80ae023604680ad959e02b60128adc811b2b34046ca51011b03bc046c0ff011b06ec046ca8d011b015c046c011011b002c046c0e7011b03bc046c0ff011b22d4046c223011b0424046c28d011b05f41674057959a015e05680579592015e00580579162015e4558057916a015e077805781fe015e002805781ce015e0848057835e015e010805782fa015e0d280579582015e0468057869e015e29a805786c2015a056c37b1599021e0058087810e02b605980ad818e02b604680ad86f62b32046c8b5011b03bc046c0ff011b039c046c08d015b05f4056c1091599023604680ad959202b64fb80ad848e02b61a780ad893202b61b080ad916202b645580ad800a02b602b80ad958202b60108acc80af2b0c02bc1df00af0bec02bc4ad00af015c056caf3015b036c056c437015b02b406bc99901d9031e0a280c79586031e0c5808e816702cc063cadd0187009456740b3810e02ce00580b3800a02ce56e80b3959202ce09b80b3958202ce0108acc810f021c5644099810a0262043c0ef010f03fc043c1bb010f0694043cacd010f0214043c0870167052c059c17d011f2b3c047c2b3043d021e073808781de096a03cc23f06190086077802181fe00860dd8021810a02ca00fcac3003f069412d400b95ba002e005801f803e00861468021804a2b3a00fc00b003f2b2400fc01f00432b34010c0ef004303fc010c1bb0043039c010c25b00430694010cac30043138c010c0110b21007e005801f9592007e077801f81fe007e0dd801f800a007e0be801f8b16007e065801f82fe007e05d801f803e008668f80219a3a00860e98021838600865668021810a00860598021958200860ef802185f6008602980c2803f002c00fc079003f05f400fc58b003f004400fce01003f2b2400fcd89003f04b400fc335003f125400fc201003f02ec00fcc59003f05fc00fc527003f034400fc199003f023c00fc4c5003f366400fc209003f058400fcd2d003f0e1c00fcd95003f0f8400fc219003f0f9c00fc0cb003f3bfc00fc08d003f114400fce8b003f12d400fc0ef003f03fc00fc1bb003f039c00fc413003f001400fcd27003f079c00fcd91003f0f6c00fc217003f067c00fc04f003f021c00fc215003f067400fc16d003f176400fc3f1003f084c00fcdcb003f021400fcac7003f341400fc1ab003f02cc00fcac1003f101c00fc1df003f008400fc01f03fd02ce08980b3815206c2043c335010f1254043c201010f3164043c527010f03440d3400b9592002e0e5800b828a002e701800b825a002e077800b81fe002e0dd800b866a002e24a800b8402002e073800b8826002e01c800b959a002e6e4800b810a002e525800b9a0a002e0da800b898a002e1c5800b8016021e0d280879586021e62c80878a4e021e06880878332021e0b080879a5a021e0f580879b36021e1fb808787ce021e1bd8087816a021e4fe8087814a021e0b1808783ce021e6cb808787c2021e1fa8087833e021e0278087812a021e55880879b46021e77f80879b1206e2005c1cb001701e4005c145001700e4005cacd00172b74005c08700170dec005cacd001706bc005c0ef0017039c005c0ff001706ec005c25b001702cc005c08b001705f4005cd0500172b1c005ca4b00170214005cdc90017380c005ce8b0017104c005c2470017088c005c9fd001727dc005c8a100170b3c005c295001711e4005cd8900170194005c00f0017124c005c26f0017031c005ceff00170814005c54b00171cc4005408781de021e07380878396021e566808781fe021e0dd808784b6021e0d7808795ba021e56380879496) (ReplayFast.packedGroup 6 0x290c013c119004f03a4013c0ab004f2b1c013c1f7004f042c013c07b004f009c016cad7005b06ec016c1d1005b00b408bc465022f045c10d4133959204ce0568133820204ce0e08133948604ce0f98133959604ce0028133823204ce074812d84ce2b1a08ccac9005502ae2f080aa80af031c16e40179ebe005e02b80168033015c00c4025804a0b3a060c0250181023e012808e807b015c01e404b8232012a00fc01f009500e601c804a818b3d7c062412b804a0b5a032c065009500fe02b803e80d701ac02540bd817a012a094c1b70095049e111804a823f00940bc411d83ae012a08dc0570bb104560aa804a822700942c54111837e012a07ec05701f90406080804a821b015c09c41099ebe0dfa082c057027503ee02b81fa81f30b1c02540f581f6012a079c223009503c6111804a81df0a5c02540e9804a0982073c2a50095035e111804a81ab05cc02540cb966a012a064c1910095031e0c5804a81870a7402540bb853e012a05cc2a1009502ce01282d0815b009416b40ab838a012a046c28d009501be02b806f9ca201be734806f9c9a01be732806f9d0201be104806f811a01be20b806f9a0a01be563806f807601be0f1806f810a01be0f7806f809201be0ad806f83f601be742806f871a01ba016c02d015704ac0b3409d851a012a04dc4a715b902662128adc812b05345664037806e110a048c057012308641f3408d80ae02361f283e6810f1254100408580ae100a041c0570b8101c60668071834a0432034cac900d30094034c04b00d301c4034c08f00d30404034c07900d300ac034c0d300d3104c034c16700d303e4034c03500d30794034c19300d30474034c11f00d3046c034c11100d33bfc034c3eb00d30914034c069010709f42064071804a01c6025807182ae01c626a8071851a00e2034c02500d33d7c034c04b00d3015c034c35d00d33914034cad700d3055c034ce8b00d32b34034c25500d31254034c20100d33724034cd8900d30824034cd3700d30d5c034c4d500d32b54034c28d00d33dbc034c10700d30dfc034cf4100d33414034c1b500d300ec034c4c500d30fd4034cd9900d3067c034c3f700d33954034c3e700d30fe4034c17100d30094034c04b00d31354034c28d00d32b54034c27500d3023c034c06900e310ec038c36100e3273c038c2f700e302d4038c50300e30944038c5a9069901a60128069809601a602b806989aa01a614680699a0a01a613a80699b1201a602c80698af201a62558069860a01a662c806980e201a673a806988fa01a605a80698ef601a63c18069814a01a66d18069881e050a018c24500630fa4018c069006300c427d407981de01e60738079800a01e603c8aca80ff28cc03c400b99e2002e0058cee8037015c00dce8d0037362400dc4950037080400dc1b5003734ac00dc3870037365400dc3d9003733e400dcd0f0037349c00dc1e70037364400dc3d50037085400dc19d0037012400dc15100373a1400dc4010037394c00dc3890037366400dc20900370f8400dc21900370f9c00dc04f0037006c03fc52500fb04cc18e407b855a01ee371807b8dba148a03ccacd00f3203c1374057804a380a025cacf004b2acc012c0ed004b009456e4017802e024200cc4950033080400cc0a5003305ac00cccf900330fb400c404383b6010e06a80e8805703dc015403b836a00ee262803b9b3200ee1ef803b87c200ee6d1803b9b2a00ee1b1803b870e00ee67c815880471254011c201004713d4011c01d0047008c0ae402186b6008603e808280171c04005c4cd15c50016005800595ae00165648005800a008656e8021804a00865678021958e008608a802195920086010803b958600ee0d2844080432b74010c00500430094010cacf00430a342714005959a001656e800581da00165598005807600164d080059dfe00160be800594960016042800582be00167b7800580420016564800580160016746800595ae001607f800581ce00162098005866a0016002804381de010e56780439c06010e0a08043811e010e20680438202010e14e8043853e010e1228043955e010e6e48043812a010e03f80438406010e7af80439b46010e025804388a6010e1a780438446010e2158043884a010e20f804386fe010e24e80438a7a010e72e804380b6010e07980438086015e07880578852015e03d805795860652021cd1d00872abc021c45300873d04021cd89008734dc021c181008713ac021c20500870ab4021c1f7007b125401ec201007b341401ec1b5007b131401ecd99007b0f7c01ec3f5007b067c01ecd2b007b0e1c01ecd95007b0f6401ec3f3007b067401ec049007b082401ec3f7007b0f9c01ec04f007b2b1c01ecc59007b0bec01ec0d1007b069c01ec3f1007b176401ec4bd007b054401ec09d007b00f4021ce8500870774021c401008704e4021c0ab0087065c094403b82be00ee564803b801600ee56b803b800a00ee036803b819a00ee0d2803b956600ee567803b803e00ee1d2803b873a00ee558841c80432b34010c021007705f401dc03b00870324021c755035900ee01d8043824e2b3a01dcacd0077008401dc17d00772b2401dc03b00870694036403b804200ee0c58ac280432b34010cac90043008401dc1a5007700ec021cacf008702ec036403b8076010e56680438016)) (q (ReplayFast.packedGroup 6 0x63c00ac093002b104c00aca43002b055c00ac02f002b003c00ac013002b316400ac171002b033c00ac0c7002b3bfc00ac063002b017c00ac255002b021c00acd05002b06d400ac40d002b3dbc00ac107002b038c00aca83002b02d400ac109002b046400ac057002b3d0400acd37002b17f400ac0f3002b029400ac10f002b3a2c00ac055002b102c00ac08f002b131400ac03b002b0fb400ac553002b33e400ace5d002b050400acdc9002b01e400acd0f002b024400ac085002b059c00acd2d002b07ac00ac417002b395400aca2f002b050c00ace6d002b05ac00ac001002b090400ac23f002b03f400ac2f90a61004e5638013804e004e05680138336004e2bc801382ae004e52180138126004e541801383e6004e05a80138bfa004e5658013885a004e002801384d6004e18b8344801f2b1c007cac3001f0734007cac3001f009c007c033001f290c007c157001f00bc007ceff001f063c007c0d7001f0054007c00f0027091c541400f9586003e00f800f8206003e013800f82ae003e009800f958e003e2bc800f8336003e056800f98ae003e0b8800f8082003e131800f801e00960d18025824600962448025885a02d2007ce8b001f34dc007c00d001f1034007c027001f3dbc007c109001f2b1c007c19b001f0524007c047001f103c007ca43001f041c007cf41001f102c007c157001f02b4007ce5d001f3414007c255001f021c007c24f001f00dc007c0d3001f0cec007c0d1001f368c007c025001f01a4007c553001f003c01fcef3007f372401fc493007f081401fc03f008b1cc411c4041948601060a480418c4201060228041924a010601b804182ce0106077804188e201062a980be806f290c03c401f958e007e561801f8af2007e0a4801f844e007e022844280272b1c009c17d00270324009c01f0027004c18b4015958e00560a48015806600560b88015805e00561ce8015869e0056174801588a600561f4801580f6005600a8037808a0322019cac7006700bc019c18f00672b5c019c39d00670d3c019c0f900670fa4019cac3006705f4019c149006715e4019c06d006700dc019c0bd0067022c019c0d900672b04019c45305e900be563802f82e600be0178033824e047a017cab101d9004e07b801381fe0572006c00d0027004c017cac7005f00bc019c47d00670564019cacb006702e40bf402f958600be0b9802f815a2b52009cac7002703c4009c14900272b0c009c0c700270304009c0b3002703a4009c10100272b2c009c15900270394009c00d002711fc009c09d0027052c009c147002704a4009c051002708ec009ca830027053c242400d958e00360bd800d95820036049800d83020036565800d82b200360f9800d88fa0036561800d88fe0036070800d819a0036063800d855a00360a5800d83120036080800d81ce003602b800d85f6003602c800d801a004e02a801380a6004e04a80138602004e17b80138306004e09080138096004e1b08013818e004e560801388d2004e24480138876004e56b801386ba004e04480138082004e04b80138066004e009802e8307060c0b34095959602560ac809586d202560d18094831306040c4cacb031307cc0c4cac30313031c0474181812606060028181817206060bf818195860606056818195aa060609d818182fa023a0bfc0c7011d05ee563822c826f04dc56441339b1204ca085cd89021504ee1338ac8825b04b456440239b12008a015c02b159101fe03f8ac880f301e4564403b9b1200ea037cd8900dd01c60388ac8812304ec04840179b12005a00ccd89003100f66c4803c812b0254564404b80962b2200fc01f159100fe6c4803e82f3119c564417384ee2b220b8c275159103f66c480fc82db05c4564416b846e2b220b2c259159104366c4810c820b3624082415f9b1207ba0aec21d1591056e0fc8ac882b31dec56441558f062b22064c0c9159105363718ac882971b9456440e581ca2b220a4c1a5159102a60548ac8828b36246c841439b1236520a0cd891b3103be3c28ac881bf362406fc05d01bf399406fc0fb01bf037c7264039839a00e601c80ef81de2b0a05bcab101d9024e5648093816e024a09ecac9027b09a409ec20703f904ee6c4820882733d0409cc09f097904de371813781520bf2099c2550267021c099c3e1026700ec099cd99026734dc099c52b031904661a7811989f603e208bc069022f00d408bc1e5022f090c56b410b87e2042e109810b9b96042e12a820c81df031c09840e381da038e5bf8038815b009c056c187015b02b4071c1a5159102b605680e38bc2038e01380e381da038e1ab80e38222038e23e80e38102038e56b80e382ae038e11380e3959a038e3f28a82815b1784056c357015b009c056c0ed015b0444056c17d015b094c056ca8316fd009e0138acc8103035c040c5e1055d01ee0be807b81c60fa2016c0c70aed009e013802d855a07da013c02d004f009c077402d958e0732013c08d004f00b4013c0d7004d00b6045802d811a00b6119802d805a01ee040807b82fa044a016c7e3005b08cc23e4027815a009e08080278382009e22880278466009e013802d817200b6565802d959200b63bd802d835200b6242802d821600b65368256804f04cc013cad5004f2b24013c0ad004f0404013c451004f0704013c233004f) (q (ReplayFast.packedGroup 6 0xe00580038126000e09d800382fa000e0c380038262000e5418003848e000e06580038aa6000e2bc8003862e000e13180038292000e0238003881e000e00380039b92000e05680039cba000e69b80039dfe000e00780039a0a000e12a80038006004e0b38013822e004e09280139542004e21180138586004e00c8013893e004e04c853080230004008cac30023035c008c00b0023290c008c11d00230704008c02b0259000606380008017294403c4001801e000656380018002002e0a4800b804e002e521800b800a002e0f9800b83ee002e0c3800b81da002e23e800b845a002e565800b855a002e558800b82b6002e560800b81ae002e047800b8176002e061800b8026002e010800b8262002e56b800b9506002e229800b8906002e1a7800b848a002e2a8800b80e6002e24e800b813e002e04c800b8852002e051800b80b6002e053800b82d2002e126800b838e002e2e38030800b2b1c0e640018002001600a8005811a044a000c001000b01940894001801a000669b8001958e0006682800184aa00060438001836a000662c800180220006293800181a200060cc800182c20006696800183d600060a18001826600066e48001810a00062628001828200060488001809e000600780019dfe00060bf8001800a000617d800181d6000606d8001885200061208001847a000611f800189d2000612480019b460006677800185f2000617b8001860e00061ec800182c6000613d80019cba0006041800183ce00060a2800187aa00061f8800182360006000800b8016005e08c8ad680172b1c005c16d001704fc005c007001702340894007881a001e7b78007830e001e2ff810880030124000c15100033a14000c001000f3414003cac7000f01f4003c221000f05b406f4005802200160bf8005820200160068005958e001677f80059a6e0016521800581260016682800584aa00160438005836a001662c80058a4e00160688005833200160b080059a5a00160f580058286001609980059b9200160428005898a00160a08005812200160278005801e00162068005958200160b880058152001612e800595ae0016746800588fa00166d18005848a00160aa800587b20016041800580920016000800581ae00161a7800588420016098800588a6001607c80059ede00160c3800581da001654180058726001608480059e8200160408005813e001624c80058852001672e8005813200160878005850600160f38005828a00161ea800587e2001608d800582a20016742800588020016002800799e2001e13d8007802e001e0b4800789ea001e1c1800783c6001e0af800781f6001e02e80079d02001e003800b9de6002e274800b951e002e014800b9e72002e0ee800b8816002e08681ec800f0954003c087000f3414003c1b5000f0344003c199000f0584003cd2d000f07ac003c143000f2b1c003cac1000f0974003cda3000f0f64003c083000f0544003c27b000f0e0c003c1e3000f057c003c0fb000f0174003ce81000f04cc003c085000f0124003ce85000f1004003ce53000f3bfc003c4c5000f0504003c091000f013c003c5eb000f01bc003c1a1000f390c003c10d000f019c003c1dd000f00a427d4005801a00165638005821e00160b8800595ae00161a7800588a6001606b8005893a001604f80059e8200162068005884200167b780058212001612280059582001612e80059b46001674680058ade00160a680058152001677f80059a6e00166e4800598b2001612a8005800a001e2058007818a001e79c80078982001e0978007826a001e2c48007951e001e06e8007942a001e27a800782de001e045800783c2001e7798007807a001e0578007840a001e1088006800b2b1c002c171000b3a34002cd05000b0954002c087000b06d4002c0d1000b0664002c161000b34b4002c1eb000b050c002c133000b0214002cac1000b0974002cda3000b0f64002c083000b0124002c283000b079c002c145000b0f54002c3f1000b046c002c151000b3a14002c401000b394c002cad7000b114c002c34f000b035c002c4c5000b0504002c091000b013c002c001000b15bc002c14d000b02a4002ceff000b0014005c00f00171434005c84500170d54005c16f00170784005c1f10017002c00fc5eb003f05d400fc139003f03ec00fc567003f13d400fc07502bd002e12a800b810e002e682800b836a002e068800b8332002e0b0800b9a5a002e0f5800b8286002e563800b9582002e12e800b9b46002e1ec800b8106002e0a8800b8266002e042800b898a002e0a0800b8122002e027800b8092002e000800b9dfe002e779800b89d2002e4bf800b9302002e014800b8016007e058801f83ba007e68f801f821a007e08285cc802b2b1c00aca430071004656380119596004609b801195820046407801182b20046521801188fe0046070801185f600460a5801180fe0252007cac7001f00cc007c16d001f290c007c02f001f003c008c013002305c4008c0cf0023031c008c18f0023024c008c33900230054008c39f00230fa4008c0350023004400fcacb003f01fc00fc00d003f2b2c00fc80f003f056400fcac7003f05ac00fc15315410046063801180c2004604d80118022007e247801f892202ca00ac00d002b2b1c00ac033002b05b400ac40f002b) (ReplayFast.packedGroup 4 0x159a0006521800180060006557800181da0006000800595aa001605680059586001606b811e80070034001c00100072b54001c003000b02dc002c0ad000b2b0c002c0d7000b0234002c06b000b04ac002c04d000b0404002c081000b158c002c113000b03d4002cad7000b0c04002c0a1000b0354002c177000b06f4002c165000b118c002cac1000b0614002c055000b0454002c13d000b01dc002c193000b01c4002c23f0085000e000800395aa000e05680039586000e016800389f2000e06b800386ae000e05580039506000e2f0855080030034000cd0500032b1c000c2550003021c000c00f00030004001cac30007315c001c17300070524001c0270007066c001ceff00070014001ca430007011c001cd37000702b4001c40f000700ec001ce5d00070044001c0cb00073724001c00b00070214001c093000708b4001c1f30007061c001c0ed0007001c001c1cf000704ec001c31700072b04001cda3000705f4001c13100072a0c001c2470007000c004c179001306cc004cad700130444004c0730013120c004c09900131494004c50b00130024009c53100270074009c0230027006c009c10b0235000e00680038002000e5618003804e000e5218003958e000e0b980038336000e00280038022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0xa110000000000000110000000000000100020002010000000510210000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0xa110000000000000110000000000000100020002010000000510210000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0xa110000000000000110000000000000100020002010000000510210000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [40, 45, 52, 56, 58, 88, 97, 113, 128, 184, 188, 244, 248, 253, 255] 0xa110000000000000110000000000000100020002010000000510210000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 44 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 43) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 43 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 122 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 127 ≠ false
    have hv : Q7.OrbitH7.ext p d 127 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

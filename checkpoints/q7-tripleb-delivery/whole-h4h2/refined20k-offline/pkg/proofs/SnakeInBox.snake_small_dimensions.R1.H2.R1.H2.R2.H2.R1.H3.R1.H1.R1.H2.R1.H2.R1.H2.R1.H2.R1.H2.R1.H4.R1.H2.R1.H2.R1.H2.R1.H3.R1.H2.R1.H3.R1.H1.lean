import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1d239c54869)) (.fork (leaf 0x1d21e434865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd4da2246)) (leaf 0x3542e8570ac1562884502a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x14227c1081f)) (.fork (leaf 0x16a2744a893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10760740c)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434839) (leaf 0x148860))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xeddd4254)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xb5563234)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x10218428821) (leaf 0x11f637270)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x2023c4768e9)) (.fork (leaf 0x10a16f) (leaf 0x146685286))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe0dba372)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1be33c4f88f)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x6a054)) (.fork (leaf 0x13623445883) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfc5f13e0)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11f88e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x13d8ca)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 24 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 1 4 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 31 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfa1b43284d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xdbdb035e)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xbe15c27847)) (.fork (leaf 0x1422644b889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10ce12422)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1021fc3783f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf55e3258)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x11d80a)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x126e46274)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf21d432855) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc6250)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x19222424809)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f86e))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x1025fd260)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcd593242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13f84e)) (leaf 0x1ee39c53867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 19 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 33 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1d61ec35863) (leaf 0x13de74282))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd85a9248)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x7e0ec1782b)) (.fork (leaf 0x13e2644b893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x10a60d264)) (leaf 0x38c3986b0c818e30843046)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0xf61ac2d83b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf15db256)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xb956b236)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12363f272)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1e61d439863) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe3dc037e)) (leaf 0x16e2d459833))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ea3945a8a5)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x114e2226a)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x168eca592))) (.fork (.fork (leaf 0xae15429813) (leaf 0xff5f725e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2702e03c03906c0d014018) (leaf 0x120890)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 11 4 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 25 6 (by decide))⟩,(low h 99 [100, 97, 107, 115, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 18 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 20, 12, 60, 92] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1de3ac7386f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1438d6))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdedb624c)) (leaf 0x3b85f0b015e2a85308e))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x20238440861)) (.fork (leaf 0x17627c4e89b) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1348b8)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x5)) (.fork (leaf 0x18628c41803) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xf95eb25a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x11e88c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c848)) (leaf 0x1151dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1fa3d4728d5)) (.fork (leaf 0xee1cc33837) (leaf 0x15069928c))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe9dcc252)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb155b2b4)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x11b62f26e)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x13a2540e815)) (.fork (leaf 0x1a228448889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xea15422815) (leaf 0x131832)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13866927e)) (leaf 0x1f23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 0 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 30 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f63b4758ab)) (.fork (leaf 0xf61b435863) (leaf 0x13be704de))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xd65a5348)) (leaf 0x1da2c45682d))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xde19c17827)) (.fork (leaf 0x1aa2744c895) (leaf 0x1538f6))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x10960b264)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ee3cc738b7)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0x12b826)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x11b806)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xce19431843) (leaf 0x12163b272)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee3d479873)) (.fork (leaf 0x1021c434851) (leaf 0x148689288))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe2dbe37a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x14227c4e89b)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x113e2026a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x610a212422843084)) (.fork (leaf 0x15623c45883) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x102151) (leaf 0x12f8ae)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc758730c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x130e5a27a)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 117 [118, 125, 85] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 10 7 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 32 3 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 0 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e23bc758e7)) (.fork (leaf 0xfa1b42682d) (leaf 0x14267d284))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722844c889) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10de14426)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x14622c41803) (leaf 0x14b866))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xf75e725a)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc05792f0)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x128e4a276)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10c175) (leaf 0x14685c))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe7dc838e)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1de3ac678cb)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13783e)) (leaf 0x1b235469855)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0xda1341680d)) (.fork (leaf 0x19e27c4780f) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1035ff260)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xcf597242)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x13766727e)) (leaf 0x3d8770e81ce38853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 20 3 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 4 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 106 [105, 108, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xda1ac3284d) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10ca17) (leaf 0x12581a)) (leaf 0x1622bc5582f))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x20230440841)) (.fork (leaf 0x1ae27c4b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x133836)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021f43d875) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12c8a8)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbc5712e0)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x125643274)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1e61cc31833) (leaf 0x1458da))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1288a0)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1da3ac568ab)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13683c)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x18620c21803)) (.fork (leaf 0x15a2744680d) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xb615429813) (leaf 0x1005f93f0)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xcb58f240)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde19c23827) (leaf 0x13466127c)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 4 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 37 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1de1bc3382f) (leaf 0x145683286))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdfdb836e)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x2023e440879)) (.fork (leaf 0x17627c4d88b) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x5602c)) (.fork (leaf 0x15226444809) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xfb5ef25c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc3d802fe)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12ce52278)) (leaf 0x1fe37c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ee1dc33837) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12a824)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xb355f2bc)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x1388c0)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1a625c49883) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x105e04406)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd2d9e33a)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x139e6c280)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 27 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 0 7 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d239454869)) (.fork (leaf 0x1d21a432829) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd5da4246)) (leaf 0x1171ab))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x15a29416825)) (.fork (leaf 0x1aa2d44a893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x1328b4)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xee5d53a8)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xb6565234)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x139842)) (leaf 0x1ee3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x2023c4768b1)) (.fork (leaf 0x1021c437851) (leaf 0x144858))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe25bd24e)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ba3544e895)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1358ba)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x73066)) (.fork (leaf 0x19623445883) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfcdf23e2)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xc6d8623e)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12fe5827a)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 10 6 (by decide))⟩,(bitC h 20 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(prev h 17 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 1 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 36 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da3ac5686d)) (.fork (leaf 0xda1942682d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdc5b1360)) (leaf 0x1de2bc4782f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22644b889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10d613424)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x10ea1b)) (.fork (leaf 0x20220430841) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x12d82a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xbf57723a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x13b8c6)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ea1d432855) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe75c738c)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1ea3946a8c5)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x11862926c)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xba1340e80d)) (.fork (leaf 0x19e27c4788b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x102dfe260)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xce595242)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x136e6627e)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 4 3 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 29 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 23 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 38 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1d61ac3182b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd95ab248)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0x10ae0e264)) (leaf 0x19231c62889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x102a03) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf25dd256)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xba56d236)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13a8c4)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1e61ec39863) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x109147) (leaf 0xe45c1380)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1de39c578a7)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11562326a)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12620c09803)) (.fork (leaf 0x15a2744688b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xb615429843) (leaf 0xffdf825e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xca58d240)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x133e6027c)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 11 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 25 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 18 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 2 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1fe3bc758af)) (.fork (leaf 0xfe1bc3382f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdf5b736c)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xea1cc32863)) (.fork (leaf 0x1762744d893) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619268)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x7)) (.fork (leaf 0x15224444809) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x12e8ac)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc357f23c)) (leaf 0x348390560a814a28842024)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12be50278)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xee19c2b837) (leaf 0x14785e))) (.fork (.fork (leaf 0xd613425843) (leaf 0xeadce252)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xb255d2b8)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11c63126e)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x13e25c0f817)) (.fork (leaf 0x340580a012223846010) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x105603262)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0xd1d9c336)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x140850)) (leaf 0x1d239c728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 13 4 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 5 4 (by decide))⟩,(low h 82 [81, 84, 86, 66, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 0 5 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1d61b43584b) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x124898)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x620bc1682b)) (.fork (leaf 0x1aa2d44e895) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x109e0c264)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xf05d9256)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xb8569236)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xe619431823) (leaf 0x12263d272)) (leaf 0x1ee35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe35bf37c)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x17a2d4568a5)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x11462126a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x640a813024043084)) (.fork (leaf 0x19626c45883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfedf625e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xc8589310)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13e8cc)) (leaf 0x1da39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 2 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 32 5 (by decide))⟩,(up h 107 [99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1de3ac738cf)) (.fork (leaf 0xe21bc3384f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdd5b3364)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xb215c2a853)) (.fork (leaf 0x13e2744d893) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x10e615428)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023fc70881)) (.fork (leaf 0x14624c41803) (leaf 0x160eba296))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xf85e925a)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0xc157b2f4)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x129e4c276)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xf21dc2b837) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1ee3cc6b8d3)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11a62d26e)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xde13c1780f)) (.fork (leaf 0x16224446889) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x103e00260)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x122894)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x137e6827e)) (leaf 0x3d8770e81ce388630a6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 12 7 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 20 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(prev h 4 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 38 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23b4758ad)) (.fork (leaf 0xe21b43284d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdb5af24a)) (leaf 0x15e2ac5382f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xda19426845)) (.fork (leaf 0x16e27c4b817) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10c611266)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1021fc3d86f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xf45e1258)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xbd5732e4)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0xea19431825) (leaf 0x125e44274)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1f23d4798e5)) (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe65c5250)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1f63ac5d8ab)) (leaf 0x1be2fc4f89b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1322240c809)) (.fork (leaf 0x10e18d) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x121812)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x134e6227c)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 12 3 (by decide))⟩,(up h 87 [85, 83, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 3 6 (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 79 [77, 95, 111] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 37 7 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c5786f)) (.fork (leaf 0x2dc3b83f0700de1a82702e) (leaf 0x145e84286))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe05b9370)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc4087f)) (.fork (leaf 0x13a26c4a81d) (leaf 0x2bf))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11161b268)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x5a034)) (.fork (leaf 0x1922a444809) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xfbdf025c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12de54278)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43a859) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xecdd2254)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xb4561234)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x103125) (leaf 0xf616c1d81b)) (.fork (leaf 0x1a626c49883) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x106e06262)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x123896)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a66d4d8)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(low h 55 [56, 53, 63, 39, 23, 119] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 35 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 1 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 1 (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 24 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d239464869)) (.fork (leaf 0x1d21a432849) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd55a3246)) (leaf 0x10d1ab))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a893) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x132834)) (leaf 0x19e324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e42c839) (leaf 0x1488e0))) (.fork (.fork (leaf 0xa213425845) (leaf 0xee5d5254)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xb5d64234)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x2023c4768d1)) (.fork (leaf 0x1021c43786d) (leaf 0x146685508))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x12781e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x17a2d44e895)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c436)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x72064)) (.fork (leaf 0x15623445883) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfcdf225c)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc658523e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12f65727a)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 34] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 1 5 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 6 3 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 36 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfa1b43282d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdc5b124a)) (leaf 0x17e2bc4782f))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xee19c2b847)) (.fork (leaf 0x1722644b889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613266)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f63cc7587b)) (.fork (leaf 0x2022043f861) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf5de4258)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11d88a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13b846)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1d432855) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c7250)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1ee3cc5b8b3)) (leaf 0x1be27c4b81f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1141d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15e27c4788b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1025fd3f8)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcdd94242)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x13666527e)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 19 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 79 [75, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(bitC h 40 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 38 3 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd8daa248)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1622b41882d)) (.fork (leaf 0x16e27c4c897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10a60d418)) (leaf 0x1151c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1161f7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf1ddc256)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xb9d6c236)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a844)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e61ec3b873) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xe45c124e)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x17e2dc578a7)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x114e22442)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x11620c05803)) (.fork (leaf 0x13a2444688b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xff5f73ec)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xc9d8c240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 11 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 18 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 2 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0xde1ac3382f) (leaf 0x144681286))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdf5b724c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd219c32863)) (.fork (leaf 0x13e2744d81b) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x10fe18268)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x85)) (.fork (leaf 0x13224444809) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12e82c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc2d7e23c)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13c8c8)) (leaf 0x1c237c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0xee1cc2b837) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xb613425843) (leaf 0xea5cd252)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xb1d5c2b6)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11be3026e)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412823) (leaf 0xbe15c0f817)) (.fork (leaf 0x1a22c448889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1318b2)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0xd1d9c244)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x1386694d0)) (leaf 0x1d239c728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 13 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(prev h 0 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 30 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 82] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1da3ac658ab)) (.fork (leaf 0x1d61b435863) (leaf 0x141852))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x124818)) (leaf 0x1da2b45288d))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xee19c1b827)) (.fork (leaf 0x1aa2d44c895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x10960b414)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x12b8a6)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xb7d68236)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xce19431823) (leaf 0x121e3c272)) (leaf 0x1ee35c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1f63dc798d3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe35bf24e)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x17e2ec4f89b)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x113e2043e)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d80f) (leaf 0x2402803004003004)) (.fork (leaf 0x15626c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfe5f525e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xc7d8830e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13165b27a)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 2 2 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 4 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 121 [123, 125, 105] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1da1b42682d) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xdd5b324a)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615266)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x18622c41803) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xf7de825a)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xc0d7a2f2)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xea19422825) (leaf 0x12964b276)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xf21dc33857) (leaf 0x1468dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x129822)) (leaf 0x1ea2f45a8a5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1378be)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a224447889) (leaf 0x150870))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1035ff3fc)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x122814)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x1376674cc)) (leaf 0x3d8770e81ce38863066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(inc h 12 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 20 4 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 4 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 38 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e23b4758e5)) (.fork (leaf 0xda1ac2682d) (leaf 0x142854))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x12589a)) (leaf 0x15e2ac5388f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xba15426845)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1338b6)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1021f43a83d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf3de0258)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbcd722e2)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x125643484)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf21d439855) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe5dc4250)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1de3ac578ab)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1368bc)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12222408809)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x130830)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xcbd9031e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x1346614c0)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 19 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 3 5 (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 7 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1de39c678af)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x145683504))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe05b924c)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744d895) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x110e1a432)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x5702e)) (.fork (leaf 0x19226444809) (leaf 0x14c868))) (.fork (.fork (leaf 0xc214426849) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc4581300)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12d653278)) (leaf 0x1be33c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12a8a4)) (leaf 0x1ee2e45b8a7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11a804)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x11de34270)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16626c49883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x106605262)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x123816)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a66d280)) (leaf 0x1f23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(prev h 27 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 31 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3b4758ab)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13be70280))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xd5da4346)) (leaf 0x17a2b45582d))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0dc17827)) (.fork (leaf 0x16a2744c895) (leaf 0x153876))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x108e0a264)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ee3cc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xeedd63aa)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xb6d66234)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1398c2)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1021c437831) (leaf 0x1448d8))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe2dbe24e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc4f897)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11361f26a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x2102202402803004)) (.fork (leaf 0x13623c45883) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x12f82e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xc758723e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x13065927a)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [85, 94, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 6 5 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1da3945686d)) (.fork (leaf 0x1da1b43284d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x9611c21803) (leaf 0xdcdb224a)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xba16c2684b)) (.fork (leaf 0x1722644a889) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14266)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023f4768dd)) (.fork (leaf 0x12622c41803) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12d8aa)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbfd782ee)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x128649276)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x2e83d03e0780ea1c82a034) (leaf 0x14d693524))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1de39c678c7)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x118e2a26c)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x13a2340e80d)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x102dfe3fa)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xced96242)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x136e664ca)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 12 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 4 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 34 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 58 [57, 60, 62, 42, 26, 122] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 23 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(prev h 38 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1d61ec3584b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd9dac248)) (leaf 0x1622bc558a7))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e27c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x10ae0e41a)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023e47b8b9)) (.fork (leaf 0x104a07) (leaf 0x14a864))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x12c828)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbbd702de)) (leaf 0x15629451883)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x124e42274)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1e61ec39833) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x10c147) (leaf 0x128820)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1622bc568ab)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x14620c11803)) (.fork (leaf 0x15a2744888d) (leaf 0x14e86c))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xffdf83ee)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xcad8e240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x133e604be)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(prev h 25 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 3 3 (by decide))⟩,(up h 81 [82, 85, 65] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1de3ac678af)) (.fork (leaf 0xde19c2782f) (leaf 0x144e82502))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x2023c440871)) (.fork (leaf 0x17627c4d893) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110619430)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x87)) (.fork (leaf 0x19224444809) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xfadee25c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc357f2fc)) (leaf 0x1161a5)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12c651278)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ee1dc33857) (leaf 0x1478de))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xeb5cf252)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xb2d5e2ba)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x138840)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xee15c1b817)) (.fork (leaf 0x1a625449883) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x105e04262)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd259d338)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1408d0)) (leaf 0x1d239c72869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 27 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 21 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 5 4 (by decide))⟩,(bitC h 17 1 4 (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 16 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 0 6 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 31 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xd7da8248)) (leaf 0x1da2f45682d))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16a2744a815) (leaf 0x154878))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x109e0c416)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1f61ec3985b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xf0dda256)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xb8d6a236)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x122e3e272)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10110f) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe3dc024e)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1da394568a5)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x114621440)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1962ac45883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xfedf63ea)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x120810)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x132e5e27c)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 11 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 2 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 32 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 0 (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 37 3 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1de3ac738af)) (.fork (leaf 0xe21bc3382f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x12681c)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1b235c2c857)) (.fork (leaf 0x13e2744d88b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x134838)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023f470881)) (.fork (leaf 0x18624c41803) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf8dea25a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11e80c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12a64d276)) (leaf 0x3b83f0700dd1b43506605c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1f23d4728b5)) (.fork (leaf 0xee1cc33857) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe95cb252)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb0d5a2b2)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11ae2e26e)) (leaf 0x1aa34c4a855)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xba1540e815)) (.fork (leaf 0x1a224446889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x103e003fe)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd0d9a244)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x137e684ce)) (leaf 0x1e23a4738e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 0 2 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xe21b42682d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdbdb024a)) (leaf 0x17e2bc5582f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xea1942a845)) (.fork (leaf 0x13225c4a889) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12266)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1021fc3d85f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xf4de2258)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xbdd742e6)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x126645274)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23d4798d5)) (.fork (leaf 0xea1cc32855) (leaf 0x14c691520))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe65c5388)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1722dc5a8b3)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x15222414809)) (.fork (leaf 0x19e27c4888f) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x121892)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x134e624c2)) (leaf 0x1ee39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 12 4 (by decide))⟩,(up h 87 [85, 95, 23] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 19 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 3 7 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x114a27)) (.fork (leaf 0x2dc3b83f0700de1a83304e) (leaf 0x145e84506))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe0dba24c)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2744d81d) (leaf 0x63e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x5b036)) (.fork (leaf 0x11e23445883) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfbdf03de)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11f80e)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13d84a)) (leaf 0x2023846e8a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1021e43a839) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xed5d3254)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xb4d62234)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x11ee36270)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1422741081d)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x152874))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x107607262)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd45a1246)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x13ae6e280)) (leaf 0x1d239c64869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(conC h 9 (by decide))⟩,⟨(low h 55 [56, 53, 51, 63, 39, 119] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 17 4 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 1 3 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 31 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 24 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169433786c10d8e23422c2c73b12ce1cfa2b9c86910da0bda2b1c96110b109d613a84448ab7020c0d945438b8a167a2a0c8bf037a242c0dc453f91821de41e0877c8a7b0b6416a84448a6f0ac415b84488a5334bc69f44b189622e42293c4b1171d14962588b8c8a4712c45c5452189622e2224ec49d1545147e24e8aa08a3b127454f4511893a2a72287c49d153504460888a948a0b044454944fd82222a4227dc111151d13e60888a8c8227044c53b44f7822629d2279c11314e513c60898a7089df044c53744ed8016299a275c4b31429136e2598a1289af12cc50844d38966283a267c26513e512b625689e2899b12b44f044af895e275225ac4af13a5128e4e284b5094626da265c4b51365132645985b4898f22cc26d4253916a094a026c8b50099012e45a804a847f08fc46144c590d2143433c44c3918a221c260c70d0fc512fe1708444897b16fc31744bb8b0a161c46844b997461c3c5d244b1970a00045c344ab94f216c453d416982d222ea02cc29300b20a6a254c9eb13da129628788bc8117147404588be822729ac23f8a6c82232a24545810f821e172c2e688bf02262312087c8bb021e044445f85cf1189128653c890514f5127e5528aa7026b04d409f88b90bda22ea24eca9709062a62133ca5914ae23fc51740c5818a290a005c00b14a6290c24d800b094e12cc5298267140a2854513800b09660994529826714aa28ec51e8a2f1446284c25c8a028937286447d8a1a84cf290c4fd88f513f9002e25d82670966285c2538a09096227e425689e9093e127425084a50952126c0058d3d1a7625e2005c00b130d126e24d8994895312a44cf44a5894a26b2250c4a11379127624e89cc893f12ac4ed42678966129c13284ad095e28ac5168a1b142a281450389fd13ea278c4ea84bd0946127c4da89b71362269413389a2897b27142ad89c0897712cc2538265147e290451784b7144e285450384b993e627ac47889ec896f28bc50c88f9143512d625a89a108f2268a25ac49f134912ce50584811419129e13284b113ed099625984b5094e128c24f89c7139227044da89b71362269413289a2896b12bc4eb44b3895a2792258c4b1095e12ac4ec44b1895a279a257c9cf00062742256c9dd08fa277a255c49d094e272a24ec4a1093a26ea250c4a5094226aa252c4a9094a2672254c4a9095634ec69c89768957002c4c244a98936264a253c49d094626e224ec4a1093a26a2250c4a50942266a252c4a5094e34e469b8974894f002c4c144a589362642251c49d093e269a24ec4a1093a2662250c4a1094634dc69a89728947002c4c044a18936263a24fc49d132e127c2508d331a6225ba250c00b12f9127e24d898a893b127424f8d351a6625c224fc00b12fd12764c6849b916a2622005c8b112f50026004893d00151266004893b0015125e00489390015121e00489370015121600489310015001e00489190015001600288e1000d120e00288df000d120600288dd000d000e00288db000d000600088d9000511fe00088d7000511f600088d5000511e600088d30005114e45b88b31199112645a88b11195111e45988b71191111645888b5118d110e00588af001110a600588ad0011107e453800a881f2114005440d9086002a203c84100150ff63e1800a87f71f0400543f78f7e002a1eec725000d0f26391800687871c8400343c18e3e001a1dfc71b000d0ebe38c8006875b1c5c00343a98e2a001a1d2c6ef00050e8e3768002873f1ba4001439b8dca002a1cac5e3000d0e4e2ef800687031774003437f8bb6001a1bec5d9000d0dee2ea800686f31744003434b8b3a000a179c59b00050bc62cc800285d714a400342e789fa000a172c4fb00050b4e27c8002855b13dc001428b89e2001a144c4ef000d0a1e2668002850b13240014283898e000a140c4c5000509a6261800284cf13040014265897e000a131c007097a0012130c0070976001212fc0070972001212ec007096e001212dc007096a001212cc0070966001212bc0030962000211ec003095e0002115c003095a0002114c00309560002113c00309520002112c003094e0002110c009094a002a10fc0090946002a10ec4a10011086e24f8008841f127400441fd893600220f1c4990011074e241800883a311fc00441c788fa00220d8c447001105d6222800882cb110c004415186fe00220a6c37d001105261bc8008828b09a4002414384ce0012092c2650009048e131800482430984002411f84be001208ec25d0009046e12d80048233096400241178456000208ac229000103f6113800081f7088400440f3843e0022075c21d0011033610d80088197049400240c982460012063c1210009030608f8004813b046c002409b8232001204cc1170009025e08a8004812b0274002409381360012048c0990009023e04b8004811b0254002407581260012039c09100090196047800480c70234002406180ca000202fc06300090176030800480b7017c002405980ba001202bc05b0009015602c800480a7015c002403b80aa0012012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x12143e243b38766230a3ccc47f01d90bd617a88c085f30be446042fb85f6230217fc2ff11810e0e242838285fb0bf4460466788fa019a331c479004d05be0b788ba84d70014135459f8776230a1d8c3b111850ede1db88c2876b0ed446144f387c223121f3c3e71189121e24181268897121c225416b82d622ea0aec15d1171055e0ab88b882a7054c45c415982b222e20adc15b1171135e23f859e836f06dc45f41b9837222fa0dac1b5117d088e0038222837706ec45f44af8cde22f224dc6630cce214a052c4f3014a298452b857f14b102963cc84d71486126c26b8a430f3202942578a35143a134c2c984a9099a12d43b084cb135e239c4d8449b945e28cc24d84ae814b28640528a1a82ab055445c47c79112197437747c3918a11d4462810d04c902ce05b80b308891f0635d850d0a951efe45d810102ee05ca31ccadb0c722b723d2c2cb0b120c0225ec8bb0c6612f23b0c7611385135e26b8a4a8bb31764682479b8bb2340a3ccc4d7149912a625489ee8b27164c4ff4797905220523cac03500be0a523c9c27704f620dc407478d917e022410b81b28c5318a445d478b9056205c206873c8f1333844188ce28f032fd415c8bf68eff2cbc34f8b308ef331143c98c4682430a4c09082948eef190c0ce84530edf0014224476d96d608445b44765967a2cfc5978b311646245c58d47638536239414b46df84760bda369c23b1181166645f8475010206ca2a8c8c10b1214ee46082cb06b60bfa0b8c171117513b60858109117e1b4c45d44dd90c6218446844db918621a443688c104760eca268c8370d8e203a267c8bf011212de23a81b2896722fc28d8598894f17bc2f984468943229426e421184221b7c45f449d9176172431343e38bfa17fc223437d87c62312132c43706f9044e23c84d0822317e42fa8446818b0cc419688ce801712843b1849d022212b4543811309b6133c0058265094e12cc5338a5714d2286425b80c51436296429d89ec818b27cc50380c5143629642a889fc818b28545018a13145228ec0628a4e899f133c51184ed04ce28da26dc4ed04ce136c51d8a51001629a23b1c49f156112865628ac30ec62acc2508ab48ec712b454185050a3e13de24f8aae895b13dc3b184d714a212b426d8a3c8ec7299426b8a4b1486298c52c890114ad135e2568a39146e12dc257c4a3143d12b625184cf1449128e26b87630eca12b4257876109451d9625489f08ec7164c5004761937e13a44e0475596ee001c5bc474f976200145d9474b977e09ec5e0473f98ea1eec63b47319186335c2138cd88bb3176446144999a3e126469044eb9a4e002469444db899e28a42758593094e2812267c4db0e6212a426747318b26280a25ccba5097223141288ba2836706cc45f4725917605ec01f816c8b2727ec04589fc8b1b295c52c85930b1a114a391cbef180630145fa8bf717d224ac5f0472188a61c7e24084488e3b16fc3164717800209cc38b471b8e9e234238cc7370e82137c38884530e8e2342388c7450e211c5e118822c8e2b20544b488108ceb19d445e471399760ffc65e47118e96114a26ac52f09aa134227fc75b0a0613fa2a9c5530a951a26087808b0d1206ca387c52d0a5e111a1cfc39f088d1c0e45e88690ce10fd665d83f519791c0646086ff12d61dfa37fc777118119b633688bc8dfb067c46746fb858a0af4224442b8856016237cc08108911bde5978b310d6222f237ac6c9083e16f2377c85112d6215a25fc2dd097d06f60de88be8ddb20444ad88168dd7221c428411d863e0474192437d849e0f7a1bcc8bb06f20df431446e98af2114a373c29b00b2230c1dd83b30286030422446e582361122371c10b03651b1e394872b088d1b061f783f108911aae05380ab08891a963bc88c08d472094461823b05251a863d187a708a51a5607b85b28c4f189c45d469391860fc407b83b68773230c1f880f707711a3e3048159121e054a346c8c5048e0fbc1f4c3e912120f8a343cb2f039e2cc2342cd0708f634222ecccff1a02176443588c08c5f18bc49f862c8d071fe43fd88d08cff172c428467995c22bda334c57b0afa184a32fc7811181175e45f86db0a2e19842eb464d8802233a320c8bb02e624240b6463d99d6121c676463b988a0cd46234637997632f43ff880108a5189660c8c2c8c3f32042428c828c33342c30c4497892e345230cc4971a2517762ee88c08c2f179c2e285968c27220443d88d08c0f1f9c462456f8ade24fc2b84605913e220436c88aa8bdb1f9c46245e58be2228440a45e38f76139c2e945d78bae22fa2f0c52d09fd177e2f785ca8bbb0bec48f82fc8bb732ec1f98cbc8bb333fc2328d00892f343c24b8d108baf22242e4868e8b971d7c2e545d5913a22aa2e9c569129215aa2e8c6610cbe111a2e7c8a3102d173617384468b971d74223417382e622ea175c2eb06fe114a2e0c62712ae18a22dec547129215122dac70f118916ce1db891f0771071659781c5166116be165835687cb0f9449183e68b5b0e9422345ab892220bc2d3c4931029167610981f084db09c413684448b37230c1d983bb01820fbc224427d91760434219816884eb09f413a4599917e222c347459788fe19642d2859e8b2b04341ef45918cb221a4429458f88fe16942f7859e8b130ccc197844882db05b445d4587917a)) (q (ReplayFast.packedGroup 6 0x207441188d0919732cc66148c98e1a20b43a048c799c210e467148b787d6233a45ac69b0a5522be45788c4842b085446748b3961a2c8a270c4e1106e1cf2457c3eb085e0f9a28ac69b0a2a1a422f4c6bf0bd121e645f8475021a1e32232c87908ca2302056c7510e9a2342054c0a9015a1112456c1b7120e06e22f4c5e90d6d226622f8898915722e40ab890302b922a64608239065e0bfa072c8b9024221d40ab40e381ca038c46745538a06154c3f448a787160e242224295852a247414c48a58d72227e2f886b6830f06040c3858888a3114444c489b9182230c11d83b30b3e03042a841bd917e06ec47b81bc91331194429451981161464191422f845e1f3244bc24d0f99225607b815a835706ac0d48444912700bc439489184661f32442c17702f6162243fc1070f3121de0a9890d02a921d60bb817b089121ce11d842505251b7e46084651186230429e835b0dbd0fa61f488c488cb11944614805917200d40bd815887470e8c3e8480398a2314c31d8c390ff7306c61247f9993632c23fbcc9b1959148e6478c6d0a451fd66248c5a8fe7308461d47f1984230d23decbfb182112e625c8be48f632f445f2475597a22faa3a5c7550e951e7e59a8b488eef2cd45a7476d89f22c7a3b0cb09163d1d3e5848b24893f127c57b4027804e2b4a398cab915a51c860138acc8c7b2ae456645e18bc2201462545e18a42200c61b45218a421fec611452189f61fe460944fb899a1db45fe44cd89721d3c5f344b98972133427d8521173512e625c8bd2899b178426687f716c1178629487f5169514a628787f3166d143e27c87f1164113e627c879f161513e624f876115f1127e053850f15c5029e01384f9159d009e277849f1575003e007800d08f20114136802680cf11f4053806d0346019a282c2c50e921d4c15e8720892b18fc0ca877686ef1d7c280847d0cb614642f042198f7a1ec203bc21900ed09561bb825481d30ddc074405186ee0142164c4950591128e2518504896b128c52384b50e62297a277c4a309de14a452445d98c7a1762403c8070bb1202e31e880a90e3201c405486f99723322436ccb7199121ae65c8cc690cf32dc6634865992a329a42ecc951949212e6328526908f310c62b48459882315a421cc4318a921066208c54907f3064617483397e2301a418cbf3180d20ae5f98c08905314745ee44b196aa12c2413cb57096120965968b4090432cac5a0481f965a2d0a40dcaff162920665808b168017002c577451f80162bb2282ca4709dd128e28284a31441141650e8a348933345c24c44f79a2e346a052c0a515ad132e0528ad4801702940058ad8895b132c55e40a5903213dc28f8505014a12b4542481989962b02406c4cb157d126668c8498892f343424b45d999fa1762405ccfb0bb11e6e67c879a901333dc3cd463d99aa18f2403ccd30c791c6e668871a8e7f333c38d4593999a164a293cc730a4d149663885248c3f31bc30f873f18f5187e30f8c86900b30cc401cc1f0ff7303c3fccbf90edb2f8c3a7c4b9179d14765d0851c8a232e7c28844fd973a13f23a5cb9909f512e6290874b0e9e2e5c25c8ba68e9f1d3c5da474b8e962f0a258cb67096113c65b284f089a72d8c269475596be1332290c7f70a421d545ae876d16d91d563aa8b7a8fef2d1c3facb330fe72c743f8cb070f3f2bd43b0cadf0a1f2b2c27cc49f156d13be52e84b4893f1cc424f850f09f229f452d84ee893f127c5544731948a14a650e8a30895326c425444eb935e12a224cc52909d6126469244eb89d634b2294c5290e621264691473189d634aa31ec63d19d21cc466f463d8c7a33ca38dc71b19ce1cc466e471b8c7a33c22c9c59319ca1cc466d45938c7a33ba293c5270e7e31fa293c61f19151496292873f18f9149630f8c888a47148c39f8c788a47187c642451d8a3a148c25c8bae8a471d3c5de451d8e962f2a288c5110a3a12e45d6451d8e9e2eea288c74b179113f627e851109722eaa288c74f177113f63a58bc689f713ec27e84b9175113f63a78bb689f71d2c5e244b1896213ec3b68b7489f71d545c144f18a4e13c43b68b7289e31d545c044d38a4a134c3b68b7089a71d545bf44cd8a4613343b68b6e899b1d545be44cb899614740528a8109f9132e24f8aac896b12d428884fb09e229fa25ac49f155512a626985930952133425a84cb0ec11c66635836318d11b9634b869b0d3a1a6438c870708a6137c39d87110e3508b6000829b00b21b9411644d5894e1b1c22384e509a91df646085090f3e1df238ec8bb0c661c721ddc8c310da21a436983ba81db11fc1c580f101d913fe23e84fe8fdf11f429684fe8fd711e426a47c588fa021c033469591860fc434a4485890a1e7c3e245d588fa01b41688066801300242ea47e988fa1782302c0090c09169e24885a68a8711fc2a147e794b215fc52b47e5864a248c19347e3811e018c19147d9865223cc19147d78a9225142a7412789060fc4081817701ee049a2d9c5b31185027e240809e8c5718ac45d43df87be2312339c673117919c633888bc8cef19dc45e46918d2222fa316c62d1175185630a88b885ef0bdc46046f180021bc23eac7eb11891f4e3f288c48e4f001439347d18fc623123e7c7e9118914ae240852a8ef71dec46047cd800208b23e5c77d118113d600184f48f93) (q (ReplayFast.packedGroup 6 0x270e3fa8bfe831f2b6c0c78adc915b22b445f42c397ea0b0c5fb492b97ee0b045fa47f597ea24ac5fb44318fea148a0b6c8cf086205f40b649c1995e326464e49bf8bfa203a0aec8b902ba23a40ad446588ca22f24dec5f5105e2052260c82d098126ee098813308891a7641780e18222203a06ec69d01ba038436049b9824a11224dbc8bf16321dfc4dacb23167126ce02a8640936305ec0af40098dc200221f3c687038a233a1efc3df023e0f9a4d7c02d0d5526b601682928ecb2cfc3b28b1916451aae22286ab0cc50fe61fc88ce8dc722fc23a86e28c9b32ec65e87130c9916c659786ad1661066e45c81f702ad065e0cb819b119d03e607c85b1117123ae04286668fff0fcc20188c508921ffc47549ab90d225524d4c1210f2a11224d3c98b19412696462843307bd23be460823905f103d645e80f101ea22e435c84ae85f3230417f88ef05f1268e08381b292ab23044aa823b11852556460836705fd1f4e46287d512aa1f4a4d0c0890649267e32b886910b52676001833f0891266e3d1845291d7000c229416f917605bc47581708d7b20ec26140cd819a03122e6c8b901f205621dec6b90d7a055a1d2c0f707e20ef207cc0f911850a1e14383a50b9919465f08c01179a1ec20d3c651034e22fa4ccc88910a118d645d86d10c69067656d8add032a0674224499786ea2656044831e8dd315dc37449938ae6254611d88c2813b055404e8156928f15b44a3857081a708d414d40d181a2034c46748a39956219c43884971966330c39f88090c32228c4a842f591820bd449682f6909722ec081817702dd201e24184528d4b230443486a48cbf230432f877a895b12ac56488bb11722ad447984ad15a22b92275c4eb100d1c6638c884a8a47323438c85228b2713ac2c9461f8e32187a406c4ab10191d2e469874a89fb234c27e4529895612a42948b4e8a23234c288482991a620a2265c4ab0995264625584ac804f12a42558026814b12ac05245218952234c25585211869133625588d30952133225cc4a90956234c25c476d895612a43b6450f895612a428744fb895212ac46984fb18211c8625484ab0e41263e25484ab0a522d2224fc4ab0952127a053c4ab0952029a277c4ab095213ba133c4ab0952099a27cc4ab095213e4592481b8016206a40cc00b103121c627588708bb313ac2ec480b89d6202a38dc4eb0e351cfe275873e90cb3234432485d991a2172292c7190a49149e38c8c670a4d26366468c90931732346494989888a12fc126831e8b6b1aec2da405782aa015c0ad4987826e04ec2224985918208ec1ad82cb05ed260e47e81f0822714bc2fc8112930317ec268497f91fa253a4bec8b9084a055401b80390b7925ee3b28b0316191ab635786ad08a525e61598383119d16d636b85f70d6d094612885b492ef1d643ad844692eb230416585890bb925ce5fa850517ed25c6016829492df139c41d873692d70ce41a088ce92d309cc13c844492cf1974445885092cb23041ae85dc860f0c1c18481b28aff29642bf8a5692bf28642998a1a9203230460e863b1201256e45f8475021a06d24abc4a90956029c33c849f0c722b22159c2b3056a233a4a9c8bb041604340b8494f8c9e195c45f81a7041607c22d7c35d0b5d21be2758cb5123221bc405873f1263125c404861912a1231e1f1880e8ca3194445e451f89261234377400b8956147c4638ac70f12253c00548c78996002a3c4c8f3156512ae4618a7914f61e2425588bc8f1303e445c44eb8f12231467188c7126112a64a984a909b213aa4a9c8b909d600e425449519a3a12624a7c4ad0149253631c8ab4805704cc015450b9182142c3d386fe85cf0b9c169856884cb0994462489582ee22524a2c8f5115211224a1c88910b510e621c8433102d2486123832f0fb11f3e49087ce927b111c2e3858e8a2b145445f402b8056198a49dc88b10a924e6252850d05f90a262bc82890a9924de2bd857d11a11a96460823f0a1a1a9232fc9450cbd00f6252850d0bb900a6014803d0cc51fa628b87e8926320dc45d47ed8e1a1fb246bc42711851f362bd86c30a9d092e119824a8f5b20dc27387368b73111c08885b911ad0dfe257837f0ce5092e12587cc86d30da43d688c08a8b00bc331428b85160a242a2492f8a36174a2e0c5c1117518a61bd862880d301ec0344921877e1f422c1c69f094516062c1858111a1247e062846105fd24761ef83e7048e032422440838106019a31ac6350c55246e183830507d124666618cc50bb632a4657490f84f209cc45b46f38de61bc2485c2c50521063656d818d15b90f96462810307e20f92483c639159218f2482c23b0521240661284b598723132251c8bd0ce2253433942678946099c25a48ff80de21d247dcbd517d123e656d864515b9131636284c491eb230403783330bb923ce56d817f15b923c66228345188d239e45c844910ea239601888aa91c311d4127831f125e0caa46fcc9d195d237656d864315b9236e5828b0c8d4331143508c4691b310e445d43ed918a06d41f383ed0d820fac0e188ce916f06840d184448d3b0fb445b4691965e1ab459841fb83f607d446745a18b42135a259c88b0a3612cc1bd86908d2f1a5c34e473b8f76139c39d48d7888e168c26b469d8d3a234246acc3d18a101a6034866691a72e4c11f8b94919b) (ReplayFast.packedGroup 6 0xdee1bd83950c0d133630d89fd12be13343de892909f5202e342880b1261269623a89a48eef1ddc2694a69917200dc45c80f114cf10940aa40938daa1924452405d812601744dc4a578a6e0a52518c8bf021a06f207fc0ff01de1e624bdc425052124a63fa8be08d0b1a1449488c51a0e223c68446858d0a22fa494cd0708ee342240cc61b15fa20623b2cb290ec9232e45088568307061c0c180c4909f1a7c0e688be8f9f17ec09788ba85d712bc17586728dff03c443f461b95e2069c57943af917e2c6c593897a875b1cfc28e88ca80b7016c22443a9989a28c2179c61b05c6231441787cf05e60eb446089770bf2213c3c98a57075e0ea452483630dfe22f230dc3ad075e0ea432f43ad859623f41ad8a5714ce0eb4462892906ae09ec41784930d3a1f3c12b870513da1344363861b0e79295e2738a5694cf196c45e4a658926123442c4a63934e32ca4d6c367135929863cf874a89b3136401c88b880cf021c1688066819700e42a3409b8136032c0de4a5f8fe210c23e9c32711ee0ca21d6c3ad07921f4a52ec23b0761296e59781c916612966057812b03ee253a1eec1cd16062cc458689b4875f0ebc1ee87d294af23143dd836d10761c1c3e983c90e7124a6494835694ab21d4529c0f702b129460518356949f257c521857f014d13be4af84ee87872c3c5918a0e87530ea41e187d28e87139c3da8742940f02245034a4d91b22fb237fc50d0dfd292e2228087063d13be2bf84ee949323f41ab4a47806a014c0ac42bf8bfa135a06cc0d9057e0e0a522c05500760a5a1afc35906bd28de03f8a36900f0cfc3d18806932b11d44ca4997849e11d44cb4a41866601fc3f24a3f97ea1bec5fb4a3d98061c8c5fa8bf714222f543a485b11477134c59c8b4c94732fd41fc8bf6946f0d143f24a35859a1112519c0c7089128c630f8c9c925b0c7c49683209447288c4284a2d9202187a490c58912420c9403f844894570a9c1528296903f1d5440f4a29918603dc1f883b0944f03c41d94a2585ee023c17f410b821603b2269c98b09a51d2e4c5874a89e3262c27848279316209a258c98b096113364c584cc8973262c25c44fb931613ea511c96110b1288646084490b1208d417e4a1f89ce20dc3d6874304de0ae414d46e38dc6068445f460f91861114078860e91ff11d40408322900f201c224460f9186229c36085b288bb20b440b40b7917a14343074043816e010c33142fb85fe0bec11a88fe88b7116c22e89fa81c320dc0704a1d865201d418f446f88de11dc42b4a1b90d21d5c42a4a198a621aec35b462784ae08ac45d84e70c4d285e3bc8c3091b72cf43b2877f11b5285635688bc8c8f2b6c3238adc94271a4445e4a1197ea1d4c5fb4a0f96762c0c3b047ff997632f440087fe81f303e445e4a0d800a114a505c8bf041a02660dc809903650306060859e94131b2c2574a07841a06ca4d2c8c5021a2692502c6590cb6111a4a1c64f1285280e17188509403119422f8856884f109c46149ff9176082c09e827c8b1702241b8831e890b162c242498b96b61b2c5ac40a59316029448a8ad0814b0294574491595b62b745648915158d27f660682e318151ffe65d87ff197920f641e882d11890d2e45e865710d2143407c86bb095d0b96172834b088d1136232844d10ad27ee0be8179119d256640b8959101d27e645e88690c9e128a132c8c504ca10dc12789f7926613ca4efc35b04760162307c8bd10d21b1432c89de8c1b183430784ae93eb330c61e8cb318a227744d349f3956a1cc445c8ae515ce23cc563863c93e332a43f08caa93df0d8c3e5462791760444313449d9176139c24e489f91421b54298889e925f22841f186d5122f14c435b4865894a153a412c8c50b9220bc3e847eb84521faa1afc35f119d127645d86db0939142628485770a99062e3da892e8307060c0c585888fd7129c3f5481f97fe1e043284249904a207c5978b31164e2c6c48b8b18802f004400b84bf04920db418f485d90a6258c42c43ed87da22fa38cc71910c9149e293886489fb149c42e44d389a613f2265c4cb15d1262e0528aea90cb262c432451d9316328a288c51111a614745ef491d8a222f6a46cc51117b114966318524907b20f446c46cb8d9622f241ac91d11891b7e12b86c7047e1bc22dac5310b69150643486de84ff22fc23a80810a820254191424b84fe0b5412544c189822312004c835001125562328954935711944d54895912a22e24f6c36d04de0d5a259c4b3117d1cee1b6873a8adb14c4366857b0ad927ae20c8425084e22e42f8871493d30e24126889088cf1194233464b84ae192a1fcc7490df61d4c40343f5997632f41fa83f88fff10143ff402b815600aa3e2c1a301760b843e248b187120b74126871687c3231408d814307c101c625288b100e11cc64068730939f273c45f49e7910e2162210c421083a233a4f2c175119d278e1c783910889278632b885293bf169425749dd98c214924edc0470cc524ee3ab88690c9e24ea4ecc4d90525275e05780c289c71ba42a6411389c6044a4eac2b30535274e462810f105a130a4e8c7a90f91273e1068540939b192c223493d8176199a325c22b044e192c49e40b1816202d422249cb8e3221724e4cbcd17a9271e49582c3119d2716053849f0cf223cc563498d989a187e4c68c5d0c3d)))) (q (q (ReplayFast.packedGroup 6 0xd6c4f7853f10123264000870b07f622e421282ab14562a4c1948a4b0d960d0c07880eb03e10fee39383fb09c202241068a0b03720c9408e8983012a0d0c22481f314f925fe5f0850d0dea203c51784ef13e629bc5868b23179a32a44628ccb14862b145078b4d09a62f545f4897d000e1f3429782e50e161c9c64c82c107ce193455f497d9952231466580ad080e2fdc64c8a9e8e47203c40485bd0e161b0c056872689c320f4462880f11721f3c404870b0e4e00045e68ab5132202945388b11145e13bc4f98a6f075e2d4427888d916362c345918819049212c441488bf1952332c521858d169a134c5ea872317de29b4415883f09c225fc36581f305162b32270ca43107a1c9c20688b9118a203c3e7847b145e10946548ccb117610ec2738441009609545458087088a03c44be86cb03e61384566497d91721094535897d0dea1b0c3094acd8c9a16c455fcabf0df12b2e5978b31138b07244e24ac5945e2ad445c8a430afe12aa561c6690c261ea42a648098cb628140708269101106a609481a894a30dc452849a186e22682515c26f054a28ac14c84d906c616f255dc02f052d250e50885b08d232c6c59c8a0f157616c22c6cb1b156a22e459c8a0f0d22163425541cd965e2cc42d881cd03921dba0ffcb2f166207340e4853682f305e40ff47fd8a3a32ca203ccbb197a1ff420388d0891f231445e894310d2123c4514ac197ea1d345fb479f950e1e7a1d4c3a910dd2afe40f8a72926b0edc49a83b0903f2ad445c881f0e961e7c3b0857f09551a0e5fa8bf714221a0a55ec11112df1c2c4b74abb91ba19e240fcbcd103d2ae6128892c954b20045524ab7954611224a0c50d0af61b0c4a04ab1956a22e445d8ac911e62a523fac8b903ee299a328ca730fea1942557c5c30c4d2a461b88a90955b3114623833b86760d0c4674aab859603143f24a67917200dc53343c98596031419443bf87920efa06fc0df01b91a1662889cb13ba269c3424205840a07c2554cb5109e1291609981311495270e1a287a68d1f00dc53c466380be26e230dcae514dd06560ca868e887b109c40a421d93860872025c83d017a09e430d802f0cc60a5c522804b02ea0144220843c912f25a444b4aa78262042a525c4bf1495034e15880d2954b1fa44c64aa380fe0d141904a93817a2a4a550c27b14f12a7e37c8a9d97fe29ca54dc8690cb6214a54cc03703352a5e44485d10ddd0a9e15282a70ec52a5631e8678952709c430d4197988a311c4ce83430676065a548c085063d205e409895d102d2a3e3a08cbc91d702cc4754a8d8cf22c3a545c11d063e09441294a89948615fc27c4a878cf21d823cdc6690fad18666228c4711e21e9a2c9c5930f3618623dec7b114721ef210ecab5117208745ff493199321be2403cbd717d11e9e3d388068edb0b2c524421d97ea2fdc32882bd0e9218fc10e435f987206c65ff8a73184905960b281b102b508763b6874a81d7057410e81b101d60d7a3b6c76d0f3d18fe56d8add033a120431f46f9986230ac498424386520c9412186f8950b2d342694a838cf22c3c5914a81806a0adc14b4a7f8112282a3b6ca2f148615fc3b64a7d806a0532498cc3d108e200c4e589dd10ce269c6598cc30e7e202a193c96b00f60c9a474c26f12610a6614d88e905311d062018405089107fe0ff81568b4719cc33886cb0e810afe2d185bb057d06a60d486fe928721a44a1499f9142221c4cf4a7b8f621ef253cc3610525278643489e08dcb1b1c3724a77965e213c5984a75800a1ba219cc87b10b1035e03f80d70672027a267ca07117d0f1e1e384ce8e0b2fd40568bf68de71c14379489f8cba227a26bc5c309ad0e562cf83b708ca0e524fec7070e921ce2319c8b90c6616a430a498b958e262c45d44c1898223124f2c02f0a8a058c0ac45bf8e1a16fa4c5c72113151c6e38d880a938b213c224499d91e2112419fcc45067e311a4c5c679129a12aa3f4cc45188e23c44ce86a08a07140c3f446438e161bc21dfc3bf0e4d18fe31f864308a511c623d847110b1257e5978b388c531ba42a544c1911a13021c9c48108a50de61bc866d072618a24a0c7d709b2181e303854a8d931b24469c6c311a1228e327888910a920262de88bb0d9625fa25cc4b90f791d0607c815a8e4f1cf44a087408d071d24229461b805e198c1518296895310c4254863b1835178634187268a47202430c414d85260a5c0a689e48957186c4af89c4895327f44af861b1316148c46984a90956178462d46858d0a228a437c68510dd255e30d895f12ad1ef64fe87bc8a53257c30d8528907f27f441f462593fa1892013c95f004d14864fe895f0c36262c29044b992be186c25c476d92be186c3b6450f92be186c287472192be1c824c7c95f0c36263a24fc95f0c36127a053c95f014d099e4af82668cf3186c33c44f98c36257c27c481b8c36206a005c61b00162bfc58b44978d0a125a30cc6850c3129ce4fe8c1494e3186c57e4a6f8c362bea536c9fd182d29ae26c861102a9032e065829a8dcb1ed427287368d2f1b9438389410f661cf43a3869693ab1c343ea44e185161382065c369019524c61af89d4801f00bc00748258a1a1aec29886e90a9e1f0426c860786d20a4a2dfc88d104913ee0178042872b03e425743818f6a1eb21bdc8c50b7e0dec30383810cd9) (ReplayFast.packedGroup 6 0x22c423a8071121204ac10581670216167c0d98087087501c645c8039091a230c45e84930b2222c403889bb08fa2602038c8b900720ed424688c30926122445884750216167c089835506a609e44b48a4b010e1f141e583d9078a1f940db80b505de02540e9807100ee119a089c039091a0ed445c8493118613842cf8b1b021623f4244820f084a11d40898089041a281c1e389cf03e20f3405a83b703e607442f14113956a2644052881914e22c0c5888249168a12c45e68829145e13bc4f98a6f161a1d945a884f111b22f845f6882b117a2c8c51e8a6d107e2b1c24688b900720ed4249859111fa083c46188b1084a3164286847510d233d441e8ccb158a139c1e1804b169a111425f84d308fa021c5ea86c717d2044c1b1834d06b614fc18f821d07b629cc65582aa82270a4c1ab84d90f76044c2a6839f143d073e45c84250d1e243c1b0803712f607dc1ee819b013a021c0348468829b23f445888b9084a04ac0a6890f03b622dc01786850a89053610588b90256242447e8489041e22c42128475021607c436581f30c8606cc518808712d2111401789e5029a03e40e7468582c6055a0e7c1cf0cd9190e45e864f10aa1a0433944698cc61f9203bc07708d1178e0a7814c8b3f22f4434885c8b1b22ec56488f309991536149802f0a9a094450f454d9496111425f834d0e76021c3e2805905321d4c19187e30f4e0bbc32f421d97fe250c10e452b859614261ad835689c30db41278475084a22c4522810b1526292a247c8b903ee04ac34688e688771114203c9690a890fee12387d887bb22e421281f70d1e29a44b443c98dd21c3c2a643b5917a22fc32782548753210461e86848707091c224432991761b6c55742e58db6178a160c679000a0f740ce42ab918632642ed86f8816b230c2cf89030769003e05a800e854f03e40a942a582521bfa144c8a113c10956249848d10d2214a129c77f163508863cf874a81d732ec65e8637080a100c38f4039807222f4450848d13c100e645e8869091e22fc45c88c3084a00e401b836115420a9c347897b02ea09cc45c81f7107a083c2498a6506a60d5421f880f08f611043e7825514d22a2c074c08712d1039e4628707077e1f5201cc0eb06aa0d4c493826f091a22f4249859115361b1c4348853034e123c45f8a6508f6230c45c883d007202241068a0b0b1606e4192811d04a202541448726807300e43d587a9179a2ad44c880a5103229c45818b1104922d142588829091e28bc27789f314de0ebc5a884f111b203ac1378be117da20ac45e8b1b161a2c8c51e8a6d107e0d541a9892704e620f44628493091a164454d86c7101e173c45f886914ca11ec440887b10a61224107850d19ea22e462c88c31862332c5628a0f169a134c5ea8be901ce1eac3d4883d101e1434462877501d220f40ba897d087e001c22083c904aa094408d825281d32fd44bd8bff09b229cc15287cd0a5e190c17240e7983630a461e884701ce2f845e68a2f09de27cc5378b0d16462b145078b4d09a62f545f487ab0f5220f4363880f0a1a23140ba897d087e25fc2bd844104d209542238a8b0e16022c04086f10e4e0fe43b882aa81cf2fd44bd8bff09b229cc1528c2510061f3461c89dd0a5e0b94293870b0de232643b889a7188e0ea201cc0eb06aa0d4c493826f117220f44628493091a22f42c88a9b0d8e203c3e7886910a6069c24788bf14ca11ec28688c310121c2c39380390112083450581b9064a047404a8288807320f4462848d117a124c2c88a9b0d8e173c075826f101e21a442988b90f9e1434404870b0e4e103464c86f3179a2ad44c880a5103229c45818b1104922d142588829091e28bc27789f314de0ebc5a884f111b22f845f6882b16362c345918a3d14da20fc1aa8353124e09cc2448a6511fa083c67a8c59118632a46658a430b1a2d342698bd517d200e44a480e7107a231440788b90f9e2024385872705821d3427040e797ea25ec5ff84d914e61bd42de86f90d961b0c65d8cbd129e184c4008329107a231440788b90f9e20243858727117e11ec45d843b157a11043d9825501d21384545822105820cb4040897b070600d407343298efa1c42155c6a70a550a9665488c51996101c49842898df6112401a897a807314345178ca9118a22e414485b1103e29cc37c8cbb197a18dc20288010a12141401c897a81d722e441e88c50926123445e859115361b1c40787cf0b9e21a4532888110f6214c244820f179a2d142478ab5132202945388b03162228bc27789f314de0ebc5a884f111b22c6c5868b230a1a33d462c88c3084a206412484b1105222fc0758371069a0db4149829917c213640ba8bed0dea20ac51e872314da1ea441f897e81d722e441e88c50926123445e859115361b1c40787cf0b9e21a442981a7091e22fc532847b110221ec244820f179a2d1455a8991014a29c45818b11145e13bc4f98a6f075e2d4427888d916362c34591850d19ea3164461842510320924258882901d60b2c1a78c1b05260a6426c802f02ea0a9437a84bf17c22fb44158a3d0c4a29b439187a912fe281c08388bb09ce038455e870b0abe1e2c4a08ac281d722e441e88c50926123445e859115361b1c40787cf0b9e21a442981a7091e22fc532847b091223f4107850d19ea31644618425168a2c0c524835906c6)) (q (ReplayFast.packedGroup 6 0x11d45254605907218122a9c75b0aa518163dc8604922f094438687d2922713642a7415b917203dc0bb815a920f25dc4f048db8b961baa3d7c4ef122d12ae4ab84ab11710c8612783208f3f27bc11f82928997132c56d80a513222ad4559891315b9180645d88b9025e1802263c8c106b61eba08bc4d9098d03f608b80fc8cbb19743cf425384a622f23d3c4bf0f4d127e32e892e80e3127c03840118022236a470c49f120d16d632b85b484130894104488f910e223a319c63311711f3647088ba8bd314c42f4441b88361f322dfc6d50b7d10f620d843c92ff1d5c4cf443f907a10fa4b6c85712da214a33fc35b1125095e1148257110e19fa4bec01d0032048a4b1c023003e048a190c4750641160e25288690c9e160a4afc8bb0256254a333c2110daa06ca176c08705da199a26dc46510d2136c460893314b9165641e882d118a11d42ca4949907a05aa4a3c8c508ea1a32176c2ed0649250e01a894290ef21dc45c4943856e0a5248bc98b122d24d60b8805314651c9645f820b134516d645085b48e3732fc67a871a80c7023403181b480eb025403a81b481bf08e405a40dd9176084c39240db81ba037c06d86c0855723041ae806d05ed082641682aa81ab082406a822281670dcc059422d812a01d40df40fd846603f4116405382e2014c0b445bb921a05aa0dbc5bb036d198e512866305fd24c6460836700662882423c9630d0219d23ebcc3f108e272c4338871092e148c39f8cc31966269c4ee863b18a115263eb854f0a9212941b482f6924f282c2244917958e22ec45c8ab30c722a52319c6c50c65242e128870d06450d96460836508c608ec17f427d84fa05c402988349213230c22482370b35241e0388a849207313c30f40c7818e06f2472c8bf011222b2065c763019505be45d88750892040c0b74217821a085c0df48e390ea05c217dc88505f523860bb810102e11b9e51388c281c7289437340d181c603444a3408f811e018c192426d888a09b446dc98713b516ee40688bb15922b442dd489f961a0ebc59488da9017043c2e481b28fbb007c00c807f0b120c9227cc4bf132912b61b6824f143901c6277880d15a2186c58784f900e222f20bcc17911710e3e462824d071e12b20c6c73f031912ce45f86d509650f3665487dd1955094e2878252833b2c6c1e6415b82b622e20c6c8a11015048e56d8add033a22e431c88bb031a048a3c6c8bf02021e3244bc65d1331223e4448477117e022408e405b9156027402d483f864a1eec39b4097812e031c0da4829917216244428a52904f231445383e88daf122424588ce85af0b5c50144b7917e043425b45e98dae17a2060c0c10765207e04281b2848b18944204215848a0ac415742038406085240cc65710d2214a35fc70b047915ae2b8894b0ad5061635f8916824706142244119824604622adc2170ab5046608c84f2816702cc1ab435f8c3e0d7c62640a981520d5a0a0c1c105650106224853700820aba09cc141027116ee2dd88098f12186a3f5cb0d0fc726d454245bb8e62186c483847a8b4316ec2d04139827211123eccb3909c11f563b084ef15611f3621388168f4f225c222464391b2190a3cfc75b125d1d4e27787528efb197444488ca8eef006c00c801d11cd1dc660185288a4329843bf88bc8953148425447538e62186a3a6ca9911711d2e45585cd14111cee12c86a08e470d844f6471f84e22aea37fca85161a26da37cc8890a3d1b963848380893302143f24497892e126234fc69f09a51a9e35388bc8ad322e44ce819711c90d3628b856884a71ddc129834c8b170944386858a8dbf24745f64525989e1492353c50d0d760dfa348c8c5110e2752342c5cd095d0b06160895e8cf326dc542465384ce18f2321cbed0bc7300c27845bf8c9228622dcca9d02ce28443d885b114c1062e27386db0315168e61f8c5083332b6c0cc8adc85832c6c45f86910582283a0a4c35906ae052414c42fb91820d9c17d459f8d7e227a15fc653057d14464138510896312c4288454d904e20a227bc4b11051125e24b84f68a5329b441f44fb94da30aa278ca6d1851132e2658a70814b029453844e196a613c223dcae714dd11de23b88c5111e11ec45f44d38946168a264ca050b7112d652388b8895b2694462438d844a1faa11ec23d0dbd06a61c681a8890b1ea4242424b8712092a166c2cd13d10136274804c88d303e4264400f8266003a107c20f0e95119e49a88c2825b09e4096443b918a171c26043d9806a242a1e6c98f0e9504b609684fa878f2a3c65d43c385720a621dbc1b300e606ea1dac5bf1189032e0658296873f2ce43bb407180e20f0a1a6c52909a50aae38686e4843b19e43a7414d8c3e0532107cb03131d0796363870d0701078e0f281eb0365074e25a852482b7056c4718158839f12b453741c786da23820dbc9f314dd059e6008a72829b327428e886e807300e42468289117904c61c38288822722e40fb813114d101de0d1898880e3094c59c404b83c6071c4674039807222e424683b51186109445e850d10d223f4249814d1176012c347835506a6073c3e78792809722e401c83b511fa083c46188b1084a22f4286886900e2243c0ed81e7116e00bc2a28293052e055c04e84e902ce0d341ad89ef069e012c0448a3708d101c645c8039091a0ed424988fd1186) (q (ReplayFast.packedGroup 6 0x1d1446845d191121742509ca430afe1c824e7c61b0f12094a4d4c36d04de14aa4c7c8b70269137626e861310ad262654387890c15251646082cb12890fee43a83fb066f21d419b833d13f5081e33083ae83872c0c56587ea80fb081c0e1807d0371247631e8a86845b08b408a48e59312231246ccbcd0bc613c44b98be912c6296c5ea8a8d0fc5094e129861b08f6245432948cd94e22b4423d8a37156a194a3a9c8b9156618e43a9481b8bd22a3455a863914d62aca06ec81b01b9057e32e86610492225c0af482b8cba198412483af02bd0076010801c8fbb221c3ee402794e2009a278cc0509e113ee60284fa8a533014294480d980613ea3b0c91d10551d3e48e8bee8e63236441544e196761382388cb3b1509132e2658b108def132c589400b8996002a052c0a5162119860528b128cbb029400544ab89561d3a305c4ab0ec117a62558b0e89df13bc398426789de2032129c2670e61066e095819a80e301c41294139810e04e208ac98f117503f608a80fc8bcf1d6432e410b9376042a2d8c9cf1171136e26d88c28b3b179c52342f581f2182a138c86905e900461388010825311dc47240ed825203b200ac2e10029140e3ad85028413089c10444f584b62852258c97704a902865e680a0836f2b443a0861a81bb092406e415f955212c206eca330961028645e80dd09ee2d142a680a1156a26440528b031622227c2da81ce81bb028455a8991014a002c1248b031621028606e80a5101a099c52184cb158e02844c88ab303ee00dc5648361008622f4581881b0926057c2498a6e82bf2d142ce84f7106e17ac21e815f121e22dc14982311185057e45f8b190efe208206ec00b16062c4412484f70a9a2d1444f80dd11422d1206ec59f117e2c6c59388bd167a195c33088bd0cae12442f488c30be2195c0db87410c3629dc52d836115922b444c88ab3030a00dc0fb812b084a1b642ac856701ba09ec0af40dd96622cbc35786a914ee284c37b871512b2182430888cd107a1c4406e84f50b6119862f488ba82bf26a4439866102bd0e36395838c836f290c2f48267036d010e016813b04f2010a538c267101929be32b85e8871b13941c64989821a099244bc8bf16321dfc04a474194ee25f432385b08da710944c441978b96259a0c9c8a1112d06460cb819103262ab2287c069089104262cc887481db0424076419d8a1e067235ec5c50d791a4636087410d21148646182e30eae1b4c071419d8a420672536c23b13591e5e40e87968b5b16b446048ef84f607f22d6c32f11dd01e6515844880d701ac03c82d9034624f2156c2ad0b5929ae47988ba8ca3194454e44c1821e042408384c1117d1ec645e80b7120d059e54e816712521ec2330c34b118109b6222802f04d9140e330850294bb129425148eb86920d1c4fd48518f76292200ac015002623aa085c8b7021611122e8c5d110a1294e00f801911820d6c4ba4a478b86165a2c1c583037d012e17b82fd02a2012a522c27b06ad28561318a148f4331143d08c46947b04b422245bb8b7605a21ebc3d70365067e0cf896a8dcb1b1c372481f88ee222c40f459d8256167251bc8bb158e18e450f4a33913e2aa211ac8bb025608d22b8c57d0f6615c23d7c7af0ec128ae45f808100e606e2513c2351175281e50388b8899f11dc26741c983920742510c4250be222e2418cb1b164520ae415883112522fb231ec4ef0c7915d628d87b50ae90b061608a84943f2b4430d4a1d9182031417c490594fe22fa42dc5f10e2a230c2138904906b014c41a81708dcf221c3ab885a87a71b9c4b4427f8b320f4c13f4095964e2cf2039c073012a0c921c9c6470725284651c8a9c8c8b0f3c3224a0f93fa1ba2267c889099d282e45c8913087a0552476c47708e6215a11ac10102ee23b200ec0050046007446082cb06b608d45108551117a129423286bb06fe12bc37480f9122621da504c0f910ed281e01a817b02ad19d645e86570ce9094e581825293e727ec0ae49e98d8e231a226c4770899279649a81bc93b703dc1d841858be206124e8c83d12b11dbe45c842513a116c652d876f0b6127464e888b893ab17dc417880e93a322544428589006a22aa4e7c8bb02f622ac01d86408833109c20c8814936f119422f896c93630d9c01b88728c0f244c303460b89b2182c0aa4951847614ea454c8c1059622a22dcca750891125601a89b0871f2b7456d8b2f166229dc35784948337112443a803103350bee17d815685eb2304232895105e909f65f48a9d0b722fda055ca77015504e645d88c5021a10cc1c78081027209f24dac0f90b4a299a065c50d0195269604384b681571dfc2d888bf0006296c2244011815600b400848ed917605c4476817280cb019404881b4872723e41c98122934717ac4178814826b17ac09a85f11176082c0f8499f8bd616aa3a6c8b902561d320fec3710a55074645e88690a1a19ca079c0f303a207f4467479d8f3a27424ccc247065e0c8a4c7c935020611224c5c8c106ba25d2493c2cf10a5037e34a80de8fbb11dc444888f0fba249a4c4c17701ee057a4b0c465089e215a348c8c5105a1a424abc96312e5231e416880e845308a41128749905a231a322c3d702d1185644389e712c221422dcca9d0b721d245fa45a98b52191430a492f8c3e18ec62640df9186112436080de9073) (ReplayFast.packedGroup 6 0x212c093864102ca108c21a80cc8c4322e4212815b11ce299c1ce868c87df231412383ef09e513d61b58324898b25dc37785a50b1e19ec2624263916228f2130cb3109ea2cba010c023004228fa12cc25904b61a0a00dc26104c61a0a00cc019003628fa2dbcbcd090915ee404847a8a8f283409145359182307431d8a5e859f23041678367006e109455f87771051131e450871489872a1c2bf872088d300dc1b3823b136224944bd443b83ae2c8a141c28505061ada20fc1c10891106e4438a1a87ef22843218229120d0e8e2be857b09b908ae10e874a844b059c612421995a2273a0c9c1931182130c2468657114221a456a88530eb20f8c50c41ed963607b20ebc5e90f122a320c9c21903ae14d432a835b118a130c35d848d03261df4450875b05c6119435b88a5118604fc11d82ff03c21dba10cc8bf03ae14d42808655044a11f411584c30d7613a410583a303ae1954112822b118a123410c43a3891a228435b88a5120e188409f88b90f7e07ac24481e10916230c45c813f059622fc105823b14420f743b78a070a7611942268461095e03e40ae801d13f611241b58a2a8433228446d41d784320d6c462848d03261df445084ed05c61194461823b05fe20b429888c51186222445081930c92130c35d84e9114a1adc45c862107c604fc1d1810f0ede22140eb817285eb231421d88da843314c445f88c509861aec274848d0cae228410588a50d6e22e414286210bfa04fc56b87bf0922078441686c7102e106c503858903c20b2c1ad86bb118608ec01e855108ca12bc1bf80f908d20bd407d87f50b6e151c10c83f7083e131a366c4e10efe1f6235aca430ca62c0c54344e1951a1382359cb230aa9130e35980ec85e3231430a84c305e2172a311c5fd11b516ee54e84fa8b5316a445c456785b2042a2b2c2771575027e397809e84db165c136422f84e608ba2b0c9df13720a62270cb1b16462b3c270455594761d043a544e596362b3445f4387979a0e1a242cbd515b1115658d88bf179a293446c8a4711f21d2c5ea444f905a09b21c3c38704fa23e45434387979a2fa413e8a9d12ae2a1a0f6ca8d15250636546821c82d31d540b3415591721a1401b8912821311942a840fb917210940f081ed0fea244c0aa40f5918a11d447240ed89ca188c36a88bf0ac215544a588c31142084427480ed13d603d408488c3114227ac41687ef069603ec35d879881f703ec2fe83e312ee241c385823d08aa113c1d9410991820424460823b06b622844f5882d0d7617c424881ed15762af43df8169006a0d6c43941698d1e21944ba41098d6a05a207ac8c3114213a431185550aca159c52184e501da27ac41684df1592002c5388ad1139e1bdc1248bcd0daa081c2a686cd0db2326462c88b9156617c407a865303de123424885a7195233d466588c715761e5c411872f0e6a13745fb8be1106604244608c1d158a18ec11d852b13be189456980eb149a178c42189cb10ce06346618cb3134e27746288c3d186226dc185853a82d308ec1ad82cb11421aec24881e103da2aec3b7868f052600f4489410995ae12143ce82bf08a503b636a894b1186084446280f501da22fc462810d117216ec41e8475114203ec2fe812f120e190422b8387021103b646088c31172109445f8475021a22c40f581e103da078c07685990b62021c558860e81f70d2c28688a10d7607840f687f5141503d636a88bf08ea043445882110d7607ac24581ed0912078c518864102d2021c07d842f0f322304165835b0476060c01e82ff08ca118407a88cf04f20dac52447998a1a21a433785a5096113b624687c681eb229c22284ed01ea1e6256cc74f148d2b3658188b315991f5e67a8c1d118230943eb8c9895af25dc40c4ad58eb62062569cb1b164622fc3ec84e10e822b3e5818a86959b1d2c3a08a3a958b2c0c5864ac38d82246a2a4c0bf0a91190e41689be813f1cd45fb8be10c85019645f8081109e019404f4abf918208ec22f82fe957b18442f246758cee19d42528992957709ec416880e956325a433f47cf907a256401c44158f9e1054407440b8816109c38a4aaf8c1629845e68a7b12ae133254fcac7117623343908914953312343774831917a2c0c3278b0d10612a5653d8a5b14ee28fa549cb230e950a7611d829c8ab7156c45f432b8b120b2c1954387918a0e1c346419f95b62b740cc819f02452a3e44b8b05113d2a2e45f853703960aca542ca610e82083a53fcbd70ea928d61688a3494fb15fc3054215886e01241b982148fcf290c3f3891494eb1dc4519852894df23141f88a6e94e711ec51b8ab494df04142794a6b847609e44d648cd958e2332523c5e309e228ce4948be88397020423681cb03710ac61588237052d2456546894d0bd113be2cc89e4899f217442981a710f1041e27788c50596230448a81071172124424988bd016e196c416826d8d8e2562083c2df09de231448a81a705ba0b8424980b905c622f43278a23117e133c083826c942b08dc14c491585be0b2c46082e30926214c43488bc921313642de44ef89de0b2c46082e304aa22f2277c1a710f2193c45e447b89de186c23d89150c790ee61dc89088b7716ec45d474b96061d2c45e48eb843a1d2e51d87110efe2c6c54343bd877a1a123a2c8b9084a1d2a358c8eb10e91aa635686a90d62))))) (q (q (q (ReplayFast.packedGroup 6 0x250406584d90af215f42de87750f561dcc05682eb0e0e1782046c02f1142195c43480e906ca078447688b90696143427684250d7620b44ea89bf04520fdc4bb853108be082c1ad823b100a1f3c3e687a500720ecc040808d08b206e2074c02f114222e42128ab5132219740978a2f08f6198412486bb11e62f840f08657199630c44608c1b09da21a4286834b075e23b407487290e5631645e688050a9a16d42bf8531159218f42708731149a18942468cf510322b5456b82e307c60afc08d8a1901f6082c1a588050d76195c080889503ba047c0e840fb933a25cc42085e3187a31444ee85271932269c4378c9d0c3e313461c8c25153a2fa45ea80711486156407d411f938a06f208dc53104f6109435d8657000a08dc41280cb057e046c09286c70a3213fa074c02f1142195c460886903c223b445c834b0a1a13b421286bb105a27544df822907ee25dc29882df041600e404081d1109e06940dc4039917206a440280e910ea11240ac84d302021efc3e68025138a06ec01c8231035503a611b8467028a050c08f80cb01d20c8a097c8b9026204bc06388c2825f230c450802f08ba109c09888b902b604bc1ae82cb11ea055c23288a90335055e32b82cb06ba23d4213815b0d7622e40fb819b0eee0cbc4c5803d017e28242574131918623041a587f4825f00bc24683f68147028c47740ff921620fa063c27b136100ee2c2873d0f762ae2017c13103c2231423a810d0cae228401786b90be2230c105859f143222c407f803b0666018c03281d114a500ee098802f1142230c4f588a103c2230c2cf85b5019a23140868475041600ec41e835b03de08ec097815702c617c416581ef0d7225640f181eb04f623bc04580c713b2277c428856b0b5216e2097c1e1118a0434450820b06b616d42cf88c302e2190441e85f1059607bc462871512b209ec1d486a313be14ac01286c106120c5c2f340ff83d2261c04386668077082c4628475021a0fbc0f589e4805f04c40f088c508ea043432b88a111720b2c1ad802f03de03fa017c03b01020ccc47f824d0d7628642df820b0cce018c03281dd116e19d401780f910ee109c263403b9172078401d88c303de055a01dc1e11142082c45c812b0b6a230c45c88c512a620f421e842f086a190435d835b0596043432b823b007604bc0f981f9018a16c20abc875121a231423a810d080e0fba097c8b902ae05c441e843c81ff22e407f8425118503fe066813101fe07842fb88b9025e17fc2fe88c3118a043432b86bb0416007c165833301021f943dd88ff04a20d6c11d803d035a08ec16588c5066602043f2836b06de2284105835b117211d40868301011a06fc0ee81a5120e05920d6c171107a0f2c1e287370e720eec13d837f0a0a0a6a07fc8b905f6109446140ef8fa61f94126824707960f140438449088a03bc07f81ad090d0bee461865703c21aec10588b9025e17dc09888c508ea043417d84070c82116c01dc8c5085e10d411d835b059622e401d802f0d8203cc01e85e707960e522f3c8c508ea0c8c043882681e708ec45c832d0ede162409380f31451116e0f088c5117217dc0978657041604c411d835b05960a4422d85b1807a16c2203c2cb118a11d443a8163128e26641c58087080e229a2d8c1590e8a0d2c23282fe88b722e4414888513650c0618082fd08b6241a17dc3ef11c503560f980d482632304098838d05f602dc4bb44b5916e21e21d4c475021a078a0e4c9c5094504c646188b9084a2ad40f085b51592230431085b10112290c517857f117223cc35d812b0416020409885e700e2123467a8991039e198431e8a8d0eca19741248a890d9a144462c8c1b118a30c40e4833f0751072632b86bb041622e41a5850d10d221d40ae86410d0a07740e8803b138a28c2098c8c111720d2c35d81e1118a195c098894710ea190421284b50892072409345b18cae14c445086bb041622e409588c1069616d42868869118a11d408686430eb21d6c2f383e3096e256c0ee86a703a216c44e2800507de1ba441e8a0a8c87228446286570d76082c4608a9913c2190c34081d08c87069425b4621917204ac460834b0fe911861b08a4486cb0b6c49341e1917e167c1b288bf1112195c450848d0efa280c4618465117204ac45f88a109da230411d835b05fe07843b744238e0e1e2a1b2c8bf0b3e0d921d4c8c51186176c64c8ccb07510d960f088a106ca23041ad88c302cb23041658657117204ac212801d11ea05942268620859f22e409582cf00390ea63b085b70c4a0ea21b2c6bb117e179c32b8254859b0b7c171885c85071f64526419397ae2fa4328418583ee00dc36940ed85960dc449040cd819a064c32b80ed1142286409f8185118623041ad88a103c20076460823b1172109416585310d76195c00e876f140e225401e83650bba14ec224846508c21134257808f01f20dbc1b589f283271aec32b80ed114228642fe828312ee0bea066c6430846195c07688a1030a22e40fb8a19027e064c2da84e9118622e401b88c114d20b34066806d0d55190e211865701da22840c288b903ee286409f81930b6a13a446188c114d2033403689688847195c07688a10d7628642fe828312ee0bee2468288818f22fc08080c702e5059646088b9006e0bea066c77711820d7416588b912ea17740bb80f702b6) (ReplayFast.packedGroup 6 0xd24467429d931a0eb2149c8d701c50a0e35487470d5909fe5ea8a75070e210401f8229939608a2136c8c3084a0ee212bc63b03c7210c2d184fd03c5092643381e083bb05d40ee421f843e125a123c789143d08ce1298789004d075e53181d6845f01b42a0422991aa078a10fc5d9042b21b40d685db195106ae64e81aa83d72f3439841e9835230e44e581a503c7219c4ee81e182ea298c0eec49703af330c0e8c73f02e5072e3fb8cc0837b147443541bb8a3a32d20d6c9a710d506ae4d38cb4835330f442241a5987a314a0cdc65d1041061632e82488017002c124417599ea21c20b9ccf50a4505b60b688ba82e3124c4b0405180a222fa0b2c95d0c45058e0cd88b8827323dc09c4159825606120abc9511181055627288bc823709bc10a409385aa08ba03ec1cb117d017e03e88be80ab00c425540118d7a2312006c00d002100c623d85e8803f123400f88a1000a195c12b86eb0ebe221c46583e3140607bc24889ab118e0c2c230401f891a2284002801f0eae278200fc01f00be00c40bd88c311820d7408d88c5021a08ec10585b5025605cc02a897a80bf007c46088c304761094002865711422314460835d118626dc5148944803f12344508005003e1d5c4f0401f918a2304248801f06ba046c45088b904160434461823b006616d44f5885b1542017c02a894912b1007e32b88a111722314461800502aa230408d848d1172231408688c3000a024c0ab801f00de262a0abc8c511861b0423a837d063a078a0aac8c10be2102c11d8a6b1182229c4db82d90555020e16c80828237046c002409392762304461823b06ba222c4508657012614e45018967136e27ac0cb82ab08fe25a42908a6d114d053e41b8742804f009c30d414d8c4a210a0a2c4250539050641e8170826323e4557411b8f6a14c41bb86570d7622fc259888b0a361b5424f851502361d74384872908a61e3c1e086f0825f06841c582a4824b0e2445388b7103d047e137850881df22e421282b101dd046e26f85790ae903fe564858d041e2cbc598826114f61abc34140fb84fe2792079c6e90c0d0016248800481e323041198891060a0bfa077ca55089103a600582491606132a073ca91088903361338ad10af61c840eb86b28197296c4b9409b8506178a046c1410a6d01e647c86470a8d01c61278838809f30c40274051810201cc456404f900600fc61e404d986221144208c3d0c76306c242403f901a28cc27d403b96362f8461881ed150e2f5413e8be909f630f4401403986c2294200ec273003900be01f86408047163c156401d806e10941188a78800b001400e836d059609bc1ad8a48803b008c41680050cae22844608a9906da0074017853100760134460803b004614c435d88a10cae2a6441680390be21e5c2f28abd10461e6a01cc65703c2001401188c10a62228435d820b0b6a04ac513803b0a1a00741b6886911da13b4461842506962014027865703c2228410588c1003a21a447684ed000a17f42ff8ad712ee00e2027c8c7023607ac03c404d917217c43cb85e51046292433483630f8100e6461836d118221a401c8457145500ee00288a1003a02bc391402f84de0012011c00503c203d4461400583c2033432b88a1005e20b400286b90be21e5c4ac85e5118609ec411820b0046001401788a10cae21a441689590e561ae42468ad70b4a14343374023918208ec165835b0d46136429881ef11de008c24681eb0c0a13741d18571007611942a48572807720b447688530d120b4c1364005917204ac00288c2804721442b6401d85be0b8c40c4005825e1aec45c802f105a0784066865711421094074808d007609ec4ef867f04760d6c14d82930a62082c002803b01d207bc47740058b6a00740a38071000a0b2c00f802302021efc3e6804d02ea013c02882c908820fe4163821f065a0dac077843e800b1544232844d06b608ec165858912ea24e41bf89130dd200144fe84490f76023a038c5770a0e181a01dc0e9005e228416585310c0a023445c8425025e1aec066823b06b6026c01d846510c621842b9853b0aa212944148483122624dc21186e88077033401780e9114214c41ad809b011a04bc00e8ab513221974517847b0cc2092445c88f313aa2b2431e8a8d0eca2f342a681e104160b2c2bf803b19ea20b422e8c1d0c76109435d8be10cae332c61888ed0efa232c2708c590e62189442080e70112020452183c700e22f542db8be9187a31444ee852701e2120c0bb80f70f9a056426c80cb0f1603ec2838a39153a1f5c6548435085e03cc01e40fb82aa1bd433440f1986228fc54e890119320532073c2cb01fe162408081dd0365032e29886bb0cae2284383870b0dd21d242808154813708ec45088b9084a20b44ef880507b209cc13c80f10e7a1114385847d0e9100ee017808d01d222e4212812f0d760784066853108e606a422f809b109222e4416823b06b6261429d84a5019608ec01a89df052225a416280870075032e41485891226120c51480e70dd1026e01788a10c0a0784298820b01d2117c22e808d1172109409786bb105a195c11d835b130a14ec16784a5110a0ef40aa867306fe136401a814f0dd21bd42c4889b07621a5c22c809a811b03a401788a11172109409786bb0cae21a42868a99110221ec046827b06b608ec29888730c0e)) (q (ReplayFast.packedGroup 6 0xd8413d848b091223042d7813b01a22f845e68b4516062acc4c880a50146290c129889f1552293424680a103d60dac16582eb0c760b645028ccb18b21bac44c8c3102ae03c416f829301c632641988ac9102a10740fd8134826f220452188b9105a2564394872b140a2acc3298ac91346185c411881d089e0a1c16983a30add04d6329898f044200a41e3400796062acc45c8493003e1244011882d12b223040518a4304a62c3404987290e5602bc13d848b091216bc09d80d116362c8c60e848d01422d144c880a5113e2aa40f586250f760bac31d8a05199631645e68be10bb6001c09a810d1162082c1b588c105960d8416c80af08ca26ac45480e306620c1c1848421116e256c014841e826b25b442b8c3111021f7c3f088410b1e113c14382ad05a6128c64c89cb026a20b44ac87290e5628144d184e70ade208c40e873907360ff426e41359592194c0aa845517aa23541c389dd184a06b461c8175131a04dc24b4007821a22c441689590e521cac068820b06d61eec46082cb091a0bac502827b06c2288c44c8853110221ec3ef815705be038c431833103060c1c2108641116e001c274813512e104de64e8136826b02b439c40d19182019c105836b0f760b2c24682eb140a256413d8361015e222432585d110ae280414389ab01e20a4c07183310306205420e842103f604d40d081af03a2088c27480d08277307424680a1003e2d145818ab31322029445c84930922008c41689591182028c5218253113e2aa40f58625161a0b2c31d836105b2122424587290e5628146658c59179a2f8445f8b19027619e444489cd186216dc5ea804d10ae175c46a8c9913562b244ee84fd03121ad413e810f984a30e44c68c9d0376246439f8173043d008e00f84910926123404988b9118a22c401181f5041611d4086848b0912050408782e30eae1d6c3ac8203016e1b1a101c8c508ea2564070883d05f6014c040807509ea0fb20fac48d0046124c06d88be8283082c434864f10ba215c340868b13f2163c25289770f8a11e445b8445130621fc36580f9108d043e43488c510a62a6c2c881a71462166408740db90d22174327818f1171008e46285db1956007c2488ccb18b2124c1b0848d014202bc0498ab3132222e45a288c1183a0b6431d82eb1606029406d820b08ea04342458489115e07d417d895904f6028c394872b0b5e290c502836b04a625b4429885707ce227c5868c31155207ac312884100462c6c5918a3b0b6e23544ee852710ce05d424b81730e7e330c5318c9881b72acc4c88b03014a230431d836105b2307446285db1956007c2488ccb18b2124c5e68be1091a028445c8b45117e225c3278aa903d6189414e801f0912122c60e848d01422d1455989911606029444b8aa903d6189446082cb11720bac31d836105b223142ed8cab0922332c62c8493015e024c23289ab05560cc4196818903060b7c5648a1f161a19e42db884301b630c4187830b06220fa42d78a4507d625a44ac82030982050214ec96d08de30c4346884102460a744ac80a31486094c58686790b6e23544ee852710ce05d424b81730e7e330c5318c9880471a04345802309450bee41e8837106907d64628475021a22bc00f80af06c21224245820b11820b2c16c88b108ca26ac50e81f51306068448788b7015200a4561429d814a225c5548a4d118a176c655883d106e0f945648a3f143e178c58688d50cf227745ea852717d2219c54e8175184a125c61c829d02e50b7e2f587150f260a4a16cc8c1059623d206dc0a5112e2aa4460863b183a11944548c990246272c50f886701b50b3e035844884ff178c16f422196362f34581815504fd0026441800883b3048c11041d1859e111209fc64f1276222c4b68a03118201b44c9413b910e288c3ae875f094e22fc325849113d104de0dd891903a1043e3638959107a20dc1ef89348203111401686a30e29024e04988c281fb04ec48888b10202261a049c137027612fc0578361091a024c4348911027e04f445c80fd0926231c2b287290e56079c1ab8a97140a12c445f88ed0b1e043c0d98087062e1c5c4c340fd9172244409d8093118a22c44c381010926024c24688bf10d221743ac813b08fa143407e418f871a1312080c0870f8a11d408688b70b0606ca07ec8bf0c9e2a6445c89f90cf6163c0c740db82ea2c3424b867905b205ca049c8c311820d9c09d8137146a23d405788b905d6244409f813d05f6036c416830100ce261c4b48001012616bc18a83170926079c4ac84190e5603f4502810112c222240d940db91820bac17d8463015e0d9c09d8137146a23d409e88c50f4e019c03688bf12ca193c0ec84610926079c0ef848b089a25642ea883d061a0f941f4893101b50c0646088bf0c9e22242498a0081b7036c4eb41d9827604dc4608a3500da2594462836711ea02bc0ec42fb815e23041b3813b026e28d4155898712d203c42d741d986de0c2448d85d507e2036c0ec893113ad0bae11d88c28453210411442df91aa075e24b89dd03ad0a960b98496831f135445c418995b62b740c7812303120a92110c0ab04410b6639f85b713e90b5602a8a3a859f25a44d742c991e228e2163c4bb08a5091e123847a836f332c39f40959636081c0db8094858b1b3c36e88d0857f21a450286e68563272453a42a5868e) (q (ReplayFast.packedGroup 6 0x1e00f80a9000e027c60d8079005a12345a2849306c2028405780a3163620b45f088691566264445c8c590922332c4ac87290e562f3415f8a051862214c54c84b105c6220443d85ef0b42165c1ab8a5119321e5c3ed89f10f76290c09b8cbd04a6081c55481eb149a189446c81a91396219c0ba849702e61cfc6618a6313ba235462387a10ece161a054c079005a22fc24980a2800f00b40038413117209ec416849312b1027e01680071172124c04f865b0cb21044227409f803e12340168079013e124c051863b10d22acc4c888b9168a106c429836515323164054849118621d6c3ac80af06ba2f846658c99094e16bc528844f179a1eec52181370b2e028412987db13e2081c65e8aa903d6293411040a38c9e222454c409f800e104c13d802d117220b4249895881070f441eb4079918202a4461848d000e007c460807904f6124c394872b140a0b2c057852b010630c41b0848904362acc4c880a31486094c330885111720bac050849119962f3462c8be10c7630740168b4505b22c0c44f8aa903d62934312884101b6019c64c89cb01f6027c07e80bf026e088465483cf07160e244538987020226b42f5841d0732254c50e818705f102fe03c8bcd17c2007c5a28ab31182028c521825313221984581889f1552293424688b9005a307431d827b09261ca43958c590922332c0038a05059602bc2958083186202840f586251082036c0338c991396027c1b082d901f6082c42b896104e226ac2d6830901e22f3412989910cc22c0c44f8aa9149a332c31d8ca9017e088207ec079179a2f8400f8b45156623040518a4304a626443308b03113e2aa4526848d117200b460e863b04f6124c394872b18b212446658007140a0b2c057852b010630c405081eb0c4a210406d80671932272c04f836105b203ec105885308a209c44d585ad061202fc1108ca901e30f3c1c488a701e2256c4c380291346045205fc6531592268c05f86a2813f001c460807904f60d8416c80fb003e019c5a28ab30146290c12989910cc22c0c44f8aa9091a124c394872b140a0b2c057852b010630c4244821b10a212446658bcd18b218ec60e802d117222242e889cd10ae218443189ab030603f42f1809f17ea2fdc560813505cd03f646a89dd035a05d424b81730e7e330c5318ca9079e0e2407889871346254a07dccbb078e0e5c4ef40db84a62644330889f15522c345e68be1117e2c6433c89cd0b6e2f542eb8c9911aa2b244e589dd0ca60e1c08740a9815e26a203cc493005a22e4416849112b100b646180db0416123445c802d118a03f40038385021a124c03c89590e521cac50280b7096101e6462893308ea20f441b84f307de01e40d3864f09dd01e60298361015e21a423a896d10a6215c17180a90d161a042c789f912ee129403c40a981f6243c1ab83170a1a07240da407988f21f1445340438dbe0ac2016c8c3118a001c1c4838b070a23041b380db021a082c24988b908ea019c16c88a7130e25a401681010d4617ac2f78043034e193c32d86c708720502021c01f000e231406d88c10086290c55988b906ce0e2c1c48493070a019c4b481010bd62b2432982cb0c76307424680a1168a094c4c886611606227c55481eb0c4a332c2ed8cab18b202a40aa801f000e231406d88c10086290c55988b906ce0e2c1c48493070a019c4b481010bd62b24329863b183a12340508b4504a626443308b03113e2aa40f58625161a32ac09d8079186208ac42085b711aa0e1466585db091a31644ee852710ce32640f0415582aa16dc4218083186223544ee852710ce05d424b81730e7e330c5318c9882830fbc4f2408392da0c2c4d540438106010c45340db891a22fc24980db1186230424688b9000e231424988bf082204ec31d8c31003e02bc6658c1d0142193c6558ab313222d142ed8b0300f2029444b8aa903d618944208c991322029444b8aa90c7631644e5886702ea125c0b9873f1986298c4ee88d50b6e19e45868253143e290c56481fd0bd61e4a09dc3670c9e25b409f888b118603c44538a230e2a11e42ef41358ea20b12078c38b11ae29ac11788a6800f001c46140638d02018a03ac1a70c9e12da032c49309220954078881080c7018c03a806481e317cc2f789768047210c54e89cb004501e6460835d05b225f44b18079128a262c34d846514b90346248849312b1008e4338c2502ea168c0eb40079172001c24680af0046024c45f87c309221c8c171849315361644227409390d21c8c24982cc804702bc4d488c0800f124c45c8491004620b44ac87290e56281400380b70961001e00f80af06c222e42498491004620b44ac827b0912122c394848d0e5628146658c59179a2f840508093156626445a288c105b218ec16580a30b5e2c0c52187bb06d60294129889f155207ac526813b01a2001c6548141035e001c65488b90126124c00f8491004620b44ac87290e5602bc1b0827b0916122446085af027603445f08bcd168a2c0c5598991014a028c5218253113e2aa4526848d014207ac1b582cb05d618ec16c8ccb18b211944d580f105be0a4c0718c9906620c2c5648815083a07ec6188134835f25b442b8c31193204dc1108cbb197a1c4c1e3840103f6277c0148419074e03c44c74141800e32a445c80930926007c2488023105a2564394872b015e) (ReplayFast.packedGroup 6 0x2b241238661117223cc55a863d151a1d945548a43033a15fc4708c590dbe2f5c0c9816083bb00342aa867882df2d14517826711762b241238661118a2c0c44f8aa911e62ad431e8b0d043a1d2c36f88c3084a04ac2ed8c9919560b2c24888b119960a740968371005e2904307808503ba0cbc3b7816f03f207cc21a842f15550a760ce8bd7032631640b04293926e1ecc3e4427f917e2c643bf84b884ef23f44d4422391762b241114271945e11ec5868a43149e073a136c5a50b95067645c88bb11e62b242bf8a43156a2d145178b03033909ae28981d282c330c40b04253911e02aa0b6c1c50d0e05b2124c8c51956176c12b4239945e11ec52787e6845f30c431d88d4845728bc521857f0c1508a656488bb0afe060a111c8f3123908866188534832f22842df85fd0bfe065a10bc08908ea085a10fc02100360e4a10dc9dd0a4e02fe3fe8493017d080e2f184850042006c31f81ec8277099c23d866100621d9455484850bc604ec47041e1918230742f181e0836b2c6c517847b1486293c01881b483f707b447d41e38e02142c4cd40799956326403c877903c507d645d80490426041c095848b09121be428f88c508ee190425683fa83c3231465585db009507761688498804723ec2f18022804f009c5468b450e9623840e48ab283af2314127843709e5072647981c883a7141c2bb88b483a329841c7820e839f08ac31c838f156a0b520e4cb03043900be095802e837b30c431d81d28377094455b41b596460b020d7c7f3125d063e31d85a2830f111c36386f2830728bc521813f131102f64608157061605f2023c12b04de011c05e854482fb0d6c3b6417b880223a2072cb1b14f603943c68a3e82cb17fc0b24179987200640d8411f86e6047a009c1790026040207ec8bb106e03f20bcc36d00e322c403841638eae279a0a0c2b70281058601f804b0ff607a20adcc9d0ff206ec03d415986e6093c27c415585c61d5c4cb414590be0ce209acac7026a22ea072ca2f01c9050601a814481cb290c072413f945e284a05dc0bb017a040209dc021003618fa09bcbe1155229342db85e3147609844b9413591722acc31c891c8243064c612411398622f8421882c90951043e3048812820322c408540fd8a060ca426840f1945e29f203dccc300f503962bf84cc81b72a1c4a6860a817f06f40ee40a9979a133203ccc991186231465585db00f1027e4c6890311e21ef43f840939176172441d84e70db6170203cc257118101be1338a7280c728e403e89c6801b307446081eb001900a64628cab07ea092200fc6f7075d001e00388c2801b16dc312804a800f007c006820b000e07dc09589830346068452c8493084a00a4037886911da00740e8850d116e11e42588063016e05843a6406f91820d7416c4029800e00a42498425003e003410581f70256260c2488a5900de09543ad8037121e0d8407280b7089d01be003802909261094416801f001a082c0fb812b1306068c24888c1018e25640ad816304720f72014c00d118a043400f820b000e07dc0958983034629640578475003a00dc487836102b2109408589b10052048423c88c108921434031c51f096226d40318702801b003445f806f015e024a037c00d015e26a4460400d917e003403c806e80f706b438d407980f2124c0514079800e00dc416848d1112193c46083670926215c501846512aa264c46182e9084a056406381450cc61d34248895880df007c003812b03ee01bc4618777118a176c64c8493091a22fc03c893b18622ad44c88cab001a2f845a280a102b210943fa899d01f22c0c0528897155207ac5e689b1149a306c3128841006e1234434864f03ee04ac62c849106c2272c665850d01ca219c338848102ea1a64341827e805f05ec01740799186230400689b1000d01be24688bf092601bc434864f031e214a037c8c3000e230400689b0805f084c017400d891a124c006882d117e193c44488571406028c46088c306ba09ec13b899312b201b4032c11312d10036461801f000e056424680a1118a176c45f800d127630c44348417199632ac249827b17c2193c0fb812b168a0d44244848b06aa0d4c2868c5900de22fc006850d04f6193c43480070c1a0192037cab50eee1fd40898569132203e458189690e06029423e869b0d32225c3418aa9106601bc1d0839d10a632643ac80e1039e2c3433c86df056221044e5886702ea125c0b9873f1986298c4ee88d50b6e306c03687a480df001c0fb8037025622ac0be842502f21fd43bb8159118a01e4235892313f60c9c360826d02c60cdc1d5806e80f3123c4b5807b064901be15d826a801b230c462800d000e07dc0958159118208ec212838b06aa25a403682ab13160e7424a400d801a230a025cc310c7608a2016c88b0b96288a006c8c1000e07dc0958037084a08ec0168007003e056420b8cab118a124c2468b4506aa3164581800c805b044c455817902fa23041b3848b06aa25a4036804b13ad003664c88c104760d9c05085db183a332c13d8be1117e256441b8ac90996225c55481eb0c4a003411d842506ce193c09f89b707a50036618863b001a210451f89cb10ce05d424b81730e7e330c53189dd11aa178c5e68a4c801b2304037833305f9001e249800700f200b445c80af091a00343918491097e0b8c23f8a9b089d)))) (q (q (ReplayFast.packedGroup 6 0x20ac5548073156a06d43b08b0304562f345ea874f14ea05840258be1125203d454e8ac703a21d52025cbd5009501ce3ac875b022202dc2684029917a00942da8493168a28bc13380d7156a11ec3308b03113e2aa406e80250922022c05c88bd0c9e231446188b1001a21a42868c9919962174166846f18b21d6c3ac80e102221224245872b0d8e23bc5e684c908fe135c60d873101f218940738be1149a03f41b8864f084a30c4462812b00e62014131899d12e6021442085e3023a272c014844881cf093c00780e681af009424888bd001a02fe2f5886910ba16743ad84d08117124c5178267148615fc0478661030a00340128b45117a12444618425118a176c64c8cab017e12440068025117a193c462886906da093c27385030db62174166846f0eb20c7c070808b0e66174a05fcbe100aa2ad411c8a4f0eca2aa428881eb18b2139c41b85030db6193c434850d199621743ac80e102221cac3638bcd01fa13242e18a4d025602fc31882b117aa05fc0b08be909a62a7434d868280ab193c1c6805481ab1d6c54d4077917e083404486e308ea0dc443c812d00ed029e0538100816322fc105890f134a25a2047c23300dd013e127836d1071003624988bd004a16d40278371118a0094460804f011e124400688bf011208343718475106e24b4052824d117202c42f588ef101d00365a288c5001a23040278025011e124406a88b90bd620dc05c88ef101d03561b880a588ea2304044892d04a2230c212823b106e0d6c16580b911de139c39e817d04f2243c08082ed14520f642a8400d8efe28bc13388c1118a2c0c05288971632066c55485111186176c64c8025092220dc665804f195602e44778959156a316423d86ff0019023e13b88c080ff230c2128694809f013c01285b51179013e2488ccb18b2124c46288c30bb622f464c8b45145e099c047806f0cc2290c2bf8a9f0eca2aa40c28ac7027e0094655807f009e18e406a88b8809f22f45178267011e01bc3308a430afe2a7c3b28185168a2aa42888ac7027e013a06acb03039d032658d8b23117e07b451d88bd12fa23740e6408f8926023a05fc8f3168a0722053c8b71349023e2bf8a2f148608cc5a28267092202fc45e8491199628bc133857f148608cc3308b45004a023c45c8ab511e6029c11c8b03043a1d9406e86cd18b2013a05fc8bf1636081c4158aa9183a230c07a81eb0c4a2f8446285db117a32646658b4519562f345268c59001a0784581802100362c3405587e2811f22f44618c990922332c51782670afe290c1198661168a3074460802518b209dc5f08b03113e03745e68aa903d6293431281e117ee20dc27385eb0db625642ce87290e5a1344387834c80ff14440064025804a22ec00288bc804b009445e404397c2010a012c4930049010645d8ac9004d00965a28a2f04ce22ec56482470cc2061465588c5179a13dc02081a70c9e22fc58d801f10f22aa4521813f0e6215fc40d8b23004a332c4618c990bb603d45f08a4d18b22c0c0c1871117aa0ac4025c27d02c1009645f88c508ea22ec105810d0366021c1db8433027a27fc09c89e50722278c1f0811904ea00942048296808328bc13388bb1592091c3308185168a2f3427b80c9117223cc55a863d151a1d94554873100962314017812b008221a42868cab099e11bc62c82e306e204b424884890916332c581821d0e962f543a78a75009a230c64c85db084a22c44e58161017e07d40398be101da2fa460d8a9d090a00a451f407382ee1a7c093402998622314478807f00e6023c06b88d50fca27741a0802913f60352064c041071a015205fc4b5117d013e65588c5118632642ed829c8083230402584911996231445d80b906e20b2c520804117c230741098a2f04ce2b241238661030a2d145e684f71956230c64c85db16062c3444f8aa90e6229343128c5903fa00340f08489091619e41618a3f08ea0434044890f037e070455540419182012c1ba88bb0092231421b824f04260b2c137811b14820abc244848b0082040c0b580c90302075c23582b2809728bc13388bb1592091c3308185168a2f3427b8a43027e15fc40d876515521cc40258c1b0c4a23046188cab118a230c2ed84911996013c02588c1071a0152027c8b9156a067447988e117aa01343a7875502ce309461c80bf009e124466580f5117e0db413788c5086e093c2ed8869195611bc1668c59095a099410d8103131a0cfc02040bf97c207e464c405590d2214c05b8976809728bc13388bb1592091c3308185168a2f3427b8a43027e15fc40d876515521cc4025886910a609dc3ad875917c2293402a838d016e111a02ac8b9156a23cc47082b102dd012e31d8c31145e099c45d8ac9048e19840c28b45179a13dc521813f0afe206c3b28aa90e62307431288411956231405f8a2f04ce22ec56482470cc206145a28bcd09ee290c09f857f10361d945548cab118a012c55988c30bb612446658c99160601540ee40bf91722ad40ce88f311c212145ea822f0eaa194461281bd0a4e230c2ed8491199602fc62c8a2c83bb31640ee404b945e099c45d8ac9048e19840c28b45179a13dc521813f0afe206c3b28aa90e6230743128cab118a23cc46185db0922332c64c8b03043a1d2c2428c5900950a760068b0311d507260e4874a83f32d1451782671176) (q (ReplayFast.packedGroup 6 0xfc02688b9117e1d5c2c888c5118621a41bb838d0d8e25b42388447034e1c241c088bb0416043424881b312b220f4462810d063a27dc2ca404d802a003449d803f117201d4248804c80eb22fc46180f5117501363ab85910bd60ddc268404b8f3e1dea022c2790cfd010e58d88bf1596130c530403f807e011400a800d127622fc3ab8591118a21a4511896d153611c40d384910d8e010c07087090701010e45f820d1186109446288bb005e0434096855b076e049408586c104620fa43498241089100fe0228015001a1d5c2c883770f6a1b1c01f87ad0e12044424884d0807f2d1400a800d127628bc133857f1486023c1038aa9008a2f84564813f117623cc02086df105607ac0218b1b117e2c0c11488c3118a124466583770eae164462c86c70bb621a44b681a7179a2f5413e803f00f2309c07f8ab513a2012a011c8bf0046003c106826f011222c408082e1038e1b8c4f780b2808b01d400a800d12761d5c2c888c3118a124421288bf10d2288c4b68471110621f40d38aa7009a0ddc13788690a1a1d5c26886c702221bb4384814f047a0ae42068045052e0da44f784d90f2216f437a88d280eb0054006893b118622fc07a88ba809b0d6c13788c5010a08ec33f82990a7a2924150829f14dd008e05c824b001e159c08f4015918a230446180751172008c026823b002a02e41ad800d092207f413d827304f2042c23e8044810b10941ad826f0496034c0a082cf1126042a03ac0230bd6005446080b90f2607f2011c8bb00ea23144618015001a021403a88c5001a008c4614085918226dc0d3887880eb22f4006888b1446230400a88bd0c9e22ec46188c5047600344db807511820d6c45e82e3118608ec327800d12da15cc252875f0eba2314248804d0d8a129c38a842709b603e433b867d0b2e0e340164075917210940178a290aa1013645e800d117e013446288c300ab124441b864f1116288c4b6875d0ebe0444268841909ae014e07c84da809b2d1445e88c30922005464c80b9183a28bc13388bb1592091c3308a8f1552057c5818b0d0cf21d843128ccb117e1dfc327800d11162c64460823b118a176c1ad8cab144625b450189b718b21d743af8573144a129408f8be10b6e095c612819314c21f5432786c5094e1c5421384db179a03e45ea867717d21a6c508404b9176082c095895f0296260a022c0e10e120e040a7826f0785005645e8015163600342bf8a43145e012c2488ccb1186326402288b9156a293c58180db183a2d145178a430afe023c1338207155220ac0da87610c4a2c6c45f88c1118a316413b8be10b6e0924612819303a22b1c0978029016219fa025c015117e003446088c51176082c24880251172230c09780b102fa02f418d8075136d01161bb88c10bd613443c98659136e02f2014c8b1117e082c0534025917e231445d810d041611d400683771182230c4588023136e069c32c807514620edc363808712b2261c41e805307de0452011c8bf1176082c460815706160c4c37180b102f9005660e8a2f04ce290c2bf808f0cc200340c58ac9027e206c3b28185168a2aa428888c104ee07ac3128be118b2231432788c30922332c11d85db1932146c44582cb0c760d6c6558a23136e1e0c4548a2503a6048c51c80410dbe2f34011400d804a22f42da849300aa2c6c0128a2f00521d4c46288c3117a003445c8491009a2c0c5868b2300e62d141338661030a2f3427b820715521cc445f820d01121b8c23a80b906e2176c64c8ccb1956316400a8c1b0c4a011443484ce808b04d43888bd50e9e0584025816917c22984127826f02b20c8402281ff038a1a1c06782af02a210b436b4055804a124445e8029117202fc006404d8052124c5a28a2f04ce00943a98661030a22e42488bcd09ee290c2bf8ab3149e24543b28aa90e62003462c8639118a230c2ed88bd1932332c6558055117e2c6c0648bd50e9e29d40b0804d1396219c0ba849702e61cfc6618a6313ba05a41078ac701ea2c0c01d4029892600a2039c38d016e25da014c025117a16d446288c3005222fc05d8b4508ea2c6c2ed88bd19321244665800d004a30c46558a2f04ce022c03b8089041a2b1c0378b030dc6007c4158b0d15522c8c06b8be101ce22f40128073092200342f5859110d20212073c1eb156a18f4160804318b2005460d85b7035207a44e58c2510ce064c0ba849702e61cfc6618a6313ba23546228c4711e20cfc3d181d8802b0b2c0fe89a112d2243c177801481af003c0ac408b804a124445e8b4500522c6c46288c30bb632646658cab145e099c521857f011e3164103882b1552022c55a81b50ec22c0c07880d7004a022c55a8a2f148600a458d88c5092222f458180f1168a099c2bf808f040e2aa441581b50ec2316446188bf0bb632646658cab0f0203d413b8ac7183607443128bd70e9e058454e8bcd0ea9035e5f080430dbe2f34025408b804a124400688bd00e6164443485eb010b214c32d84d080e70034248802518b20b8c46288c3005222fc5a284751636176c45e8c99199632ac5178267010a0dc403b808902aa2684563806f16060474244848b17c2007c415819f155207ac0398ab50c7a07b454380430dbe2f340254085804a12440068c59168a00a458d88bf118a230c2ed88bd1932332c6558a2f04ce290c2bf808f040e) (ReplayFast.packedGroup 6 0x1d643ad81110992089c4f4401789ce28bc1338ab508f619840c28207168a2aa40538be1001e0984241825f04b60034460848d10d2124c0b18c310912122c45c88c3084a316445f882f1836095453285911536069c070847713d21b1c64c85b702222f34076870b11f6272c39e823d002e23c430c86fb006a0f641a88296802f057c61c81b1044a28e40a5805f041a018a007c00d11821234434849302c623f445c88c3084a22fc286809704de0db4046875905c61d6c34e89ed06d201c423b8c99004a0834044800f1342223c00b88b7120a28ac2248003150208fc0f14025801a230424688690926058c6188c1b168a28bc55a847b04ce20ac1038aa9117e230c45c8097179a1cc42bf81b5090a03b462c89cb11fa023417189ed06d20d643ad875902220db43c084890916143423b884d009e30e40d88a7f13d2150c048897d12c60094121833d033d024607c8a4304de22e42128b1b156a15fc5a28a2f0296083c5988a77158e19940958805121203ba027cc310912122c24988b9084a057c62387e90322013c07b828f0e8a077c0a9407186da21a4286851f0cb2281423c828107920bcc0598070811b22fc461800d11821234434849302c622e404b836d04de23f4244848b084a20bc286825514ca069c23b808d06c627b44a182dd05c226ec04888b9188a1fa40c8830301ee05740ea8098812304140ac820d0112008c4828085101606e40f88a8b052a0a640a3823f046e197c2248aa3068a01f4048825112f2033c2f683ff0552112a046c00d091a23044348a6508ee09540d38493153616445a28a2f156a11ec133882b040e2aa445f88c302c622e404b8bcd0e6209bc61888fd0912122c2128c590a1a306c352808d02c2008c4828ca90fd20914070848511aa27742938c9914c6085407e849702e6260408a8085197632f4389817a82c322e4461848b09120034460848d10d2124c0b18097117e143435287cb084a09bc0468a65168a28bc55a847b04ce20ac1038aa9179a1cc43c08c3118b215fc60d81b50296121464c8a7f01da272c0d88c39009d05664608493001a12344348a65168a28bc55a847b04ce20ac1038aa91186058c45c8bcd0e621e046188c590afe306c0da848501da23544ee8527029629fc0d88c3902be3262082c94303fe285456540e1956a11ec5a288311475023659881ff0936242414b404f884a09bc5408c31034a057c4ee8c4511e21fa40c88343078e03dc0d680fd092e05cc08a8a63195202cc458810507e2013c243808d0e3d025e00688c1091a21a424988b911861094417850d09ce05645178267156a11ec3308185040e2d1455480a717c20034460848d10d2124c0b18c3111fa122424588b91186109462c88bf18361d64171875b022203844f48bcd0cb2150c5268c990a3e23b407c816106e226844478a45033e025c45c87e9032224140ed81e702b9025e0b388bf011208345fa8973051a241404b81db02a5059e0b38b1b117e28bc55a847b11722d140f6863d158e04ac40281c282cf09142f188fb02cd058600688c1091a1d6c2498759022227a432c851f19322d145178ab508f6099c1038aa917c22f345268661030a029c43481631862230c62c88b90afe306c52781b502c2080c47d825d003603b4350816682b309545328591153605640d3847713d21b1c3d483630f5617e40888c99179a05340c3870b0dd2058439e823d0f1624142af86130a0a1b0c0b4415991fa124c45f88c1091a21a4006850d0a7e095453285911536069c4f489810bf232645e6814d02c208342af81f10d9605620b4c9130521059e0d889cb1872057a0b0cb45145e2ad423d8267040e2aa45f08a4d0cc20614053800d11821234434849302c630c4244848b1186316445f88b90afe306c52781b5040623ec07689cb013e059c19f816082cf057c61c81b112560b0c1f3814a82bf06944ee898d02bd0586055814a813f306c1128c39034a277404f815f8356085407e849702e6045408c8cbd079a237a04fcc1b1182263439d809e82972c6c55a8b450295027e5f0809e82a305440b941598a7e18a20aac89d110221620a8c1150232176c65488de829f1c7449f84bc829b111c363896e82972984581822a8283000c4ce413d8bea1b94088400d891a003207ac63b131a237c6188c1d044216dc3f881cb045e1494531886d023203d209cc11514c6277411780d3979a034a09acbcd019104c631d80da81ff023c21d40f581fe03d424b412f8c760532093c22f13b90496221842905250476133824700dd046e4668a710431046666281b6822b330c0db410b993a1fe2081cbd70e9d03fe665859281fb332c0ba40f5999613aa078c529035103b631281a881cf1dc442040dd8a52210206dc529108500c6018876481af2a343b240d382ce13ea064c167184d02fe54e8c26812b025445f40bb93121eba059c1a1154d00263db80088163124c4b040a78a2207aa045caa901ba07aa017c02f117502160f9820480eb0e0c195403f917226740c880350e89009656d8add03321bf2006c00d117900565f0803e801b00542da8025002a003446087570511009603a80251186231445d8075008a00a2012c8b9002a2284248838d0f62009203cc21f041d01d600a8197001900562498014809b2f841078a95015100fe09880a8802b22f400a800d1276))) (q (ReplayFast.packedGroup 6 0x3a40538bcd11f6037462c8c991396000429688c3008a290c212823b09ce14bc249848d059600341ad882f10a221cc14c89df029a13642e285f50cb2150c4de86270c5a03e410886e10da2103c00b8425117e00344588101116e01ac04386c1010616ca00bcca9002e1964249800d0a1a147c2c8876b0ed21bd443d84dd015a049200bcc1d00be04ec0c78c39037a26340274001800622e400688bb105e000424684930c2a1d743af81110d3a10f4461823b001a221c41786c70022171432c85430fda05c407c83f30761000603888b9002e230c21280030476123424988fd0912122c13b82cb001a22fc1ad88bb105e15fc000800304ee22ec273857f00e2005c60e88c30476123424988fd158e03a4517826700de081c5a28aa9014e18ec618824517c20b2c00688bf06b6316455a88b9105e09ec477872b0e521b1c028885110e60a6402481b500be132450281110a86068c043893d13fa040c40380d3031e30e40de86e919321294293891302be19ac42b40018d3a203c02280010e1625bc2fd88b70e4e1eec5e6806307b232a423a8101016601ac04382ed149601d41ea83a480e3123423e80171186124c47e84890916000c00688bf117222ec417857f00a2203c2fd8045020232a45e68063800608ec56380e9145e099c0378207168a2aa413b80a70c7630c460e824517c20b2c1ad8c59156a18f445c88bb163622fc5268203045e2774293804f131a30e402f81fd121e2c0c04288b3058223ec0d882c3123e271a02fcc1d156a22e445d8049036a0092028cac701d228bc133806f040e2d14554800304ee029c31d8c31183a09145f0835b18b22ad445c88bb117e09ec4778893009206d40808103100e034c0128ca9045e30e40de898d0a4e013e3fe886d01fa125c0b989c1023101262bf8a43156a22e456388bb163628bc0e88b030455005e0018277059600341ad88b911761434246849301aa230c00b876b0eb2012434e4017801a22ec06a8869000605142c881550d8e134434e85f90de61c2c3788775001a1c2c434850d117620bc273896f0f161ecc36480170a960de437440498476139c006882f04f61cac394885110e60a6426484d913fa138a023c1fb036100be45d8213025600bc086821707b608b201fc0db142e03c2001c003001a23044348757110e2992001c0031182003424980a280072304001800f801a12344348493105a0e344ac8729140a01cc4294003801e22ec45f800d11fa000c3c0848d0912122c2498b45145e2b2408e8267040e2aa4105882b163630c462c88c1183622e455a88f3025608d4023863d03da2c0c3b08223118600a46548c99009e041c02489ed06b205b453081030bc603b401f8bcd14fd00fe4e581b1187200fa027cc99001e22ec45c8003008e230c0148ca9168a28bc564811d04ce20ac1038aa9156a18f447981ed0ec222fc1058235001a1e0424684931862316460d88c1033a040c2f180ed139600fc61c81b1179a29fa01fcc31034a2774531821501fa125c0b98115023232ec65e8aa511bd000e460800d092620b400189590e561ca450280b7096100d653181ad0045000e2bf88c31862306c5178267001e2b2408e8661030a081c5a28aa9014e2ad431e88bb117223cc0f685b701da2f8436f8b030912122c246849318b232644e5803500ee32a400181f3179a23ec01d89dd14c6085407e849702e6045408c87130c9a237c556892b06bd000e2bf803506e230c460d8a2f04ce003c564811d0cc206141038b451552029c55a863d117622e447981ed0b6e03b462c89cb1186109400688bf091a000c1718b1b1606088c09588c110d223f4244848b092614344a78895140e147c01f888f02be2b2c61c8a61004900d66188c1b145e099c0078ac9023a19840c28207168a2aa40538ab50c7a22ec45c88f303da16dc0768c591396230c581848d09262c6c4608a43033a009461c81a5009e27740d5821501fa054424b40038afe003c45d88bf117204ac006882d1182123443488fd092614340aa825510b22a6c2c881a7129e11dc36389e90d96173c2138bcd00be1eac4618c9900c60dc4044812d0252241439284bf111e01442c5844910ea1c9c00180350b9a0a0c33640639862306c5178267001e2b2408e8661030a081c5a28aa9014e2ad431e88bb117223cc0f685b701da31645f086df117e2c0c01d89dd0a4e23ec006848d09262c6c521819d009a009404f87f11872096c12f82611206044c31b815a80bf00342de8269140a180438586030e4e12841458116809f30c44c68903188a311c19f87f10f4602ac054402597c20482007c00d091a003c30b88c1071a25dc2498a9b089d005e286800d002e05342ae85570a95005e296865b0aa5003e460800d001e124c051400f801a2304249800f002e1d6c3ac84c9044e1b1c34e402381fa04541524017917e230c00688c1091a21a424981631172005c1b6826f001e0984241825b11fa1224245882f0a1a095453281a708ee00941b189ed12860b74170861913760564042820d00462a2c4c182990d9608fc11b837b0376197a012c00d091a23044348a6508ee09540d388bf1186124c0b188b9002e0db4137800f04c2120c12d88fd0912122c212850d0d4a1f2c540861913860564121820d069e0b74170829b137602145454017801e124c460800d002e) (q (ReplayFast.packedGroup 6 0x34455a847b0cc2061460e8c9909262f8431d8c3118b22d1427b8833048a272c0118c591932307431d8c3104ee0ccc51c8be1145e099c006882d017223bc24680d1156a11ec3308185168a13dc41982451396230c3ff88b903fa124c1b882cb121e2c0c44f8aa9149a178c11789dd006a32a4052899508ea00ba011cb19151e2aa452685e3045e2774008898d18722c0c01181b0801f000c13b8031071a003400080930c9628bc1338a430afe023c3308185168a2f3427b882d17c20b2c31d8c3106b6316424682eb0c9e2224461803b183a124c47e80d10162113c52288a9144a14ec28b8c9902460cd4172826b159228e409f80271066035c47d8245155206c44e58485031e30e40de800e807721a44bb88a280632f34001827717c22d145178267148615fc0478661156a00c45548a4d030a029c52788b9059618ec618835b18b2000400688c30476193c444848d09261be40588c1d115214ec5128c99048a048c19a89cb04d628e42f1822f13ba00444c68c3903622c0c47d82710081008e3f588fa8003000c13b8000801f263400840018006230c006800f091a000441684930c2a1d5c16d803b01a209ec39580228077003c2468003118622fc000820b1172109400684930c2a1d7416d87570e1a20b411d888706b622fc10485cb140a11fc0b882f7144a0bfc014827b121e25a42b2872700c20bc41ec808301bd00a64ef85610d22276a011c35b14921b140068887117e082c05e831b06160c64232803d0046069c42a826d095d008e25b89d30365006611780159396277401a4011809e06ac65482150bb6008a007cb0300322acc47e800304ee003445f882d00920344477857f00222b2409f8a43179a2c6c5a28a2f01762a1400a8c99001a22fc24684930092000c13b882d01a231645178b4500222b245f08267023a081c5548bcd149a23f44778a430afe000458d80cd11f600645598043045e2774618863b01d2029c244848b027e03fc0318527118604d461c898d001e03d40d582211952042c2ed807a80332d1445f8c31000618ec13b8be1179a004456480e9145e099c08e82071552029c2448a4d091623f4006882d00920344477857f1636290c000813f01fe018c06688fb091a09ec175849306b631644798299160600ec4ee852711860114212802913be32a4027898d1872326400c8034809323f4244848b09261234001827717c22d14517826700222b2408e820715522f3452680e9014e003445f8c590c7630c4000820b163622e455a88f3025618f45418b0300c62a1c01d89dd0a4e230c02280291952013c4c68c39009207f44878085009a29845978b3114ee1abc3ff8c9900690136517811d0c7a07b447d88bf019229ec49582c3138e0f9c236807d01c901265f08a2f159204745a28ab50c7a07b447d8b1b117e290c0ce857f009a0322021cb1b0b7601e40694015809a1d0400a4019997603ac0a182590086017a008c00d000620b41ad848d0032185c17580d10926267c13d87290e561b1c02880d50856281428080110c1a120c0844019979a326462c8b45117e30c4001863b04ee2f845178ab508f6099c3308207000222e4581808b163622cc5548a4d0916122403189cb118601140148ca911fa124c095848d001a20b4165835b0afe00640008bcd118622e40018045005232a4212823b193223f4244848b092609dc5f08b45145e099c55a847b040e2aa45268661117e2c0c04588f3091a0b2c1ad8c590c7630c4006827b11de01640a48a4f04e200ec47d89dd01ba1c6401a804f0e2603ac4c683e704b2012461c4019901e17e42fa861d00a60dc404481fd121e0214035849317c22aa4526800d003223ec51d8a5b026e307406a8977030e094c511406b845e277401a87130c9a031406c89170fba1f42029c57f000609dc5f08b45145e099c55a847b040e2aa45268661000222e4581808b11e61234006882d18b218ec6188a4f04e200ec47d89dd01ba1c6401a804f197632f44c68801077e100c20280531871006624984f10b76307400c84b112ee1f742b1406381ba039c47d892b05860f9c51d405f94f602fa029c9730156012605f814b14f5000645d80010092124c028c00304ee00341ad86c50bd620bc3c9880f102a230c0be86a30e52109c11d87bb09b20a6c30b89e90c661c3c28084e700a10126249804880a327f40794049800222ec2f5800d105e053c00840178c5e22ea008c003001a230c11d86c50bd620bc13b835b059620543c9861713d2139c3088851053214b42808a0f0a9d00060018001002e09dc006852d1176079409e8493091a16ac21380110cb225b40298542802f000c45d8001092609dc00685330a5a005c477855f12de1a7200bcb45145e099c03782071552000c13b8be1117622e42bf8ab5036a1b7c52180010a5a230c212823b09ce14bc45f84930912122c2468ac701d2029c006863b186214cc1ad8c59105e2c6c5e6804511f6037464c89cb002e09ec1a9890f04e61e4c34e85f50bf61c2c4b787270f161ee43d983d90092109411d82cb001a02cc23a8101107201ac04382ed07aa030403a40499952018c2868977028a061c37886c90eea0a2c2de80eb09b2219c4bd80fd057a125c31f8173041e04e200bcb45145e099c03782071552000c13b8be1117622e42bf8ab5036a1b7c31d8c31158e) (ReplayFast.packedGroup 6 0x8bd0002124c00288bf091a000c44488c30146230432780b11406001c45d882f04760aac00685eb093900160048005015e1c8a002c8c306c2002c24680030922124c00388bb001e035400988b903ee109401b8017000a0e8402b81530bf615943ca400f97c2230c24680a106c22f340058003000e22ec4178491092602bc56388c1183a2c0c2658015186218ec033801b11ea31642f580d10aca106464c88ef018e03ec5368a4315661274453814f14e223343298b1b195202540078011048a006200ac48d000612442498007117618543ae875f0d3a004c06388b88017002c004c48d05c6124c00182cb1182164406a886905c2124400388bb0012004c4c083dd1185002e057836113da00740198361091a000c2488493000e22ec00580d50026230c45c800503ee109400f87590d3a044413d86c7002a1e54153854280172304461800b003500761b080af13da005c46080671186002c0064017800e22ec249848d0922000c46180d5002622e400e8425006e07dc41780af000a08dc00f87590d3a044436385a70cb217142a1801701f226d40ca81e70a1e26ea00fc8690b220022002c8b9084a00dc0fb83610922124c057868f0aca019448785f500d2001200dc0670019004e30b844e801b22e403289b08017001c45d84e7118208ec1b0848d000620bc2488493015e17ac30b89a301a21e5c411814f0aca134420c80e311de1d8c428865b08ca226417389fd10ae0a1c16986e110f6009a004c8530cb627a435f8110800b20bc24989e90d8e260408885cf0e16109c3938291013a1bea001c005015e12341b080030016124c004886910b9002e17189ec801322fc00388bb001617dc00488c28017000c249848d0b2212440038023117500264628475000a0db4127801b006e0d841378295056a1094001886903ee1434234804b0916122412a8a65034e1e1400981330056260c151820114de0cec0068028800b000c0028007117620dc2488493065200243ad87590d8e0444407400989261234434885c800b008445f801b03ee000c5e688c5000e230c004802d1606001445d85f9091a17d44bb85f7168a17ec56384cb156a22fc248849304aa31640d38983041a290c0058c98800b006c45f802111862c0c01688c500122ad40018bcd091a12442498007158e22ec00f82e318b21e4c01c8a43000a326400585b51689007e24680030926164424680071176124c24880230005002e58d8be1158e22ec4668653003e22cc0458aa9058200944b1800a805b000c24684910926001c45d87570b22035409e802381aa1342010c01b0006124424980070042001c45d8493092220dc2f5850d10d2183440a400980ce0022010c8bb0bd6005200dc0031172001c05b88bb092612442f5838d0962005632c865b09a1002e5f08a4d183630c447d85b7007e272c01089dd11aa050400d4003800e22ec273883711820b2c001803703ee0d844628491092602bc01186db118626c4212823b12f6031c47a800b00ca01b42ee80c3065e005402e40239182000c46288bf00ce0024461401580b6105403f400b917617ac087862a801301140804003800e22ec00185b51689000e00488c1179a12340508007158e22e45598991146e1bdc4618b03113e2aa439888bb0bd618e42488493015e20dc64c8c590006194c52188ef101d002600488c1015e26a2004c009118202bc4778007117622e441b80d08013001c45c88bb0bd6139c41b8635091a002446288c30bb62acc4c88a37179a124c5638a430ca6005443188610e0a3264011800a802b00b445c400b97c2001c56386f7117618e406b8aa9149a002c0538c1d118232ac248848d092607b447d8c59002900b600388bb106e123424980d10e561ca4502896c80530d8401b826f14ad009e2b78581058d00965268c1b18622b1c45d802503da080c12c88fb01da006c01340039862230460e863b1606091400189cb0b6e049c01040259862007c5548a4d0bc603b40128027939627740104025986223540d288f1067e30e409180468043231465585db006900562f18014803730c460d88c111aa06940bc8618802b04c40d8818f002900062488000802322cc5f0801112c61d044b9809a802322cc5f08a870d9a29342db85e301960e7a007c8330e62008400d839309c10036040832080171bdc005400582361bda001c18d0e95000645e8001091a228400680030cae0594443897f11820d6c4618a0105ae08ec17f81ef0aca0c2c1ab4003800200142da88ba80030004006800f091a000c45c864b092618543af844e8007003c000848d1276193c006801101722234001835b118608ec21284930162185450182ff144a047c01188bb042604ac01288c70f0e0034386882d11921cdc274828505e20f64322859a804b09ec014402380aa0ed2008c00304ee000c461823b001e0004246893b183a193c0068a2f04ce290c2bf808f0cc20614446835b18b22d145f08209105a062c45d8ac9059604fc64c8493091612240b8802d05ea0bfc512864b0b8e062445c8ab5033a1fb406b8041084a0fcc554802514522c0c05a80a70b6e063c0978a3f079e277427e8011035e09fc358895e801f000c000800d001e0d6c24980a31112230c32780b102ae0cd4454877f04d62f3400688c3066609dc51c8a2f04ce20b405c88ef091a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x808140400900000000000a000000008000000088020000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x808140400900000000000a000000008000000088020000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x808140400900000000000a000000008000000088020000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 77, 87, 91, 123, 157, 159, 204, 207, 218, 226, 228, 235, 243] 0x808140400900000000000a000000008000000088020000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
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
  · change Q7.OrbitH7.ext p d 114 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

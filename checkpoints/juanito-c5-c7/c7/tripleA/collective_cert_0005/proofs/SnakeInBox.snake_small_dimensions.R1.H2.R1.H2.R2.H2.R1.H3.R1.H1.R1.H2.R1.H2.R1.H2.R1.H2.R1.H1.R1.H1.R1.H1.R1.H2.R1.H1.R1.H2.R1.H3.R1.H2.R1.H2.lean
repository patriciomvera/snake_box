import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe55c3250)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x144858)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x110e1a268)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x10e18d) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0xfadee25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1548f8)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12964b276)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x1ba2744a81d) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xf15db3b4)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x108a0f) (leaf 0x15eeb6294)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x1388c0)) (leaf 0x1ce39471863)) (.fork (leaf 0x1ae2644b887) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x106605262)) (leaf 0x1ba354698c5)) (.fork (leaf 0x3105209411021441004) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x133e6027c)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16e2a453827) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 15 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 34 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 49 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1478de)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x13683c)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1005f925e)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x2b9)) (leaf 0xa213424845))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x12de544a6)) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1c629451883) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xf5de43c6)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x16ced229c)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x13a844)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x13a26c4988b) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1338b6)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1922a44c889) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13b66f280)) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(start h 4 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 35 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 19 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1298a2)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14ce9228a)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x113e2026a)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a625449883) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xfcdf225c)) (leaf 0x3943a8670cc1963084504a)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x15787e)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x12be50278)) (leaf 0x1e23bc768d1)) (.fork (leaf 0x1be27c4d88f) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xf3de03be)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x165ec4298)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11fe3846e)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x108e0a264)) (leaf 0x1b235c69897)) (.fork (leaf 0x14e25c47887) (leaf 0x1e23a4688c9))) (.fork (.fork (.fork (leaf 0xaa14c22815) (leaf 0x136e6627e)) (leaf 0x3ec3f87c0f71e43986b076)) (.fork (leaf 0x15229c44829) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 44 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 21 7 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 35 3 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 19 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 25 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 38 4 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1576a7290)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1378be)) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x13225442815) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x103e00260)) (leaf 0x1e238468851)) (.fork (leaf 0x14621441803) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x130e5a27a)) (leaf 0x10f1f5)) (.fork (leaf 0x15e2a4538a3) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf85e925a)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x1776e72a2)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x126e46274)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x17626c4981b) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x10de14266)) (leaf 0x1f236464899)) (.fork (leaf 0x13a23445885) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x141e7c284)) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1622bc5388f) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 47 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 36 6 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 20 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 56 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 33 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xe6dc6250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x149e8c288)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1358ba)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x12223c46889) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfbdf025c)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x104a07) (leaf 0x1857032aa)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12a64d276)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf25dd3b8)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1626bd296)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x11e635270)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x13225c4a889) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x107607262)) (leaf 0x1aa34c62895)) (.fork (leaf 0x12e23c44887) (leaf 0x1fe3dc5f8b7))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x134e6227c)) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1131a7) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xed5d3254)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x117e2826c)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x13a2644a885) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x101dfc260)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x63e)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x12fe5827a)) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1c62cc51883) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf75e725a)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1706d95b0)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x124e42482)) (leaf 0x1e23a454869)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10ce12266)) (leaf 0x1c236464859)) (.fork (leaf 0x19623c4688b) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13ee764ea)) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 29 5 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(finish h)⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 36 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 20 3 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 54 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xea5cd252)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14fe9828c)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x114e2226a)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xfe5f525e)) (leaf 0x1da374668c5)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x18ff182b0)) (leaf 0x720dc1a833))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12ce524a2)) (leaf 0x1e23b4748d1)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xf4de23c2)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x1696cb29a)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x121e3c272)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x2e05009912c25044018) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x10a60d264)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x19226444885) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0xee15c29817) (leaf 0x140850)) (leaf 0x112a23)) (.fork (leaf 0x1622a444829) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 45 5 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 22 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 35 5 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 39 0 (by decide))⟩,(conC h 8 (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xf05d93b0)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x15b6af55c)) (leaf 0x1fe3dc6f87f))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11b62f26e)) (leaf 0x400708de1b034050060)) (.fork (leaf 0x13225c49817) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x105603262)) (leaf 0x1ae34c49853)) (.fork (leaf 0x18a25442883) (leaf 0x13225444885))) (.fork (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x13e84c)) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x12581a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf95eb25a)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x153876)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x128649276)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x17a2744d88d) (leaf 0xce595242)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1348b8)) (leaf 0x1be36c6989b)) (.fork (leaf 0x19a2744888d) (leaf 0xb5d642c6))) (.fork (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x1438d6)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0xe3dc024e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 18 3 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 48 7 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 66 [65, 74, 98] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe5dc4386)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x148e8a288)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x111e1c268)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x11318d) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfb5ef25c)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x15587a)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x129e4c276)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17a2744681d) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xf1ddc3b6)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14b8e6)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11de34270)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x16e2644b817) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x106e06262)) (leaf 0x1ba35469895)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1fa3745e89d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x13466127c)) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1ce2a453827) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 43 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 21 4 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xecdd2254)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x153ea028e)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x116e2626c)) (leaf 0x1fe3846f89f)) (.fork (leaf 0x13225449885) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1308b0)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x2bd)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13d8ca)) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1c62cc538a3) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12d8aa)) (leaf 0x1121bf)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x14f8ee)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x124641274)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x13a26c4981b) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x10c611266)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x11e23445883) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13be704de)) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(start h 6 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 20 1 (by decide))⟩,(bitC h 30 1 2 (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0xe95cb252)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14685c)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x11462126a)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1a626c4b893) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x12f8ae)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x18c7112ae)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12c6514a0)) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1be27c4b88f) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xf45e13c0)) (leaf 0x1fe2fc5d8af)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14d8ea)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x120e3a272)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x10960b264)) (leaf 0x1be35c69897)) (.fork (leaf 0x15226444887) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x137e6827e)) (leaf 0x1101f7)) (.fork (leaf 0x1622a452829) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 35 4 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 52 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 25 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 38 6 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xefdd8256)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x157ea854e)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x11a62d26e)) (leaf 0x1c23746c8d1)) (.fork (leaf 0x13225c49887) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1318b2)) (leaf 0x1aa34c49853)) (.fork (leaf 0x11a22442883) (leaf 0x1021fc3c877))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13165b27a)) (leaf 0x1141f5)) (.fork (leaf 0x15229c51887) (leaf 0xd95ab248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0xf8dea25a)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x1528f4)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x13b846)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xcd593242)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10e615266)) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a2744688b) (leaf 0xb4d622c2))) (.fork (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x142e7e284)) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1de2bc5388f) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 18 2 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 47 7 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 30 3 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩,⟨(up h 83 [84, 81, 67] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 87 [83, 71, 119] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xe7dc8250)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x1458da)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x11361f26a)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1a625c4a893) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfc5f125c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x1568fc)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x13c848)) (leaf 0x114a27)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf35df258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14c8e8)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x11f637270)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1b22644a889) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1328b4)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12e23c43883) (leaf 0x1fa3ec5e8bb))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x13f84e)) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1d22a4538a5) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 15 7 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 21 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 35 0 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 19 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x148860)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x118e2a26c)) (leaf 0x116a2b)) (.fork (leaf 0x13a2644a815) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x102dfe260)) (leaf 0x1e2384688c9)) (.fork (leaf 0x14624c42883) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x13065927a)) (leaf 0x1fa3e47a875)) (.fork (leaf 0x15229451885) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf7de825a)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x173ee02a0)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x125e44274)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b62744d81b) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10d613266)) (leaf 0x1f23846c859)) (.fork (leaf 0x19623c45883) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x142854)) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762ac4582b) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 29 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 36 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 55 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 33 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xeb5cf252)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x150e9a28c)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x11562326a)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1a62cc4d893) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x2b5)) (leaf 0x1021e420839))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x12d6534a4)) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xf55e33c4)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x14e8ec)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x122e3e272)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x17627c4e89b) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x10ae0e41a)) (leaf 0x1c23646b899)) (.fork (leaf 0x1922a444885) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x13a66d280)) (leaf 0x1181f7)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 45 7 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(start h 2 (by decide))⟩,(cycle h [28, 32, 60, 64] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 39 4 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xf0dda3b2)) (leaf 0x1141bd)) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x14a8e4)) (leaf 0x1fe3bc6f8bf))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x11c63126e)) (leaf 0x400708de1b836050060)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x105e04262)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3105209411822042804) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13365f27c)) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x16e2a453887) (leaf 0xdadae24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12e8ac)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x17e6f52a6)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x128e4a276)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1ba2f44e895) (leaf 0xcf597242)))) (.fork (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x13a2344280d) (leaf 0xb6d662ca))) (.fork (.fork (.fork (leaf 0x1c619c32863) (leaf 0x145e84286)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1e22c4578a9) (leaf 0x128820))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 18 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe5dc4250)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1448d8)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x11161b268)) (leaf 0x1c23746d89d)) (.fork (leaf 0x11218d) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xfadee3da)) (leaf 0x1ca35462885)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x181efc2a8)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x12964b494)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xf1ddc256)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14b866)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x11d633270)) (leaf 0x1d638c51863)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0x106605408)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x133e604be)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ce2a453887) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 15 3 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 43 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 31 2 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 24 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xec5d1254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x15369f28e)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x11662526c)) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x13a2644a893) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x130830)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x2bb)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x13d84a)) (leaf 0x400788ee1d834058070)) (.fork (leaf 0x1c62ac538a3) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12d82a)) (leaf 0x37c3f8600bf16c2b84f03e)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x14f86e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x13a8c4)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1762744d893) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x10be10266)) (leaf 0x1c23646a899)) (.fork (leaf 0x15226444809) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13be70280)) (leaf 0x1f23dc7a879)) (.fork (leaf 0x3a0580a914c29044028) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(start h 5 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 39 7 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 68, 116, 20] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0xe8dca252)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14d69328a)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x113e2043e)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1a62cc4a893) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12f82e)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1578fe)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x12c651278)) (leaf 0x1e23bc768b1)) (.fork (leaf 0x17e27c4b88f) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xf45e1258)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14d86a)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x139842)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x108e0a412)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x13222443885) (leaf 0x1c2374688cd))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x13766727e)) (leaf 0x10d1f7)) (.fork (leaf 0x1d22a453829) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(inc h 16 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 35 4 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 25 3 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 38 5 (by decide))⟩,(bitC h 58 1 0 (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12b8a6)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x10c16d) (leaf 0x157ea8290)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x119e2c26e)) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x13e2644b893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x131832)) (leaf 0x1b635469853)) (.fork (leaf 0x14624c41803) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x130e5a4b2)) (leaf 0x1111f5)) (.fork (leaf 0x16e2a4538a3) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf85e93d0)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x152874)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x126e4648a)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10de14426)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x19a23445885) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x14267d284)) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x17e2bc5388f) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(inc h 47 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 36 6 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 20 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 33 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 26 6 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe75c7250)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14585a)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x112e1e26a)) (leaf 0x1c23746a89d)) (.fork (leaf 0x1a22444788d) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfbdf03de)) (leaf 0x1151c5)) (.fork (.fork (leaf 0x10a17b) (leaf 0x15687c)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x12a64d498)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12c828)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14c868)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x11ee36270)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1b22644b895) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10760740c)) (leaf 0x1ea35469895)) (.fork (leaf 0x14e23c44887) (leaf 0x1822fc5e8bb))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x134e624c2)) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1622a4538a5) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 15 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 24 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0xeddd4254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1546a1540)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x11862926c)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1aa2744c895) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1025fd260)) (leaf 0x1e2384688cd)) (.fork (leaf 0x14622c42883) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12fe584ae)) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf75e73cc)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x150870)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x1821041f839) (leaf 0x125643274)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1762744d81b) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10ce12422)) (leaf 0x1f23846c899)) (.fork (leaf 0x13623c45883) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13f6774ec)) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1762ac5182b) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 46 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 29 6 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(prev h 36 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xeadce252)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15069928c)) (leaf 0x1fa3b46e8bd))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x114e22442)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a626c49883) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xfedf625e)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x2b3)) (leaf 0xf21d41c835))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12d653278)) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1c629c528a3) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xf55e3258)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14e86c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12263d272)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x10ae0e264)) (leaf 0x1f23846c8d7)) (.fork (leaf 0x13222442809) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x1408d0)) (leaf 0x1141f7)) (.fork (leaf 0x1d22a444829) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 45 6 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(start h 1 (by decide))⟩,(cycle h [26, 28, 58, 60] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 32 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 39 1 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xf0dda256)) (leaf 0x3783005e8ba1682b04e03c)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x14a864)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x11be3026e)) (leaf 0x400708de1b834050060)) (.fork (leaf 0x16e27c4c897) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x105603404)) (leaf 0x1b634c49853)) (.fork (leaf 0x18a29446885) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0x10314b) (leaf 0x13e8cc)) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x12589a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xf95eb3d4)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1538f6)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0x128649490)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x13a26c4681d) (leaf 0xced96242)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x10f617268)) (leaf 0x1f636c6989b)) (.fork (leaf 0x19a27446885) (leaf 0xb65652c8))) (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x145683286)) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1822c4578a9) (leaf 0xe45c124e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 18 4 (by decide))⟩,(low h 94 [93, 96, 90, 86, 78, 30] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 24 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 1 (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 34 3 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 27 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 1 6 (by decide))⟩⟩,⟨⟨⟨(conC h 4 (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xe65c5250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xd219431825) (leaf 0x14968b288)) (leaf 0x1121fb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x13583a)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x11518d) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfb5ef3dc)) (leaf 0x3883906a0cc19031461044)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1558fa)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x129e4c496)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xf25dd256)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x161ebc296)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x11de34466)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x1ae2644b817) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1520e414809) (leaf 0x106e0640a)) (leaf 0x1ea354698c5)) (.fork (leaf 0x11e22443883) (leaf 0x1e23a4588a9))) (.fork (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1346614c0)) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 50 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 31 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 84] (by decide)),(prev h 24 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xecdd23a2)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x153ea053e)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11762726c)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x13a25449885) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1015fb260)) (leaf 0x1e2384688cf)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x2bf)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12f65727a)) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1c629c51883) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf6de625a)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x1706d929e)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x124e42274)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b62744d88b) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x10c611420)) (leaf 0x1c236464899)) (.fork (leaf 0x13623c4688b) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xb614c2581b) (leaf 0x13e6754e8)) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 46 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 29 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(start h 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 36 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 20 2 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 54 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0xe9dcc252)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1468dc)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x114621440)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1a625c49883) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xfddf425e)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x158900)) (leaf 0x15229c14827))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12ce52278)) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x168eca29a)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12163b272)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3605009912c25044018) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x109e0c264)) (leaf 0x1ee35c69897)) (.fork (leaf 0x15226444885) (leaf 0x1c237c6e8db))) (.fork (.fork (.fork (leaf 0xb215c29847) (leaf 0x13866927e)) (leaf 0x1111f7)) (.fork (leaf 0x1d22a452889) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 22 2 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 35 5 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 25 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 38 7 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xf05d9256)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x15aeae55a)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11ae2e26e)) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x16e2644b893) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x104e02262)) (leaf 0x1b635c69853)) (.fork (leaf 0x12a23442883) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13165b4b4)) (leaf 0x1161f5)) (.fork (leaf 0x15229c51827) (leaf 0xd9dac248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xf8dea3d2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x17aeee2a4)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0x13b8c6)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x13a26c4a88d) (leaf 0xcdd94242)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x10e615428)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a24446885) (leaf 0xb55632c4))) (.fork (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x143856)) (leaf 0x1fa3ec7587b)) (.fork (leaf 0x1de2fc5788f) (leaf 0xe35bf24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 48 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 66 [65, 70, 74] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 36 7 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 117, 61] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x129822)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x14c69128a)) (leaf 0x1fa3ec768bd))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x11361f43c)) (leaf 0x1c23746689d)) (.fork (leaf 0x1a626c4a893) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xfc5f13e0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x188f0a2ac)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13c8c8)) (leaf 0x1e23bc768e9)) (.fork (leaf 0x17e27c4d88f) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf3de0258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1656c3298)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x11fe38270)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x108609264)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x14e23c43883) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x13f8ce)) (leaf 0x3ec3e07b8f21cc3585b076)) (.fork (leaf 0x1622a453889) (leaf 0xdd5b324a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 44 5 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 31 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x156ea6290)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x13783e)) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x1aa2644a885) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1035ff260)) (leaf 0x1e238468891)) (.fork (leaf 0x12621441803) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1306594b0)) (leaf 0x3e83e07a8f21c83505a074)) (.fork (leaf 0x1ca2a452885) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xf7de83ce)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x151872)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0x126645274)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x17626c4988b) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10d613424)) (leaf 0x1c23644c859)) (.fork (leaf 0x15626c4788b) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1428d4)) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x1d62ec5582b) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 47 5 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 36 5 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 33 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 77 [73, 69, 93] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14785e)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x115623444)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1a62cc49883) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xffdf825e)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x2b7)) (leaf 0x1021fc2083f))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12de54278)) (leaf 0x400788ec1d034058070)) (.fork (leaf 0x1c62cc528a3) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xf5de4258)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x16c6d129c)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12363f272)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1b627c4e89b) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x133836)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15226448889) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13ae6e280)) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(start h 3 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 35 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xf15db256)) (leaf 0x1161bd)) (.fork (.fork (leaf 0x10416f) (leaf 0x15e6b5294)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x138840)) (leaf 0x400708de1b836068060)) (.fork (leaf 0x13e2644b817) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x105e04406)) (leaf 0x1b235469895)) (.fork (leaf 0x3105209411821441004) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13365f4bc)) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xdb5af24a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xfa5ed25c)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x154878)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x128e4a492)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x17a2744a81d) (leaf 0x122814)))) (.fork (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x110619268)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x1c619431823) (leaf 0x146685286)) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1e2304588a9) (leaf 0x1288a0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 18 5 (by decide))⟩,(bitC h 29 1 4 (by decide))⟩,⟨⟨(bitC h 54 0 1 (by decide)),(inc h 49 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 34 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1bc2614ca9b0db9309e32f8600984b197c2e84c238cbe173a610c65f0b99307e32f85ae983b195c2484c1b8cae121a60cc6570909305e32e8286982b19540dc4c138cba0432608c6550025303e5b584ff174d303629b853916d61b5c5d34c0b8c92006c339801c981300843244b4d825a193a5a8cb51169a16942bb85731805301e0ab812c980b12b42d04c0387620eec5d54c01894a161c2d34bff97da01541a782d90c912ff63308bfb8b7a179a5fcc3b7078a2eaa5fbc659095612c432d818703492fd609e864b0cc213ac2b285e497e710dc2f9862097e315f40528beb81ee03aa5dbc9cd176e273a555c893176a22525f3cbe30f9a2f9c5554be397be2f8c5f54be797c62f9c3d24bdf97de2f7c3c34be397be2f8c3c54bef8efe1e045f6cbed0c9a0cb43254bed80ae1924198864a97d71e8c3d587b297bf2f7c556877697bf2f7c5d8876697bf2f6c5ef875697b72f945ed874497cb1cf439f8be18086193417e803f0c912fa65ee8be910392f764078bbb10212fa65f487ff10192fa65828be90ff52c163f68bb30fdd2fa65f48be317ce1fa43f587d30faa2c143c487a515561f2c5ecc7b90d221eea555c7ab0f692c163ea87d30efe1a3c3c04be797c62f9c3c74be397c62ab43bc4be397c62ec43b44be397be2f8c3ac4be997b62fa25efcbdb17be1d1a5edcbdb175e1cca5edcbdb175a2f5c38e871f0e261c5438286f10dd619e43764be997d22f7c5f18be7155a2ec43e887ab0f6a1f3c3dd87b90e8e1d643b487790f1e1e943c4878b0efe1e043bb87670eae1d1439e873f00fa0ddc3264be797ce2ab43bd4be797ce2ec43b54be797c62f9c3ad4be397be2f8c3a54bdf97be2ebc39a4bdf97b62f7c3914bdb975a2f6c3834bad8dfe2eb43804be997d21eac3db4be997d22f8c5f38aad17622ebc5ed87a70f521e543cb8b050e6a1d2c3ad876b0ef61e343c787810ef21da43ac87470e662aac383871d0e2a0d243254aab8dfe2aac3804b0597be2f6c39087230e2a1c1c582870097d32fa45568bb117ce2f8c5d78bdf17b62f5c3c887930efe1dec3b5875b0e921d2c39e87350e421c8c389870900321bac3784be3975e2f8c39b4baf8e562ebc3964be9955a2fa43be4aad8ede2ee43b84be997622fa43b64bb18ebe2ec43b04be997ce2fa43ae4be797ce2f8c3a6874f0e7a1cdc3958aad0e592fa65f48be70ea12fa65f48bd90e752fa65f48bdd0e512fa65f48be10e212fa65f48be50df92fa65538aa50dd12f9e5ec8be30e712f665ee8bd90e4d2f765f08bdd0e1d2f865f28be10df52f965528aa30dcd2f8e5ec8bdf0e492f665ee8bd90e192f765f08bdd0df12f865518aa10dc92f7e5ec8bdb0e152f665ee8bd90ded2f765508a9f0dc52f6e5ec8bd70de92f6654f8a9d0dc12f5e54e8a9b0dbd2f56538865d14dd2f265e4895e97a72f244ae4bd19792256a5e7cbc912b12f365e48956979725545e4c65512a52f1e00486b100152f1600486af00152f0e00486ad00152f0600286ab000d2efe00286a9000d2ef600286a7000d2eee004869300152ee6002868d000d2ede000868b00052ed6000868900052ece000868700052ec6000868500052ebe000867f00052eb6000867d00052eae32f86570ce12ea632e86550cdd2e9e32b865f0cd92e9632a865d0cd52e8e2b8800a974315bc0054b9f8ada002a5cec55900152e6e2ab800a973315540054b978aa6002a5cac55100152e4e2a6800a9723152c0054b8f8a92002a5c6c54700152e2e2a2800a9713002c2a18008970f002c2a08008970b13ec0034b8389f2001a5c0c4f7000d2dfe27a800696fb13cc0034b7b89ae001a5bcc4d5000d2dde269800696eb13440034b73899e001a5b8c4cb000d2dbe264800696db131c0034b6b898a001a5b4c4c3000d2d9e260800696cb12fc0034b63897a001a5b0c007097600125afc007097200125aec007096e00125adc007096a00125acc007096600125abc4a100052d5624f800296a70fdc0014b5187ea000a5a7c3f300052d361f8800296970ea40054b49874e002a5a3c3a500152d161d1800a96870e840054b41873e002a59fc39d00152cf61cd800a96770e5c0014b39872a000a59bc39300052cd61c8800296670e3c0014b31863e001a597c31d000d2cb618d800696570c640034b29862e001a593c315000d2c96189800696470c440034b21861e001a58fc30d000d2c76185800296370c240014b1985de000a58bc2ed00052c56175800296270ba40014b1185ce000a587c2e500052c36168800296170b3c0014b09859a000a583c2cb00052c16164800296070b1c0014b01844e002257fc22500112bf6111800895f708840044af9843e002257bc21100112bd6107800895e708340044af184160022577c20700112bb6004820500152bae004820300152ba6004820100152b9e00481ff00152b9600481fd00152b8e0f4800495c3079c0024adf83ca001256ec1e300092b6e0f0800495b307640024ad783ae001256ac1d300092b4e0e8800495a3073c0024acf800a07340034acd838e0002565c09d00112b2604d8008958f02640044ac5812e0022561c08f00012b060278004957f01340024abd8096001255dc04900092ae60238004956f00040228002956b00dc0004ab3806a0002558c03300012abe0188000955b00bc0004aab8046) (ReplayFast.packedGroup 6 0x373a6e8c0ad0c91373e05081229b9b0b043244dcb82be117c3274dc98c9e2eac642840b0841371e2868d56987b0d443254be78c960d3c69d832b1ac530ae0368ba496df19241b78b11174e0b0c5b782c497af03f4084864f0b7a32142104b058f561ec25f4cbe917bb2f7458287ff10152eb65d68bd718521b6c36c8c2b0dd619d43764b05960a2f9c61d87bb0f7230f43e986910fa937164518d5b1149370e6e186511b8a194c498815b125d370e6e18665126211644974dc5926235044974dc3926234f44974dbf93da2ef44f74dc19b82196c6df86630a1a285a6dfcdbf0c9a28540fa8a169b8336fc3268a1703e628526dfca17197e28526deca3b178628f26ddca4d0ad2292a6dcca53178e29526d2cda50ca236e43318a8718f22a126dcca85150e36946dbc5fb0ca136965438d211509367e5398d9f0cc2092453a4d9f94e629d46cf85ad0cc5368653c8a7b1b42345e68b86649b4336846d286609b6b03f40904db3820a047a6d8c325174d365e0208d969b5f258423d89629b5b35346854dab815a03b26d4c41f0c9d369e5e08ba69b4b29e41298a7a9b472a4c54a4da194f231fc53d4d9f94e6093c53a4d9d8cc204e412b82729b37054c3284d9986a6192a6cbc22d01dd36560ce86669b27168c6c8c6c70b4d363e2b285a49b1b02b401c80f29b171e541a287969b13207c05888209b0f03cc34180f09b0b01dc0fd828a9b0720c41e088329b030ef43344d7f8ad216926bec13d0cc135ee15e86489af3199468b8d709aef189c3314be5827a15943304c61834e19dc6304baf975e2f926bac107023d35ce2d685bd0bbe193c07e8d6f023e340c3254d5f8c9a00e46af4d718c8619926b7c0fd026a34d26b6c0a5026a048a6b5c9610902258a6b4c97512ee065c0d086669acf03f409a81249acb193467a808900b2351a6b1c33706862e9a6b0c5bd0c8d357e02a8cf49abb19143324d5b81f610043294d598cca18fc36486449aaf18843314d558c7e199269dc3510c9535066a08d3a9aa709241218d518c46198a6a7c4ad0a6d3536222844d0ca203f43274d4b8842193a6a4c5230a75351e03280691749351605c80b71751350e07e81229a83059422386509a7f196c5be8b7f093934f60b081670ca634ee227864e9a7301040424d3780e232ec5d24b738a762dcc29b4d35814a0492699c44508e934c60a886509a5f192416286bd057d345e68b85cb0c9d34b6326803b010d34ae25584b1037a196a694c5a50da2168a638c51118e1349e0628ba89a4b192c17084f1069d348e117822d1a0a167a690cd2105061992690c5f50bfe198c13f86509a3f19842b28c7f0bd5331e0c681910cb2196c2b38cc69a3b06fc32d4d1b98e6054a68cc5eb0cc1345e63f825b0cc13456046864c9a270d643254d1195a22b74687cabb174934362f286609a1704ac3274d0982a219425f5c0a717d5341e0fa81ef0a6e3416255865a9a0702b405886491a030b5c1ee4cff8c9a02240a380ee99fb061c0de4cfb89be13645d34cf98c9a0e2c35f838899ef03ac0798ac715f62ea267ac0850c9933ce0ae815702be199432885f30c8533c60e585a099df069432c4ced8b0615fc5d54ceb8a6e14e4285851f174d32161d98c8499d316142c08baa99cf04a43274bfb97f6198266fccdf13f5337666e8a4699cb337c4fe4ce399be27fa670ccdd1491337e4fb8bbf13f133765218bc51489336e327815d0251327664e8a0e99b332745084cd7993a284a66ac5ad0239334e326838707122dc45908ba699a30a7c5fe8664999f11342394ccd97860822665cae3174933262228476998f12a42bd8cc587fe167a661c42f0ca13306097864e997f146428b866303e2196a65ec243023932ee1b580730ca132e63268511071132de2388652996b11c43294cb383561962658c375174d32be0d48658995b0a4c3314c138ca2193c2048c1299570f0405f864e995310e42384ca781aa08a40764ca5978608ac1044ca381e605240924ca18a0214245d34c9f826e03f40924c9d94162f045064c9b85ae0eb41f34c9987fe157c2cf4c6b87d631aa64bcaf9160203c264ac435024203f43284c938a422e9a648cb7b06862de4327815d191f19043324c8d95e62ea2645cb79163e2e9a644cb79174d321e28d8ba6990b0efc5d54c838be21902640c51b0a0614f263fc5c50b7e193c12e866498fb090c1248c7b8c4a198a63cc2790bfe199263bc0f118eb033c639c0d5175131c632685130a1a0224637c0410cb531b633185730bee189a635c3ef01a22eac5e28ba898d312b4258865903b606646304c67895a2fdc0ed865898cb11c43294c6388e2194a630c1ad0cb1317e54c8aa8976f2edc4eb4c5d976e275262dcbb713a531665db89d095572aac4504c579556227a62acaab1139314e555889a98a32aac44c4c4f9556225a5f4cbe9105d2f765ee881a989b2f7440c4c4b97ba205a624cbdd1029311e5ee8812960b2c143fc4c45960a1fda621cb050fe9310658287f2987f2c143f84be797ce1f9a61ecbe70fc92f8e5f187c898772f8c3e34bdf97be1e8261ccbdf0f3d2fbe5f78784986f2fbc3c14aad955a1dd261acaad0ee52ec65d8876498672ec43b14bdb97b61d525f2cbe50e8530c65f28740975f2ebc3984c2f975e1cba5d6cbad0e0930b65d6870297af2f5c3794c2b97ae)) (q (ReplayFast.packedGroup 6 0x38525d7cbaf0f5d2f6e5ed87ae986b2a4454a4c2d8dd630b2556c6ed18592f563758bd4989f1bb45ea4dbd9b7a297a710ce21189d30de7108a2a97df38845124dbf9b7e288a627cdbf144d2f6e5ed879a97bf2f6c5ef4baf97b62eba6d2ca831b4936865368da09c3328d470c4e499466386270fc9e51c3d391e4f18e1e976f272c5db4e3593922eda62ec9c718b938ce4e28c5c98b7270c62d4e139382316a62cc9bf18b138ee4de8c589b87370c4bd4c33986625a26e1cc3312c92f264a88bc8979b253c5e44bd3929a2f4a5e8c94b17a12f3e4a48bce9c7338e45e64bcb928a2f32619cc33179538e661989469c4f247c7134e25923a389a714c91b1c51388e48c8e289c57245c7154e11922a38aa71ec9131c7938fe4888e3c99bf337c71f4e37921a38fa619cc331c6d337e619890e9c5b23dc7164ce591ea38b2717c8f31c5d338e4788e2e9c6323bc7184c9d91da38c2721c8eb1c8539164748e4299b333647224e4191ca3912619cc331c8133664738c339866233a66bc8d3186730cc45b4dc1986622ea555c8911555315e4478c569c3b223462b4c559116315270dc88918a9314e4438c5298a322146294cdd99ba31426e2c88118a130ce6198dc499bb220c619cc3310cd33864358c33986621326ddc851186730cc41a4e17907230ce6198822989330cc4134c4d90123132625c807189536e66dc8c48988f200c6244c339866311a6dccc33100931163f18c449c2b1f846224c438fbe310a620c7dd1885367e6cf8c40987f1f646204c33986630fa6cfc7db186730cc3de4b0598661f025efcbdf160930e661c8b0498671eb46198798975f30cc3ce4bad975a2eba725ce4b175d317e54b8c5e985b1b646164bd58db630b26d0cda117aa367a70cce191c2936f66de8db89c33386470b4dbd9b7a36ea70cce1919c136f66de8cdc9c3328e470c4dbd946e36f270fce1f1c3538867108e1c9b7f36fc6e04e1f9c3e335a710ce2119b136fe6df8c9c9c3f387c5044e219c42281a6dfcdbf1409387e70f8ce29c4338846724dbf9b7e337a70fc9eb1c3d38864f48e209b7f279c6df4bcb92862f2a713ce271c2138a67148e229c5738ac7124e3d9c7a38e271fce3f1b8538de71b890b1c7539064718e4095572aac7094c5798ae38ca62acc551c69314e6298e4698a331447244dc59b8a21fc6274c479002311a61fc7d7187d2f6e5ed8bee986730cc61b4bdb97b62ab2619cc3318692f6e5ed8bb0986730cc3a98c310e2e30ba616cc2d18521bba6dbcd211b6d3afe274865896df16b412786629ca339443314b15962a2dba675cc8119d5371e6e386629a0702946814ebd88e2194a668c2a319a13aee5f082fe97e72fcc3314bf7895a2fda75cc4730ca53ade0aa86509d6b049c3274eb388ea194a5dacbb507f13ac6239865297672ecc1cc4eaf88521942756c42b0ca13aae21686509d53070c32d4ea7834e1962752c38b0c993a8e00e86489d43179c3304e9f8862194274ec4230c9d3a6e210864e9d3310743274e978c3e198a74acbc109f93a4e5dd83aa9d232ee41904e8f97660242746c14f0ca13a2e14d86649d13127432d4e879786153a610cc7f1841309663f8c249d0b06043294e8384e61982740c3890c9939fe1c3864c9cfb0e343264e7b858a192273cc2c30c9139de1a7864a9ceb0d5c3254e7381161932738c1c10cb539be5de81d49cdb071432d4c2398fe308a735c0870c9939a61aa864a9ccf007c3244e6580361922731c64d0a220e2a635c0d918d5398608184090c9d397e3288b45168e10c272ecc9b0c95396e05680ea95df03bc07580d5019e2bbc5d44e5985b6192a72bc49b0cb52c2e14f82a30cca19842dc85e698f3348463c865096072c0c58583e29bc7167c6f185a29cab2ef42664e5382ae057432885f30cc939460ab815d0ca22fcc3324e4f8b0e16243344e4d895a159c2cf4d178542198263fcc7f1a2d2fa65f48846975b2eb438d4e4b975a1c626e2cdc5114d39266e288a89c8f37144554e4591f223f2721c8f911fd390647c88fa9c7f24844924e3d9242249a71dc9211245370e6e189349c73370c49b4e379b8624ca6dfcdbf13e137066e08a189b7b36f451f4dbb9b76293a6dccdb914ad38d66e288ac9c6737144574e3191f22402717c8f9120538b647c89049c5724844944e29924224aa713c921125938966e189389c47370c49d4e219b7e27ca70fcdbf13e938766e08a1a9c37370450e4e199b7a290270bcdbb14a138566dc8a589c2737144584e119b8624f26d2cda515112f765ee882c9b3f367c53b4da19b4229f2707cbe9109131fe1298c7f0cc1383633084eb0bd1382e11a8237175131be2be857b18de03b2704c57d0af631bc0754e0785560a9c3344e05808208b40754e039a8e0542700c24f048617926ffc11d197a093c2f24dfd80b204826fdc4e70c952cf61ef8b3d07b933162b28cc49bf3356c2b2859e9bef15946fac3ff07b937ce5f683291ba204726f8c2d70c9137be16f82d50cd137b632583df081e0d626f5cc8517560eb41f04de997c201041c34de797322eaa603cc070c9d36ce0518db29bcb146c29d4de38ac233b26f0c66504ee19426efc4dd194137765938b2b1985376e3278407066e107a6ecc4ab0cb600ec6ea4dd780a22e926eac4ab1a56061c32d4dd386c60da45d34dcf820a) (q (ReplayFast.packedGroup 6 0x35e46b883e11eb62fe45cd8c071cbe2eaa7dacf5b07c21b1c7d34fb38956395a7d8c5311ab139be1238e6e9f5f2f541588c2c9f5b351c7394fab8c5a14fa739cd150d0239ca7d4c3ad075e2eac676855f0b493e9e1f383dd0ac232127d2c3e70d8e0f827ccc8d51f312ece2928bb29f47144c28685111a72196a7d0c1eb03da2e9272ece5d0c91379e72f8de69f3f2f8473f4f9d96fe14744d28a1f1e013e6e4d281b513453e2646a8f889f33391471f4f8786da3e1a7cbcbf916993e563318e970d9a35da7c9c8c111ad3e465e7896a9f1f17cc2f78bd70ca13e3601c8e5a9f172fe45e38d269f13391471f8bce9dfb2f2c4cc89b31c6631244ca89af1df93e1e69b83651f0b2efc5d34f83943e149c5104e9388163a4a7c0cc87191d3dfe6e586649eef3ddc3314f7d934a06cc4d14e93855a3a4a776c4671dda3082697c2ad1a5d3dee4c18997136638cc4f08ecb1c9228c45f789df1c2626b44d789a51346264c0d9897d174a25dc0d1897499132e0c6444f798c5a35da7bbc4370be635427b8cf710cc53ab608180fd1d593dd661b8e0b94ca382c5314f7384522ea27b8ce5302ae354421b86509edf13946a74f6d895637e27b5c66109b63a845bb853c9ed318ac29e4f679ba619445d380fd06ca34227b2c36d06ca2e9a7b1c3e50d760f7a7b0c651020a3d7e0678d9a9ebb129c29d8b570b4d3d6e2b9857719093d66324864d064e39f45968e7a9eaf372c7424f559ab214cc2d34f53986e36927a8c1231e9f038c6cd4c738ca2048c6cd80a1015e31ca7a6c35f06ce19a27a5c9610312258a7a4c86501ae218a7a3c403095e167a7a2c187007a39926d4cb251b513d0e5c18ba69b030ee46c04da9963e36a27a0ce131462277c5f74f3f888a3534328816516993cf60c28ccc9e770fbc1f58baa9e732e3c6864e6f830639ba683c4eb1a0d3cde0998d4298c3318432c4f218c920b5c7904f1d87ba2cf478e4ad9990e3c8a677cc870a792b5e32682f51cfa0d841b38ba6996732cc56b8cee96f32de46064ab98c9e04d413e80fd1a860494125824d1a8a33045a68ab915b22e9279ac4ab1de93c9e4d289a31e4e12343344f3394ca33a45314f31906602ec4184d95832a3652643c51f190d3cbe030805d1749349e6558d269e5b03145788af707be0b8c7534f2b8cb600f467e4df197da01546f88e769e531eec03587b89e4f269424789a29e4b25dc0cf897495eb342c57a8cc09e4714f4369853899fb33f432d4ac5958a349a790c6491e4214dc29c84ff0a0e147c5d38db106b62ca478c4f218c921b4c251853d0a4a146c28f8db106b63c645848b290cd22e9c179847f1af53c7e08e8699023d3c765c98cec9e1b3c342d24c89964e322278dcd4519cd3c663248dcd0d8239ea78bc5bd1b513c5664283de9e2704d46a14f1197c203aa787c0ff02493bfe5f680551af5337607f81229b630cbc6d84f0b943e28842958f0a9b832b646604ec185ae37da5d8c21b042e2ea26dcca650b16298a5d6ce17175a310462588291b72311c4298cd918a22ec4626882b107e21645ee8c45108a216c61888751c3a3b046e088711c36231c4618cdd11b2235c46a8e251c5e38c47218bcd1c46384471f8ec517a62f445e7896f12da25ac4c2898112fa266c4cb89931c6a26cc4d78efe9e1b1b542d04f0b8a522e9a784c0b917513c1e3288f0598d63a7a781c335174d3c064c389831d92266c4cb89b1135a3bfe7198efd9c2627844ef8ecb17de28c47244de1888211346f04efb97c203b277cc665088a194277bc0290c9139660158e590c913bd629c8b7718193bce0ef84ed0cc13bc617c866897b726444d54ecd9322269a624c96712f130ce619897e9797259c4bf4cdf99be2f2a71bce371795390e4688e429c8323447204dc59b8a22e266eccdd117d335e42788689b7736ec4374cd9909e21ba71cc825106d311e412883c9b3f367c6234c3f987e311a6e1cdc3186730cc71c8cdf99be336466b8dc19b82337666e8ce199c236ee6dd8e179c2e31246dccd9f1b712c561b98b149b3f2c146cf4bad975a3b32725ce4b17b530e67258c3897bf392c5ef4e159c963852777ce4b1d99370e7258dc29867392c6194e399c9638e266fce4b19bd33667258cd899af392c66b4dc19c96370266ece4b19b933867258ce09b77392c6dd4e179c96385a624ce4b189136e67258db89b3f392c6cf4baf9c962eba582ce4b16093b3e7258ece9ddb11a42ee4eeb8a5a122a774c52d060d3b9e2c684929dcb16342444ee38b1a0f22770c58d06093b7e2ec85d69dbb17642d94edb8c0a16c276cc16904653b5e0fd80769dab07ec00a4ed384820382768c28903752f8e30185d297bf2f7c5f14e1597be3852766cbdf0f853b3e5ef8ece987330e47664baf975e1efa5edcbdb0f7d3b3e5d787c49d9b2f6c3e24b0597b62c126d2cda5151d36865348da0986f299c6d04e199c322982724ce4914c1387e70f8c369c8f391c61b4ecb9c3e28a25dbc9b7176d38d64db8e349d9326d471a4ec79316267a762c989133d389e4c589a097932f244b94bcd979a25c2716ce2d1c4d33966728e269c4b38b47124ec399ca3892760c8cb11b530a646488da985f232446e4aab90f22aaa618c87b1555383e707886097d32fa442f4c459c1e217a5f1cbe3188930ee61d8c449c2b2f8c70a4bb19876) (ReplayFast.packedGroup 6 0x13ac7004fb5962a101432586630aee15cc7da865905c20f7c59e8bab173212b42d04fb5962a198c2bd865b008210143258fb50c9e3d6c6818f6307be2e7632480551ee13ed658a86630ae615dc202864b02da05cc7da8b9d00aa046432482d71ec62cf47ad8bf917562d345cd825f1d412e767da8a031fe22c54331857b0cb63d2c02085770ae63f144dd887d151603e46c480f5080a212c3258f0514b629ac0be894102da05cc3fe8c5f1a063dc438a8b3d07be3ccc5d58f5b17f22f145cd8b9d1732238475089770b420a84124826704be091c12281cb145a199461a8a8119ce2d347f689d91f0636940808651120e30dc4668f771fde1f5467a8d1503d63e84561cbdd1086216c43a8e1d118a23646718e2317a625bc6228c3118523b0c5e68e15189a20ac41f885710e2386c46088d7193a38445e8896d130e389c4c0899d1c6a2b0c797805f0f563f3c3cb89b1187238cc62089e118963b2c4148e49107628c44298bef10da277c6288e13117a26b446a89991c8a3e444be4fb5962a198c2b98577080a05b40b98fb500aa04643248f631eb62fe45a6825f1a3e2dbc3304fb5962a198c2bd865b008215cc2bb84050c963c142758661054209143328d031ee22cf41ef8ced175616845e28b9b0a6635747f685f30ca13dc617182d7204f19240c38e649e1f02847874c05853e30143324fb79cf22c8c6bd4dcb8266193a782c22f0afa198a7abcd031c112c2e6b18dd98b5617b27b7c4eb1ede376429b4b15962a40ac33182a30cc2192c27590290cb61b5429b4b158c962c54331822f05463e3433086490aca13ac79c8b0b1eae381605883ad1c0a2eac2ba865a9eaf192416b83dd0b3a14da58ac64b1c1202c4056864905ae2c5433082a11eae3c143278f5b1f493c16332813d1c1202b432482d70af6196c02080af014202c42b985771e0a372c742844508da113432883e7202e2fe45d482571e7d3c1630986090cca15f42bd865b008203bc70480ad0c920b5c05780b10ae615dc7828b351f6e35e48138fa71f2e0f9a7abcb150cc229ac15086651b722a0462f8c3505462a2c6d28c37027a15f42bd865b008203bc3258e09015a192416b80b10ae63d5c7b88fb50c9d3d5e6e58f571d0a3544236863107ba166429d4f71816202b432482d7166a15cc2bb87fd1ee23a141ff84791f4e0f9c307843517f235e47dc86509ee33fc405880ad0c920b5c59a86650e2a15f452d85770ae63f142bd89bb0cb602bc0508d8910fa212c0b881571ca63dc467989410ca2241c6aa87d5119a3fbc635851f0a4a146c2918db117922d442cc853696a302b432482d701620f846818b511736100c5d58b49168e0ed473d8f411d5d2f265ee884310b621d470e88c511b23854626882b107e215c4388e1b1182235c7178e23188a30c46148e2517a62f247e5866509de138c2738a01190e19644c78f4b12de3b1c5978eef1882312c414883b10a621b462888bd11aa38c47088bd112da3f9c4b58bcf1c7e3914470841b1d263f62597c7bb06e21ee259ac5930b1e0f7258ac57d0af6196c02080ef0c963824056864905ae02bc05885730aee15946818ec107c2100c1fe85931eb6193c0998e850d3e3dfc0ab8cf31ca619946aa86510b7216ec6358bab168e0ed47578b15166a148c3344eab9d562cbc74f4b31965a2cc46614f5788d63d5a807ce77201e34ea817c2ad174d40b615186610ab62c2a815c0a51c1140a60528e04a04f15cc70480b11f4e0f9c812cde70c9d408e08181209e0b03f408186510be63c12810c25f022e2d326f3cf7f0ae6379a80fc0a102493dfe69e8f7e9e732e2c79c4dd99bb21962602c4ad2036301269cc1ef1a71407636a8f0d203718cc29f50198cc2170475050178452035407750158cb612ac809c53b0c5a364a808c1430249403e58f8b7119dd403615086649ff319245f68ff8a017033c05080f2a01314ec367853ca00f39fc5908e80a00b0eb46765003807a396a7a0cb110cd12dd65b18b751ba52bbe2d1862d0a7533760508cdc9ebf19440858f5e9ee7084c10c8f7315dd3f9e4c3899b1c6a3e0c5168fe69a373d847f18d1a9fcf260c7f38997134a268c4d981b51c662ea44f08f251e8140062b190009bcf394c0ab8de69fcf28b47f350018b7a16a42f64d1b8ca23fac07e8d1a9fff03546cd4feb84563faa7fec9770d4625d27fdc9610326258a7fcc0ad02393fde4598e6111693d064be8ecb132639244d78f409f2338fc7c84fe384ae3f8a7fac7bb06d61ee27f9c8331f1620c27f8c8b3020622d27f7c86518d6218a7f6c0ed194e033c5d44e55857639527f2ca1f1442397e0fc81f71749379e6f38e5f19e63dee5cd8baa9fd33e0c7e58a2d130e266c71a8fe91ef626947f289a29fd7086412280af1e793fa65168fcb1fcf3e0c7804fe5836a2ea27f1c2131d053f8666b8baf187e38e27efc9a50d4a268a7eec5250a7536465c4857f1b22378a7edcc870a753f663328bab19da171c6b84c2d97aa0abc6164fd7815204727eac5691d053f4e4b0847d12c53f465d58ced0aba169a753cea70d4232ba7e7c9a5134606dc0d786669f9b029408e4fcb93b612c44ec4fc98a6235727e3c55f0ac22eaa7e2c83317f220c27e1c5250a753f066438d549f7f25dc0cd89749f7b0a943344fbb9eb60f827dcc0fd16993ede2b985930d8e)))) (q (q (ReplayFast.packedGroup 6 0x2cd46dd4c47966a311a6cfcfd31b3d385670a8c4c9ddf3f4c7774e479c0a391a619cb351fa630ca70fce051c3d38667678e189c732cd471c4e499d9e39226dececf1b792fbe7028bee9b7f38146df4cdf9fa62cd466f4cff966a20a25f4cb3510552f765ee88449fe32bec5648ba89f933c140754f7b96de09243304c0798fe09847504f438a6e2dcc29d84e11e852fe66428bf9180d409611785a49ba719346e98ea49cf700f45f54c919efe394c6484c8d882634ea57ecafd19193c86121813d02452df6325832905ae39da6ffcbe101d531e62078d3a987738ec62c8ecd9fbe3b325ecc1331a85322632685111d4a322429e4e0f97da3f32730c1091cc21942622cbdd188a212c70788310d2e20ca70acfd31c2a1f543e98bd918753f7e4dc8fdf137538165008e050cb23bcc5014e05940213a45014ecf94ba3c1452d4bdd97ba2cd640f80b110413f4e325871505c61c4a707c8431c1d30ee7778c3a9e973d2c7e98658a05314d46f84f398c963c1479c813b027a2f9409981730cc2193c7c6864905ae362433184eb19a136267048f5b01620f8279ccf3901ee3624814865b0af22c5424c8f05014a03ac5f08f8d0c92192c151866109d607d42b28b35205a3b3c7028d7a9e73362432582a30cc213ac14f86650aca3ce48168bfb1a1a3a8432785bb18f2356c6818df11bfd2cd66e882d70cb619242878d5e98f33c1458a861d03ea192c27585651c0232b463c8b690cca3e3432482d71c0a37dc1ee8b351d0a100c1fe8f7f02ae35545be8c871b6237c4790835b0cb639ec6ee83831a7136263258a6b1e0a296c6c4887d162a1ff462f8663151615ec2bb85730a26196c4dd804117e2212c6e88fc50e2a40946ad817d12823dec2c785650ace3f1c5328661150219644c78bbb05423d2c7f585111f46199461a87d51abe01640288da50c921eac61b8faf075a3fbc7e48fa70c9e23847f888cd17d13f2650184ef14013fbe7a48fef0ca13dee8128d5b0c9615ec32d804117e2374458a860d0c2215cc2bb8f7b0542199459e83df175633b45cd8fc90b413d5e0368371174a2efc6504f7b967a0f7c7bd8d18a04b192c2bd865b00822fc46e88b150c1a186c28985730aee3c147c68e090c9202c405790250cc20a8428885091f462fb408a8f570b36163c67f8df107ce344c6ef8bf906723e9c6604cff8cca03bc7bf8cff1aaa19446438c6b1d553d5e58a85090a22382405780b10c9615ec32d804117e23744306861b0a263d5c7428fc11f76193a7abc3ff1ead3f063328f0501de15dc7bf8cff1bce19441f18c6b0b263aac7e050258aee159476083e11d0a3d6c8124c05888a11e2706c5bd1c1940763ca8f2f0f2d2e2e6428c9a9f6b25840c78962999b063405a8ccc973b0f941ef8f6301622e72701ce030ca12e76324803b173932c620d8f8b16992c865908cb0962b2c5407b8fb49e7b02ac10d8f3c9cf739ec6bd8b2916da321a767cbed1bfd3ed67da864b162a05cc2028ecf171615942af866105460a8433186650af615cc32d8bab1ba240747ad8fa7193602c43248aab80aa04726e8c04105ae37445ce501d8c9e157c5c586630ae62eac5dd857b0cb601042b286610ace19647f585990ad23c1480e811d00aa192464d83ad16922aac29b501d8c9e2eec32d80410aca19842b386591fd615a405880ad07ce2d2429b8aab8c92196c33084ef09ba138c741853b1bca09646438db117723e846e68189155601647374ecf962a10147da864b1e0a05b40b98ecf053e0a8c332866109d63ce45fe8d0d1d42193c30a8c7f203a301480d865b0cb216840f78f6f19e232b432482d71ec60f74058811d00822fb402c8d2b1ce236640c28adf1e5e3e2c6734ecf962a101432586630af615dc2b9865b00823b3c3308d03173a2cf41ef8bab173613ac7504ecf962a192c20286631d9e0a8468d86649d9f15ec32d80411eb60f7c6818b9c9a372c542028fb50c9605b40b98d1b1a0637c408e4b9d85c22e7432c4aab8cb6096412b8ba51f422ea40d88d1c9a37193c331857b0cb601042b98577080a139c27584ef0cb2345c68d8d03173a2cf41ef8bab19da2e6c2d085331ab92e7616b8b9c9a3719846db85f31a353ed658a80f71f692fa65ee884310b621d470e88c511b22fa45558c2919c638b45e68ecf17be3134415883f10ae21c470d88c111ae32747148bd312de3b1c6208c4b105220ec429886d18a222f446a8e451c562f444b68fe912d62f3c71f8e3d120e39047948fe11b893b3e3d58ecea037164480d4fb58c962c54535817d128205b40b98c5f080a3ed45c5858f0aca159c2cc8a650cc22a0432c898f05460a8412f86631516199461a857301ea03e46d28fc7186e397402a81190c920b5c1d68c9b1f4e3e5a72ec5370cc615ec32d8f4b008215cc7e289bb1f0636241328a0110fa28b44ed884b1e0a296c3fe84e30a7637946438bb91cba362c7ad8d631936192405681870f5631bc7b88ea30e2a3e9c68982b3167e0c8c5908c4f10ca233409287d519ea34543dd81491f42241c7df8bac9cbb09945008245048e097c1248e5d00823dc438a864f1fe223845dc8f4b1f8a362442587fd119a327c32889071eee3fbc59787d519ea34540f58fa11f7e2b0c3ca8ce717f20f9c64d8b43189e1eac5d64e5da04202b45fc8e5c9f6b192c7da82a30cc2) (q (ReplayFast.packedGroup 6 0x385a6ddc7ff1b75367e3ff8d9e987f1ffc61f4c499b5e3122723d0711c8d30ce67987ff18652f2e6d78bca99bf33cc3ff8cde979b36bc5e64dc599e63712622cc4519e630a2617ccf3188a30ba84fccf3117942766d7896aa13741c44ee4bdd97ba21d270ace15108142665ee8876a12f33cc460509599e62312849cdaf12d942466d7896ea11f41c44ef508da0e22782845ce15107d42265358c34a10f265c4be8e79936639e283ec7bb1e5241f283fcb8120fd41962558fdb181e137456c4f018a762dcc5c08ba6989b313463a86509ccf0a7c15186650cc2321c275853e9c1b0a7c1518e0d0cc9319e3248c8715b214e432d8bf718ce061c0ee8e669ce341c44c38983133a26c47198bb71ce23c044ef904320c931de0528c769baf375c0905085895a14e26e0cdc11699420e6a38fa11cd542065168f831a3d3dbe7b78832995f25f473cc9931a3d2c5e5898b171cf1347e8388d1e98c301040774d6b8ca604ec07b8e8498772f6c61d4f318c9614446409053064633ba6edc64f0cca3b3c2298ddb190d2fa670a87ff19e636bc838883f10ae21c470d88c111ae327461c8c41189620ec429886d18a222f446a8e451c562f444b6865112123ca471f8e4b179e30fc4b58e391306335c4cb8dc5136639045db8e371796264c68fc9af1a3d2c563088b14a03b362c80e864e9ff70a842758ea09d4f3a9c32c4c4597ba21f46224bdd9c2a2f7441f8ffb0c9e2fa4798884a9ff738545ee8d83107d36be6d786591ff635ac32d4b4996922d2c6a54abd9b4e339a606c51f181934ce32984351a6538563ff8e149f6b192c5d38d6309ba34ea6b5cd6b1f6a1922733ce67157a2e926b4cfbf1ad2018c5d24f459e8a19226cac659030e084c6ca8c61195e0724012866698db31b45d5507f96ee2e9a649ca1f1926288283ec3750ca141ee62a90799e9221b27fec987133626744c68ffd130141de46b8c9ca0eb2fb408e4bff89ce2ffa839c0fd1ad941c64ed84b113b141a610e9068a0df3dec1218f94a0db02c408e501f820a407a767c66508a63b3a5fdc6610aca2fea835c3ff08f12e565ca8b9b07c541a62568658a0cf341429b4b9f9d2e2e7c6a8506592fa384c4cc89aca04f18a42d24ef79dee409a831c4ab0a6d4186275864aa0bf1984751c4eb1a193a363288f871d19302660486771d454176801865a9a7b059469e864f08be199282dc64b09d639da82cc69501d9415e1ff8df70aca0ebc7c58f629f2703047c94bad97c201045d68e7e9ea710e423c4c358cca30d46dc8f529baf37f46eb4fe7864a2e62778c2f51de132fe65f8fe70c99415632790538c96358c73450518a22353a827cda71a15413675b8b011a11412e6448e68a09331d4823cd9b15c63ada578c44d0c9e198412b8e8315e23cfa822d00b1751410e4c78ffd131941067ad864ea07f36dc6ab503d8cb240ee12c81db1d0540e67c58fa4a06f04f41ff86529f5b198c28085f11aad35963268d651f4207b40288fac9997366c6658eb695bf016c56f4da19e0a331277cc27504fa3be27b8cf710cb133162558cc49b7b36f46d04bdd97ba21725f4cbdd10b5385670a8be89fcf144c0fa86629e5b02e47964cb198fe32c255cc27b1571408634d90209eaf019c7ab4f3f889a3cfa811cf7b204539be0ee8e6e96df2dbc7f34e739ce6193277dc0b11df53c460588f109f5f3ebc32450359d42105c1f04f6d8af63db2819c64906520b5c32482fb1af540c62558de30af215d46768fc71e19330e6db8d769d270b5c3254fcb8af63a5a7dcc993132a3ee44c74c938a3a324a7a0c0a70c9136be7fd8daf0cb52d1e32d8b518a1e14da759c65308823aca5e4c653089a3aca706ce0d0cc133ce4598e6111693eb67d6864c9e373c6c3274fb9931a3ff46244c2b80ce30aa68fcc5d1ce2277c7c8ce1318b63f7c4d44f179e2e193a765c6510be63a7a5ccc649015200ec014818700aa3992707cf7b1c1d2d0e429885510963cc471c4ac38cc614446ab4e198c9a10e470c4cf58a2214f270cc5111cfd387e76489b11c6627844d68e1313be387c4d48e3b13ba388470c8a2d14613e5e7778c391fc2407272ecf2f1a1534de3dd87b91fea34dc3284fe18f7632ec3dc4cff8c922ab40088c4e9897312c67f4f93817a2ea27fbce231c52242464e8ff71f2539c64f08e1f17de39c25efc32b174d346e26d84e1174d3da67b48d509837196432d818918353d2e3258325056a2ca473a4ffb9ff63d2c3244adf80a62e926ccce1f1c4239c65188e489f0319942f98f8096f339dc5bc8d3a99e3144429b4e9d8c9e3a743648e98982f149429e4d8580ea361460b4f6f9a4e20c26d3c3391b4d406e7bd82431d2d3eee5f680b10239345e2228d169b4f0d1c6d38f2e9f832fb40904fd79fae192268bcd170cc9313622084450c9e09443324c3197da02c40924bad865219325bccb1f16f13f4e5be864895fb2c7c2568b7996f214e2563cac715f93d0e74090071e853f9e2b482691a193b3e2f98c8e9fe303cc7f880ea955702b45554e059c0a3b3c7f34efd9d9e381477e4f019d9e38147804f9d9c0a3b3c7ce4fe99d9e38147f44b35966a38147e98ecf175938867028e209b872cd47e98dc299c33f4c59a8ce09c2f2cd47e98e16988b31146184e4b9fa6392a61ccfd318712ebe7e98bae960b3f4c5824dbb9fa6) (ReplayFast.packedGroup 6 0xd341a58b6509ba139c3d58659131e392c61f8e3910aa21b4628909f11aa391471f8bcf213a2e6432d89b90a1a12ac2bd853b0b3e364c64c90cd186e3e747da8bb9164a4364425813f07a6383c6bb8db717462dda866c6650ac22fb432590e7053a298c86690e51e660a542c083cd048a2d045bb8e991aee309460f8edb0ba92e6648488cd0ca23d245ee8e1d212a23648458f291dde3104625883b10b221c470d909711ae38bc7118bd321222fb432480ad193e237c64e8e1117a2424c4c3899b188a38945e68e2714d628b47f58b991096439461b8be921b22b3c6de50d797da1994325865315c60ffc6328651053a198c32480ad193e237c5458c5f1b46439c5408da5218e1ad4662887d14d61f5486b893f121223343288f4917ba387484a88d91b06422c7948eef1882312c41d885910e2386c84b88d71c5e388c5e99091193a38445e89093130e362c3d58e4b187e38e442a886d18a2427c46a8e451c7e2f3c84e8983133a31147128bcd1c4e194c1ff8eb1145a37445bc8d3b095a12ac2078659131e26ec5cc89971c6a212c1ef89b318ba16545328c3721b233fc61950c3a18638fa876c659131e214c5e3899b10da2ea46288f252163427c4c088d5132e39144d98e3f176e2f3c8584ae395c643b2646cc8d1d4143b633086650c96194c33186b707fe159468384eb1c02348c65650eb993e35bc20880b11f4943a609f8fcc992b04dc64a4ce98c961ae45328a63219a0eb41d78ce8a1cf099c13885651a060472866c64b0d6a19446628bed14ca298c14a82350b0208dc7b08fa7175204fc1228fcca1b324246228bdd1c3a425446c8e25179a19447948eef1882312c70a883b10b221c470d909711ae38bc7118bd321223b1c64e8e1117a2424c4c3899b1c9630fc71c885510da314484f88d51c8a38fc5e7909d1306265c4d98bb718ba2fa461990d9219943965318e0b052a3d826c2c26704e22aaa662cbed0c9e04dc64f80fd1ade30c45a68d03015a02bc2b086491f161ae41f34ae38c961984275865317da15941ff8d0d1d423af47588f7b0c26340c78f864f08262b8c662865a95c7374469d4efd9c963bf26b0cbed1f763f347d34da98bde15cc6bb4bd784ae31d27c7c64f0b7a3e3c5eb8da9190e15fc6b04b0181b23dba6cbc66303de01046cb8e6b195a2acc5808ae31b09438e7c68291155543866118c8e9b33159c16e83dc987719240598cc71cc92dde5c08c8b184e3a643038b771f233b7c6124fb39f66196a776ceed08c131767198c5d1fbe26b2619d08d19e630cc4ca89af1f2230ec847909b1b31437e286906298cb194c63286cb1d6143767ca85350b3d39e65978e789a530c941978db11f57137467750698cb641a45cc84e30cb212b47d58d28963f1e5c8558b1f1941436e26e8db0a1b32c8c62750d78cb6435628684ab0a6d434e2738d4e98df2bbc6bb4c7d82fe3e8a765c0a50cc619441228ecb0be631f42bb8c6b18dd43466208c4aa19f3df473850cd9fca2ef46494c539872314a865c66302fe3e8c79c8e96a19310d46b786509947328c68a4b359e4a2cd283bd0a11c3641da863cd4102e23ac2862c6b7195942be8578e38a187391443690b311a93ffe13d8ffea14f18f429c4c49845608a46a24dbf993a4282606cc0d0a7136f67f28bb919253bf661f8efc97df214c8504dc39b8638da77ece371c72370e6e18e4098a7310462187d519c33fd47254e139c26423a696cc3f1c7141a65f6864920d232fc6ef8d2ca0d3321c7ed8cef201241a42778659210b00a45fb4c678cc614046334ef78c92029c77b865909ce42126b4c1db1b29347e470841911bd319e2f88d7695c339ac65f8cee9cdb17c46a84d2d990e192432d803b0a7234b425884ad20d219640c380291cda2b846334e1fa0d2387a860c9bb0cb62bb47cd8e0b218133266648652a16342c468f50bf99ae2f3c6e2909d1c82260c71b90be9f13427c7c4909c956b261c4cd8983132e26cc71a8e711a3e268c4c98ab51ad225f26ddc33b1b012ab6556908b10ae426461c8c41189620ec429887318ae425446c8ce320f6425c46b8c9d1c522f4c8488dbb19c2314c84f88d51c8a38ac5e89093130e266c71f8bcf213a260c4cb89b31c6642346228e2d179a3b1c71a8dc51c8238dc77e8bcb1b5e26bc709908f17de28c46de8a2f1b7e426c61d8c4919e625dc4ba81a1214d43067388c36a17f26747c24aad8c92313c556800d001e199a7c2cbcb133236bc4d98bb71a3d39e63dc8e7920fa3e1285ed07d174d38ee71d909aa177384485ccbd1212542de4328f3b10c53e666288bcf213e3e6273cc7bb18561ee277ecefd1796410c4cc8e78a16b198c2868e96a14f219443180dd214d42ce628909ea163264c84e897ca14b384471f8bd1179e424c85250af9c9630fa856c865166942ae3ca83470f2d42a65e7909ca14f036c33350a5a13a39c2851d07d0f71428666c8c51213e23547228e2b17a2424c738909d179e30a671f8e3d120e39047a48dc399ae3712604cc090c91387e2b4859e9f732f2c4cc8daf135a3e444d4908f1c762fbc84d8a311b7e28bc5358dbca0ef425c83b505f8cc2159482f4daf9b5e3ee2625c7ff189541c68388e1e9c0b41c47024efd9b5e41c477e4f9da0e23e7259ac7ff1b5e41c459a4cf399e61ffc6d78dc299c31ffc6704e178ffe))) (q (ReplayFast.packedGroup 6 0x1f544a0817b0cb626ec77b8c4f1fe2212c59a4aaf95c62afc7c785610d3a2e743258bed155e194464f80fd02ae35bc05880ad0242192435c8c7920420f9a557c64b15c62e7455f82a10d3a0a8c33190e31f1e365c2f98aaf0d720c941978c79190e319c6d88b7915c234ea557cae3173a2afc32582a10d3a0a8c33190e31f1e365c2b3865917da19240568039155604948008c0904be0994123824518ce3e5465f8b6b07023e8c2868e6b012605ec04a816f0cb62abc7f88dd115d2365461e8f931579365e2b48bed1ef62dc40908aab01fa192432886b9064a17cc6438d9709de377c7418fdb18fe16546ae4d97a01e2de469d8ca115c3165469ccb7b1ab931e62cc8b789f1f2b8c55f82a30cc61a745ce864b17da340c78f8c9f024a3dec12f8265048e091432890011c9a167c6338f95096212ac5b58fa30cb605ec0b78dd100823fc47968abd21ba34ea55ecd63157940065718abf0546198c79c817b1c11408607e824504be3dec15186630d3a0a845fc8f8b0bde15fc6c88da91f624082871cae3157e0a8c331869d05422e743258bed04ce13ac2b28fbb0242438c32785bd200217b45b88ddb0ca23e3c6c28fcd0c921ae463c8fa4a1c7192c5718bed157e1a7413381210546198c1508b9d01fa19442f990e71b0a192435c8325065e321c87185e30b762e9c6508c0f98ce16747ed50e389d635742cb8b78957f2afc3278661173a16f4325856509d63a8255fcabf15c6192c5ce86610aca04cc82f8f7b16e22aac32483250cc213ac75085bb194233ba55fcae30c9604cc55f8d5b0cc22e745f68663053e1594275905f1d4238048718b710b7637cc09086491b6203f408083250ca217f4607865b045a34e4020809315c20dd46cb4c0f981e12ac7334abf8c9619842758abf0c9e19845ce856517f92afe325866109d6192c5f68ae302662afc33085650cc234346818cd4957f192c3308ae317da198c2b284eb19a238043278d031e3d2e76571864b0cca0a7c15086630cc215942758ea11a1a2dc45ce8abf06fe0c8c67a8ef520fe16745614abf8c962b8c332869f173a356c1ff87ab10fa25041fe829f0cc60a84330856509d634342d48b711ef6301c7508c5f1b462a2c53f8da5145a29ac4668c4517da1f5455f86490d720c9464990231e3e335408f8e090c9e237c0bb813b1b06362c80c85c31bd63e8c425908b187236c45c488571882428c79990991896392c61b8e1d107630fc84a88531c7223644398cd919c6386c6288e2d212e3fdc84f8bcd11ae2f4c46a8c9d212239147158bd12126261c71390b71e92335c6e28e411c7a2f3c84e8983133a3e1471b8cdf12122f540a682b7057239cc7d950b78ca2241c85b8e3f217d408e330856509d6343432486b90cc616a475080b1014a02bc7d290230c9e40d469d502397360c9435c866517da04cc20d90231f1632c466d86511a762c341a3833f194236c4610853d0bf22e0c2ed8edf1dc611941e38463168a3aba55fcae30cca2e746ad829f0cc60a8433085650c9613ac68685a916e23dec7508bed1f1a02b401c8aab1b1a2bec78f811f02ee2b243278d5f1a2a40642e18add157e2acc0a4865118263cec08781111da63b5c06f8ab7164201d25cecae30cca0a7c33182a10cc2159432584eb1a1a3dec7508bed1a063c7c66a864f02e604ec704859f0956196c6e88b9d082e34ea658c13301fa32c2571c65307fe2b8a56cccef15b2328432d8bbf0082351c5704ae395c6194c632864f089a3ac2632c64b0ca62b8c6328bed026e3314090824504be30c40928d35015a340c32485610d723e947c58f3f1d6133163298d4d1d6135ce7118bd29993194c21a8cc898cb3194571864b0ca60ffc699865117da1984275856520be35cc7504c658cc619842b2865307fe192c5718bed09d63ac47008d4d1a06047a571c65315c60dfc1ff8cb695c7199462f8da30c96194c49f88cd188a2fb43ea8ae3053a1ad45458a2d14d60ffc63290c71d6219444848f2910fa3bbc8738f49198a31045408bdd1b06362c6258da51c3a422c41d909510b223644388e251c362f3484b88d71c5e388c5e9909121ae1ae4192832f19d243ac6498c3711be32747088bd12126261c7138f9909ce1eac7da8659131e392c5e0899b17d230fc4258e39027e3f3469a8855048e041c4368ba518a23efc8584f998c96233449f86530cca2b8c51683ff18ca242414e866310fa19447a490c70d6a33143ea8f291dde31046258d831076435c35c832f064a29ac5458c5f1b462fb48738a811b4a33a461b8eb121d6237c6228bdd1c3a425446c8e25179a422c42c88711c36425c46b8e2f1c462f4c8488c9d1c222f4484989871c4e362c86a89bb0f563ed45bc8e4b0a0212b461f853d131e38e47ce8855213a21b47cc4d9981423662753c6590082329c7538ba90332420a6cccc4517ba387484a88d91c4a2f346c1908b10b221c470d909711ae38bc7118bd3212232747088bd12126261c71380b1015e02947d38d99109643b286bc93f0cca192c3298ae307fe319448488cd053a198c43e86511e922f7470e909511b2431c35a8cc51b06422c3ea8f291dde3104625883b10b221c470d909711ae38bc7118bd3212231147128bcd1516317c6d18bed21ce2a046d28d8b14d628b432480ad193e237c64e8e1117a2424c4c38e2721ae) (q (ReplayFast.packedGroup 6 0x3d1c2bf8fa91b9a35ec5878e4f16062c240528d6d043a39d460584ef1b3942ae0bd8f7b1daa198434e8aab0c920a8c33182a10cca2b8c5c785730c22382460f80b10b6a37346bd8ee1161e3aec257853b1fb618f41568fc70b41314e6208c531dde1e543cb90ab0f761ee40308b2f177a30aa5fec2a30cc6393425684e70c2214da76ac64b1daa3dec5fe905b1ba2196c6838dd1211a196a683c6630d6e341c6d08caca0b72b8c82d4c13815a015478f4bfd8cca2ff476a864f089a304c1ff8eb097fb3b547bd8ae30aca0ffc6818f1f00aa192416b905a98273b547bd8ae302f22aac32482d720b53b5676a864a9907199419b8d63190e320a76ac6531daa304c3318ae30aca2ff47fd85e11ce605dc58a8d9519de374416b82e10cb6192432c84ab0a1a02b401c8055005a364c2cf853f1cca0ff45ab818f1bde3a245898e5699df17845718e769ce715943298bfd1ff617847bd8ae31556192416b8e7697fb13ac33285651daa2ff46c2864905ae2b8c73b4c1385460a7c76cc6650aca13ac5fe4ed58ca613ac7bd864f02662aac32482d715c639da846c4eb21a938ce719908c98232f4c8484e0f8cc208547074c0b808203ac1158ff0985b30b43244ab181fa048402a864905ae3e9420c8d1298132e4460d4eeb9f3639c260dcf7b16da306c7758c1ea0a3139c8284e6f80b239ba657c0550152359a860c987133638d47058c37130643044cb8ba913663c946574bb9977a30f63ca879721560ce45d34e87943e288428e90529d3b113423c4fb58aca34026c4c0791a1142f64a08bdd1c3a425446688d92116215c4388e1b212e235c71789091c462f4c8488c9d1c222f448498987133630bc7168bcd1d8e1f543d58be8965f1ee459790bc95f70ab46434b719a5a335a5d7c7ab175d2d9e3248fdf0a6e14e4291866905a639d458483351b9a2d9c6434d95867639a27efc5250a7135ce6b990909dd73bac2db4bb7813e04140924bb3965a2eca71ace35176e3f7c4d850cf8cb626ec8674c0d98fe3e02697cd2f0c91328e318853aa0df14342558aeea0032fdc3244b6b8c7a14ea871c4a70cd1380e1428e02973b11345ce864e9c1f09547414b9d84ae02e479f4ef99a822e9477c8e029e070d047814abf9c162eec7994ae395c62afc34e8b9d0c962fb47078d5b21c62d6c271832b065e2dac32480ad00722aac6c6812520020994122906f1fe2194465180cb01a6024c04a8c0d21a6365468250e38c962b8c5ce8abf05421a74151866321c6193c7078b710d8e356c57d86b9064a36246338fb49b1340ac6c44afb8c962b8c5ce8abf05421a74151866321c6193c70783ff16e21b1c6ad8bed0c9202b401c8aab1f1a3634092900104ca091457d8ac91cc2319c7d88ff11ac63a741e583cf190a3a1c61e84e71f6a19645dc8323164630240c78ab11cca302c0138c11002e3b5476c81110462304c73980cb0126365261ec64f0cc62dc46338d6318792dc67bd8b71155619241928c8719de377c6948fdb1a7317c42cb8d5899df3dec5558649064a1ae45b88cef0c1634e46504e0fa1c6193c5718abf0546198c34e82a1173a192c5f68e0f15960ca435c8325065e321c5608c671f6236c46b084dd0b92091c7678ad90ca12b063258acb0d72438c3278ae3157e0a8c33190011eb602c40528fa49597192c5718b9d157e0a8434e82a30cc6438c3278e0f17da1924056803915560494800826504c6091c1228e611c9a3ec432c8c0915962b0486e8b5b09c60cac5b58d771a8e41a47d38b79079a14f431586311a952de62d2862d0a7941a683484ab16f1351e0168bf71819437663386490c9e2fb46b18e9d0766378c8188fc717ee196c016867721ba19446538ba918d2351c7d08e6b06463ed286ed0dd1879383e7bd8b711c1e3eec55586490d720c947d38f8f990e17bc2bf8d589f63198c2f7857f1b223ec46d44e739ce6051474250e3a1c62b8c55f82a30cc61a741508b9d0c963e3c7878b1f064a0cbc6cb84dd1bbe303c6d84d97865e0c9435c866317da365c6338db1177e34e46db85f31ca6194407e8121048e380a69ccc8716f234e469d4b1f8c962b8c5ce8abf05460a8434e90e31f1e3c3c43e83ff1282356c5458a6b18be2a0461a8f83145a198c4668bed0c9202b401c8aab1f1a363464f81252002097c1328247048a2bec328890718ce3e547f88f6f197e2dac1c08fa30a1a2c7c7358e790faa024c04a816f0cb626ec55987ab1ba22bf42738ddf0cb2263c6ca8b231fce3c940668c4f109642b257ecc3d15fa2af47c98d949e1f2fb478786c70cc63dec5b88e0f1f7604740908aab015e03f432486510d720c942f983e1190e2abc6fd906509ba13bc6ef86590cb636c47ed84a70b3a165c6ab8d591aba355463f8b9b084a3a0c6118e950426176c2ea8ba91dce3b6c5e381b5183e30745c88b16955f403c5bc8d3b194234e62cb8d389b2f16745bc4f8fa1c62b8c55f82a30cc61a741508b9d0c962fb47c785670ac219644c78d97155e2d9432480ad1556327c1228651120e3fbc63e4b6589ba2d9433183251b62377c63385991fb531f65718b9d157e21f4325834b0f2e1eac26e8b6505462a2c1508a6b18be438c5408c351f0628b4331869d119a2fb432480ad00722aac0929001048e09146338f951cf23fcc5d3838118fa3e8c286852f1646) (ReplayFast.packedGroup 6 0x306a581c66103b6192416b8b030ad23a0c81d82550c9e2ea45e38fa695f73dec76a86610ca61a74555864905ae341c1518663054219945718afb016240145ec864f1cee344c2718d630be2146c6ac4afb9ef63b5433086530d3a2aac32482d70546198c150866515c62bec2bd850d09563c6473a853695f73b54330865317fa19647bd869d1556192416b8d071b9e0a8c33182a10cca2b8c32d8c091af637345878afb09de138c26e90ab169239d425785331afe1654584905b0be22e9c1998bb2a0b714cc2778661191e31fc7418e1f07b939d62718de3055a39d25a4c6611fd6010415186630d3a3dec7828b8f1e7215cc0bd8c611ee631d47418bc518fe095c5a48baaa1573b54330865309ba138c2778b0f17fa30247bd869d1556192416b82a30cc60a8433290ab20b630ac29a85331afe18bc5848d5708ae10ec75d8ee9087d35fe33285a51afe3a0c63f8d5d0bde17c48178fc69613192416b8ae31c9e2c246894c2b9b26378c31e82ad185542ae8558f3895f7194c76a86610d3a3dec555864915c60b5c73b4b698a6e14e43088b6915f6378a683c64b1daa19843298d0708063dec34e8aab0c920a8c33182a10cca2b8c16b90a70af614342558d93200a3c64871c53b0a6e2dcc6f2852509c62e9c15490e2a00b2e4c80250a78ca2341c8538ed50cc2194c1518663054219942f98f7b0d3a2aac3248f5d17c602c45c983ad023a33b46f88d550a66364a5f1c6531daa198415186630542199432885f31a0e429c7ae86c707fa100c7bd869d155619245718be317222db46048c1f095a139c60090d30b6a364429c8fdf1fa2185c7708c871c0e10346ee8d2f1d563a4458c8eba97c7194c76a86610546198c15086650ca217cc68390a71eba3dec34e8aab0c920b5c36383fd08062b8c6bd8dcd161e3aec180830317c63b745b386650ca217cc7bd84e309ba307c5c38f550b2e438c292853b0c2e2cc46ef4f559ae23d5461150e389c6165c72782a51ceb377c7ed4b679b9a35ec587866516ce39d42cb8b6a9ebb3b5433082a10cca164c60d8b6b8a4a3552853ced50cc2194c15186630542199422b8c1b214e14342558b6b1b25429e76a86610ca60a843328d5b0d3a115c60d90a70cb2114c3278f7b1556192416b8ae30cb630247ae80b1024639dc60584ef1fc5429e25684e7214e364a7aec6531daa1984150866508ae1a7460d8f7b1556192416b86c707fa100c151866315c635ec6e68b0f1cea344c5948b091bbe3d743344e759b9a35ec5878e7516ce2c248714c1b9ef63b54330869d1556192416b83fd0806356c1518663054219945718b8f0af616743088e090a6e14ec86980b109c6148c6438c1b1f6e37345878fbc9a0f192c68386511ef63b5433086530d3a2aac32482a30cc60a843328ae305ae2d2c2bd850d206212ac1d6859f1e3215a41568c0d0a6d2d2e76a86610ca62ff468382a30cc630245a58b1521c23b54330865305421a741518f7b1556192416b8b8d0ad2198c33286510be62b8c6dd83ad19da378c6aa85331ced36ee6898dcd165239dc606c4ef09c6303474150e18ca63b5433082a30cc62d2c58a8bfd18123dec34e8aab0c920b5c68386510542199457185a51e8e15fc7d48dcd1af62c3c75d830117c63dec76a86610ca61a745558ae30c920b5c15086650546198c58a85a50afe3ea46e68d7b161e161c7a390e11a2636ec1f450e19ef63b5433086530d3a2aac32482d715c60a8433282a30cc62c542d2857f1f5235ec6e685831e8e167c2f990e1161e19942c18e751e962c245b48c171c9d438626e853321c13d2e7a58e751f022dec6114b4b9daa19843298bfd0cb2196c7f58c091ef61a74555864905ae341c15186630542199432885f315c605ec5a58d9d0ad239dc68984ef09c63a0c63f8d791f0215fc5948fa91b99367676a86611ef61a74555864905ae196c5fe8c090cb23fac0bd8b4b0546198c15086650ca217cc57185a51e8e15fc7d48dcd1af62c3c75d830117c6367473b8d1307d2138c641c4171905367676a8661054219942d285831ef61a74555864905ae2b8c3278d9d0a4a323c61184dd067a39d25a5c0410546198c15086650ca217cc5718f05171e2fc430985731c1231840588f071b9a2d2c5d58ced172a35c2683c64b0ca23b5433086530542199422b84551ef61a7455586490546198c57182d71a0e15ec81884ab075a364c78c858720b6381a683ced50cc2194c5fe898f0cb23dec34e8aab0c920b5c4a08907119a311415086650ca2114c4708ec3179a193c66e845708b229ac54082a31516317c61a86630faa2b8c32d89bb18123fac6838b151ad6212c5818b8d1fde3fcc5ee908b10fa215c70e8871212a386c46c909719c6235c7118c9d17a638448488bd11d8e424c702909d179e38fc72288d5213e314443688531076312c3d58c529a0f3b54330865b17fa19647f58c091ef61a74555864905ae0a8433284530c9e337422b82a30cc617cc5718e7709de138c8558d070ad23a0c63f825717522f1c7d48fc71b9a0aac15682a720b6321c7278d5c9a0f3b5433082a10cca114c32784571b39416e257905a960719242d28f470afe3ea46e68d7b16062c3c727505b9b26378c31e82ad0a7230ae6ef853a9b3b05ec76a866117fa302432d86591ef61a74555864905ae0a843328ae30b4a))))) (q (q (q (ReplayFast.packedGroup 6 0x250448388e1119a21f4845864f0ca2314c625883b10b2426470e909511b2338c7118bd32122341c63386631f2a142461e8c451d862f3402080eb045608a47c18a2d165e097c1238abd1cf2312467b8f9315ee030c725884b12ea3f3c61f8853130a38e44398e2720ed2cbe329816f012a024c4a0890711c22334845864f0ca2314c625883b10b2426470e909511b2338c7118bd32122341c63386631f2a142461e8c451d862f342f98c7b1f0628b41508aab023a302c597805904ae30fc6d38ce7168638e478d8f9315ee030c439884b12ea3f3c70d8985212e389c46b8dbe965f2c147258c2d0f762cbc643842516f6323a85bd08b10ae426470e909511b231146718e2d179a21c470d909711ae3274328890718a638446258bd11076424c429898710da389c628909f11aa391471f8bcf213a39c47cd8f7d17522f145d590b71f5e38e461f8baf160a1ee483e8bb92039302e60581229ffb266c7fe898e9a0f341c8078bff0cc610e476a86611ea6199415083ff196d3d4e8078d0717fe198c21c8ed50cc23d4c0bc81371792193a7a9d00f1a0e192c7bd8aab0c922df427783ff201e341c5ff866308723b547bd8f5318c6431c6a6844515e205fc6398b151b6e2b0a5ffd00f1daa198414e82a30cca2ffc325500f8c963dec76a86610ca61a74555864905ae341c151866320a21444150866515c6403c68984e31d5a020403f8b1517e63cdc32783371ac63f6c64385f11f5a12ac6ac83851812401477f4f378ca2194c07e8e511e6e3adc0718e849d5b192c76a86610ca6341c7bd869d1556192416b82a10cca0a8c3318511201e138c5718d1320a23f3408e8ead0162193c7d2840f19053ab66838ed50cc20a8c33185111ef61a7455582a10cca2b8c090811d01fa02c405786510be62fcc21b8f05171e3ce42bd817b010630240778d7b18d60dec7564d078c96341c3ea8ed5150219844668c5f15c62ff449f8d330cca368c35a829d14d6198c5458a2d07fe369475e8eb1086a185c309865121a621f47a48659131e37d45c98e8304da04fc13781371096193c46f8f330c9237b41eb802d17ee167a6f6cae3119a1f546838bfd127e3b543308d330cca29ac5168a8118be368c14e8a8b1b4a198c1ff8ebd086a21f43288f490c2e434c4c78df517261ad475886131d0604fc42581370c9e237c799864912122f7470e909511b2338c7118bd321223ca47778c411896385442b88711c36425c46b8c9d1c222f448498987133631147128bcd1d8e360c6c587ab0cb23dec6898e771bda0cdc1a184e319262e9c60f8be90b6a30dc7728a65157e16547f58cc70a76306469f4f3392122f7470e909511b2338c7118bd3212219447948eef1882312c70a885710e2386c84b88d7193a38445e89093130e266c6228e25179a3b1c6c18d8b0f560b5c1d68d131cee3ccc19b84e3186e387e6498be89d0702c476a86611ef62b8c555906d1a8619246f8864f05ae13bc6898e83081e15a470f83de9beb2ff449f8ed50cc234cc332829d0cc6341c1ff8ebd086a24244668c4510fa19447a48bdd1c3a425446c8e25179a1f547948eef1882312c70a861721a6263c32c86131d622a0462f8da31516369453586b51ef62b8c6fa813f026e1eac425864f11be215c6c58d830892112c67188711c9620ec7118e1b187e214c5e990971c7221b484888d719ae31447638c9d1b8a427c7088e4111aa2f4471b8e45212638fc4c38bcf133642744c18bcb132e36bc6098dd105ae0b5416f865b13721924793803900aa36cc016907118763dd2609cd13081e0f9a6fac3ff1daa19847bd8ae31556192416b8df51d0613bc73b4df58ad2387c6fa4fd58cc241cc12c8fd507b934ce5fe8d0707fe2ffc3318d330ca23b543308f7b15c63af475890c7089a35343278d6d182604dc64a8d430c9237f46f880b1015e340c16b84e307ce2e346898f8b207b369c6604bff9daa19847bd83ff1d6211346a684450c9e194409b8d43024237f4681805117fe15a481e8ef897fb341c76a86611ef605fc0bc82a105462aac33286630c920ffc58a8bfd01620eb48028fa9023a048c6f185ef1be235342998d5497fb3dec68381791556192416b817f1daa19841518663162a0ffc150866515c62ff425590d51cea3c625fecf7b1a0e05e476a866105421994151866307fe30143288dcf17fa1964555864905ae05fc58a817d15c6196c60480411aca3fac6e68bbf03b62da460b84e30a6635fc2ca8f1d1a06383c7f88122982f3b543308bfd0cb20a8c3318b15054219947bd8aab15c637c47e68fa3182e2c0a5b4ce7516d1301621a8c049a0f192c6838f491ef63b5433086530d3a2aac32482a10cca3e0c5358a8105462a2c62f8c350cc628b457d8d5b10fa3f0c05883cb07aa40140918bd91c1220cc4258d930c9e237c25584ad1b16196c4c78041217a052c0794fc39daa19843298afb08063dec34e8aab0c920b5c1518663054219945718fc3183614342558f1921c6364a60dc65315f63f0c76a86610806356c7bd869d1556192416b8d071b9e0a8c33182a10cca2b8c32d8041202e306c27784e309ce19646048f731fd635ec6e68e8317522c3c75d8c7f04ae3b846ed864f087a10ec6898fad1ac5306e7bd8ed50cc21a74555864905ae2b8c73b4fc39daa19841518663054219942ce86111f86) (ReplayFast.packedGroup 6 0x42d432d8c6702e22b8c865805100b237441ff8df11c9a30146b38d1309c619643288da71fd603f457a8d0b18ea096466550b58cc642d428684ab08de31ba865cf77054219946988663156a05e40bf8d0721963e8c2378435192a43246d4865104be03f464f80ad1a0619247e3856117f2326a7bbcd0720bd34c668382a320be192a55ac64b156a194c6838ae31a620a8415186650cc614447bb902b1e72319c6bb90111ab605b457784ab0cb637447ca8d670c9d3e563318d071aee36dc7ca807f1e9d40463298d3105462ad468386630d3a40ac79c82a10cca319c2888f770ca22b8c74281570c9e359c16b8649015a01548088d8ca0572ad43298d310546198c28882a10cca341c571816f00f640ac6338d771f2a193c6b38dd1202940ae68386531a620a8433282a3156a198c2888f770ca21a74040901f010605ec7a48bdd1e523bbc4849051131e19646d48a8b14d625044668c4518be2b8c782902b1f9215ec2bb8e5b01de21f442580af0cb626ec7e28c751c3a37448458bc51e4a425442b8bab11b221c47d78e251c362ebc5e6909718863b1446b8c4b1c5e20ec711885317a621b48488c51213e23547188e1117a2424c7c68a81186a381484e8bcf1c7e391470488e09f1b13ac73b4d319a0e417a55ac653156a19941508d0720be192a7cac6631a0e3e546bb86511b6e03f46984f4f9e9e194255ac7d51282194c68388cd188a317c32587ab156a0a841518a6b145a198c5458f831f1a3ce46338f7f0c9e237c6c18d8b1f62422c61c8c41189620ec42c90991ac63e5432889091e523d247618e4b10e22f3461f8c571c72425442a88d920f6338c84b8ff711ae2f4c64e90911c222f4484989871c4e357c6ad80f71c9a212c4c7899b1f523e9c6e8865b1eda2a0443e8be918693ea6466908b18723104625883b10b219447a488711e52392c61f8e3910aa41ec84c8c57212a23646718ff717a64244484909711ae32747088bd12126261c4cd8c451d862f347138c5f1f52192443e8d8517d22a048444d5f8ca62ad415186630d3a1f547c68f391a0e319c7bf864f1ac63e54328864b1d0a357c16b8649015a34526afcd070ca62ad415187d51f1a3ce46338f7f0c9e2b8c6b34d638c962b8c284850d1ac6196c6e88d129eff194c55a82a30cc61a743ea8f8d1e72192c6838ae31efe356c07b816d1abe3e546bb8da90ca236dc07e8d9b1a123d44071806904be091c64f80550c920b5c7d48d131f4e39726afcf7f1a0e194c55a82a30cc61f547c68f3918ce1eac3258ae3197e3e8c284850d1abe016432d86491ba2344c6b18da72052238432982a30d3a3ce46ad8e4d131e196407b884b02da03d407c8a8b145a29ac150894118be37e46f18a8119360edc61a8cc101fa3df27c5c0b1022a340c7d28cc10ac23e2a7bfcd070ca62ad415186630d3a1f547c68f3918ce2a2c15087ab0c9625044668ae31d0a3dfc0ab8e530ca2241c43e8d7718a63e8c63885090a1a312c02c807d1eae30f432d89bb1c2a39e46e88e4b1a2630fc6488d631e06311c5a18ba711c221644398b2b0666426462b8e1b1d5e425484b88d911ae338c64e8ff71c222f4c5e8909121262c0407580f3045631ac1f685611e8e37c472785351b252c064668c451d862f344c38e2700b201445358c5f014a02bc050884b1602314484f88d51c8a38fc5e7909d1be2139c275898f15023fa461a4f8d8ca60a8c331864b1a0e2b8c0bd8f8d0c9e38246338d671ba2196c255850d1b263de429d4d678c96344c73b84e31ac538268158e090af63d6c058865b1ba23e927c6c65302de3e0c15186631a0e3e346b390611f2a35dc3288db701fa362464f50619ace341c32982a31f063e34633816f02f62a2c3318a6b0d3a0a843d5864b18be2b8c284850d0cb626ec6e880411a2639dc6b1906109de139c6ef8a810cb20ce40758c3518163fac114825f1ede342c07e8b2e9acf194c7c18f8d1ace212c68382a318ce05bc5458a2d14d61a7415087ab0c9625044668c4518be2b8c05880ad015e028432482d71a2639dc7d2906109c6139c26e8419150230f44c78ba711c230d461c833916522c9c6168c411e321eec70b8d9f1896196c4dd8c471686385442c887310fa426462b8e1b212a425c46c88d719c632747168ff7179a2f4c8488ec721423e6c5d48ac504ae339a6b3c65302de0a8c3318d07014a359c0528d070ca60a8c633816f02f6198c34e864b15c632fc284850d0cb637440208d131cee418427784e70cb203ac6058e6f1892097c55e4f8d8ca605ec1518a8b0cc628b4535869d05421eac3258941119a317c5718f05205638242bd85770ae63e3443e884b016202bc050865b13763fbc7e28dd118c22f748458d131cee3e9470e885720c2106484a88711502238446c8e1b186a338c7fb8bd3212242dc07e8bd717f12ad63258d0720bd345601c8055024a051468a4d679f2a35dc3288db71ace03f46c44f4f81fa3d3c64f4f7d8cb63fac4dd8d0718ce3e0c33188cd188a19444838f9518a63b0c43e8cbf0a1231c46258bcd1cde30f470a8e791c96215c61f9099188e2d0c70e8873212a386c46c909719c6235c7118c9d17a638448488bd11d8e424c5808c51213e23547228e3f179e42747388f7d15692c064368cd910ca218c5808e38981719847f18c0a965f194c0b780950126)) (q (ReplayFast.packedGroup 6 0x3d7c3274b47845a2d1a857c2d7005a1922835c44120d5390e3d5864b1c8a390c4708dc51b1642bc66b4e13935a335c7098dc51c8e39045188e371c763882679ccf317962f6a5d0cba11829313612b8c4c9c7738ec5e589a896e3391472188e11b8a360c5b84ca5830a3292837c57b20de371a81fc28d207d3f1e2098e6897172e2c7e34c5f8c960cdc1928d129c0b381462f5089a112317a6d1cda318bd34ee20b8d3a9d8302c405280ad1d8219225edc9af17b5426643890989c2b20ec70a4bdb97b6316a6dac1331b69436e5be8648a19f263c4c3899b1c6a260c7f290ce9e07192c78182d321b52f2e5e58daea19f3efc86750db9a26436c69d4e058cca38148444f15a1be196a7e3cfc71e293a8e75186609d9b117422d8dee98b7316c7238a311c4238ec7668c589d7f19842b185a91a193bce7798ebea13735040b58eb0a19f2e947f290ce9c9303145a64d319a62192a723ce471c91316662c909aa133426462b4bdd97ba3872847d0991c39385670a8858988f385442b508ba116215a61fcc3f188d316e62d908e98af315c84a4e1d9c3a425262acc55212d386e70d90969963055c6584de78aee379a7c6cf8d0c953316275864a9b5336a4331503ba07619827e5c6630a2a3f2a55ac86501b2218a698cd31156a3314327908715c6198c6838665053a417a843c44d07fe3ac2571cab507fe2ad4662864f15c611346988eb09f7f19644c78fbf210d2b8e662864f156a34c43328ae31e52194421a8eb295c7341c14e905ea1cb298c14c90e49e532a2c7a48bdd1e523bbc62f8da30cca29ac55a8cc50c9e237c698893f1a0e23345718d8307fe422c7b78a2d1d7a3ac48638435087221f448487d51c3a310484a8c4b11b220ec67188591c4621c45e98e1b2122425c46b8c9d1be22a046d290d509ce137427186591ba2326432d80411fd6439461b90931a6a1924689865b1a06329c43e8d831e920cdc2078ddf07d20ebc5e88bc51fda2ea47828cc31ec134d669a826304da2aaa849ca6b156a0ffc6988ebd086a331432790c709ce196432d8feb1e5228b449f890911be23347a48bdd10fa387484a88d919c6388c5e990911b06422c77784390faa3104625883b10b221c470d909711ae32746e88d0715c6157c2b08d1317a3139c4c7865909c631144848ec3179a2f7470e909511b2338c7118bd32122422c7778c41189620ec42c88711c36425c46b8c9d1c222f4484989871c4e362c19b87ab1bbe324c7258c3f1c7221544368c51213e23547228e3f179e42748608bbb18da3d8269ac4e70cb634c449f8909198a237c4668f4917ba21f470e909511b2338c7118bd32122422c7948eef0faa3104625883b10b221c470d909711ae32747088bd12126261c4c7899b09de31147618bcd1c4e28b43278ae31a6a212c68984e7131e138c6c583370f56387a69ac055015a19647f58029027e34d45db8ea71f9932661ff864f0a1a12ac2bd8d930a7632642cf8d770ac236dc7808ba31702321419b8fc7184e102c3038f911d313746273865909c634c449f8cc511be23346228ab507fe3af421a89091d862f347088bd12126261c713864f1b063bbc21c87d51882312c41d887d1d62112422590c714d6362c6e882d705aa0b7c32d89b90c923c9c3d584ab0af602b401c8055005a392c2cf8c3b1cca30fc1ed90e5031638e44258c371b7a2fba86acae321aa196c6e88e769d4f091c0838ea69be32ad41ff84eb1be2439a7b7cd0720bd3c9626e84e3174d331666281371a0e417a662cab507fe3312574cc4517ba387484a88d91c4a2f3470a885710e2386c84b88d71c5e388c5e99091193a38445e89093130e389c4cd8e3515d23c947b789811076265c42989b3210221b44c98c511f1225f26d3cd131cee138c6d34f398ac20ebc1ee4cc5998a2ad479c8d3115c63af475890c70d96194407e8dfd0cca1ad47c582472072327c02a8df10c92138c16b8d13082a413a81cc24501fa02b408d90390c922d3416b90ea9f1734c475e8ab51d621b2c32880fd198a2b8c0918f8b01622ac26fecd311d7a2ad475886cb0ca2431c6628f3915c611346fe825f048e091479f8dad158a327c02a8df10c92138c16b8cae958b194407e80b1015a192416b83e7158a03548238f2f1a2537f66988ebd156a3ac4365865101fa431c6628ae3155604840918dfd0c9237c405880af05ae13bc27584e307ce3f5481e8ac51c06375a81cc0b1015a340c324856105ae40e27c5cd311d7a2ad475886cb0ca203f48638cc515c62aac09081231bfa19246f880af05ae138c7c58caf9b4e344a662cab507fe029455a8f391a622b8c66286511e2632bc12f864905ae32f45ce8d13082a3ac265ec6651e722ad46988cc50ca203f465e4cc5998a199414e8663086a318a662ccc5199235b43598662973b029432880fd02c63c4c5a68f09048a0a046a24f09814a19447b080fd1e26366c5a6824501aa3c2265ecd311ada1acc3318cc90ca2091412f8cbd014a2ad475890c7173a3cfc63a8d451b363adc64b8af900fa416265ec0a5156a3f346b78cbd024a19443318e611a9a10d4765503d9d62431c689844d20793ce6683905e9b5b3ac48638dac9a63192c6838ab51a6205fc79c8f770542199485a865b18ce2b8c865864f1ba2359a865cd07156a34c40bf81790cc63ce47bb82a10cca) (q (ReplayFast.packedGroup 6 0x13ac6c58d8319c62df429e8cd92116388c32490b310e2304405688d51c36391446b8e3f193a42a470890b91ffa261c4c18e271c6a26cc75f8d5b1eda196c4dd8be517ea41445fd803d1c663dac7508d3b1ef618642d586591b4633848578f711aea2a2c6d28e4b1e8a3e7469690531d0e433c6e18b7f134a3ee275fcefd12823134484887d0ca23d245ee864d119a236432990e50266237c6718e23182230bc7128bcd0276212c3278d83211621c470d88d7193a384485c89871c4e1f4c3d5864b1b16336485988d51c8a38fc8548eb70cc213ac5be86490d8a3afc29e8a7f145a2fd430c85ab15163cc46d18da517ca414486f8f6b0cb2263c32d89bb19c200f48018a6b201608ac6148e872181439675b90e520be192a872ceb70cc215943258f7b21ca3bf43298eb70cc21934626865109d637cc7ce8db5023a3f34836864f015a192416b903506b53fee2bb8c7aa1cb3bf4329829f15163134328815914d63adc3308a7f145a193446686c50fa6242443e89410c961eac82884eb0cb2263c86f865b137643945e180af0456159482f8b7d1ff63dac7bd85ab0c9229945318db919c237cc0918bd91e7a36f48018dab04760a5c11c85811b4639a40a4864f11be212c07c817b1f8a36941a28d8b1d1e2ab2872cc4d21ca3fee62686511dfa194c75b86610c9a192c27590df0cb61b1429b84b10a7a414432c87ab053e2a2c5358a7f145a23343e98f49121221f44a0856520be2df47bd85ab1ff619246e78df31b7a18e40568d75007a061c7c68da317b2329c8578da50c9e237c61b8d831b16414c7df8bc110962e945d88cb29f3b016c7ce86489d6f3bf41508652a03f194463a8ba9020a407c6e78eb715aa343a7a2c34d1e8a3c525f3c64b1ace2f9c26e8bde9ecb2f847b28e7c9a7734ec1ef50338c9211fc8194dc5848a02bc6a14e498c9e095c7244d7580a635d256bcad71bdd313621b8c4c98c7318c3294f9d8c9a192c2758b7c99af10cc6264f879f0e1eea705c1371b8d35de6c1884b1f7d2fde8578bf698f7198c63d86c51aed3bae32d89bb1dd533863dd8f650f7139b62828e6c99b330e4868883b10a621b466c8f491a5a33843284e359332265c821897c98533bbc8688c47211e23646718e4b187e214c4398e1b11ae32747148c111c2242e47fe8d2d19b242cc46a8e45185242a44c18997136638cc6228e2d179a3b1c71a8a2d1c163fbc61b8cd71f3a37145d38e41164638dc6278cf29d87242443e86511e921f4c61c90d1188e21c470d88d7193a384485c883b10a621b485988d51c8a38fc85489831f062f7446c8ce31c4630446178ec3179a261c7138ffd145a19347df8f852012353c6e1851b19f634b46168b049ce31f4c61c90d10c9a1eec73e8e4b05f630fc32d89bb10a63e6c4368e71216642a446a8b7099e334c4678864c9e830bec7a0506b9cc2048a77ecd31087219326e1c65112123d246e150c5a18a198a6d0cda10cb52d462558b509b8f19846e3866507fe192c698864d1dfa41ac681817919523ae43318d4d023e2fb469286591e3e2df475086490c6e18d48128f230cb600f429e8539197e12c467e4f1f8cc213ac325506b8aca19826e3c3ff1b8e34c4326906b02763ae409a864f0cc2031c78f86590cc2159432584eb16fa3a8479a8fc69b8f1984698864d20d63c7c6e386589e3f192c2788d2506fa353a6e3cd310c9a192c3308efd07fe15947608dc71e3e193c0bc8eb909d62df47508c8d1f8e42bc79ac3231e8a3cd432d4dc79b8e05e45f683ff0cc215943258eb909d63f1e7e38ea09b8f371c3318d310c9a41ac219865104ee192c3308efd07fe426c0898d091576366c06980cb1ffe2fb42b2884b14d63d2448488cd151a21f43e987ab14fe193c4708133127e3ae451684eb1a463a847348c07195a18ec5bd8b37197e344456e8da30a7a14dc0308da5096212ac75a8b5314ca363c61b90db0cb6016c7f2901d1cbe3a2c5638af3030e00f45e18ea9159a08f411f8fbf1da22e847e24b5396a62e5c776506ba0d6356c0ba8cb4a0d7371c3318efd1a62193432586611d8241ac328827709d6341465680eb197e2eb48334d05845a34145a3506b87fe41ac6e58cb697bf0c8c5ef4f7185c23dc26e3cd310c9a10e40bc8c629dfb3dec82f864aa0d734c4326843320d53ffe7ff86509f7f30e48688c4710e2386c46b8c9d1c2242e441d885310da42cc46a8e451c7e42a44c18bdd11b2338c7118c11188a38945e689871c4e3ff471a8fbf1f0a34dc77e4c15827a41d27c3cf870f71318e1ff8c629e5b19ec0904c4d9a621932651cc751b0d354e12186631a62193421c8d5307fe11e26a9c2430cc634c432684391aa6144480d4d5397b6354c15086649aa7090c3318d310c9a10e42888d531b6e2f6c6a0846d048a1a6c2268d4d088a328c318864f0ca2366c2588599095a33d463a8c4d1de62d34796864a9947090c33185111946354a5edc3ff0486198c698864d0872318a6d5c03d1b552f2e3268b5b16be0c8c6e94b7196e238fa654cd31195219327fec9871ff9398e32684391c322c447314f458c922fb40568f449c433c142bd865b18ea00f4076505d9e0a15ec82e4ccf999e199271dcd310c9a40368068663053a0a8c332844d1d71403621c8ca91d3a40325d6c03d175a1922723c44508f13d7e6a0844d088a) (ReplayFast.packedGroup 6 0x3e9616b8fa49f2f361c3268d39048a091c77e86531d6e19947bd8bf51b26196c5458ffb119a1b143e98c4d0ca23d24484887d1282193c470815701fa097c1338a812112192c3d590511f2e19644c790d1169a212c7f08ae9194631d40568d9b1a4231ec80e8ec30aee3fca5a6c6510c9e03f45a680a51a8a325c7844d399b0e3dec82f864a9b0f361c6c9865b151634e26a4c4a71a91381632c898f1c092c2e2b284eb0b7a3204585835a9a733adc332864d189a194477e86530c9634e42758b7d1bb2192432780ad17b134e6326864b20a21eac4258eb70cca3e0c51688cd0d8a1f4c62686511e92242443e8efd1282194c3308a81027a422469c864f11be317c6c18d8b023a3efc0568bbd1e7134e6325864d1dfa194c330813d1be631343288dcf20a219647f58ffb0d8a055c07e8bd9016202b432482d71a72192c16b864d0ca22df47d284dd09c639245d490171eca413269ccd1308323e9262fc64d0c9641443d5884b1d6e19947c18a2d119a1b143e98c4d0ca23d24484887d1dfa250432788df1b06362c7df8bbd00b63ce63248f3905ae317c5f38fdb190e34e26c3cd931376196c5458ffb1d6e199477e8941189a242443e86511e922f74617864d119a23647128bcd0fa6194c052813b1e26361c0918dcf0c9e237c0a48d8319c6192c3dc8e2320a2362c7778c110cb2263c3d58e4b21a23b1c61f8d2d1c2a2154438886d1c3642cc46b88d5193a39147088e3f217242a46ec866115023fac7024dd98aca376286fc64d1ff64174324864b05ae0ca473b4d939d6e199432686c50af612ac6c98f7b202631ea6c9cd930cc2192c27590de9b273adc332864d0d8a31343288efd0ca6364c3278bd9016202b4819864a9b273bf4329813d1d6e19942bd84ab1b2616242c38eb70cca193436284ab1fba192c6f990df1bca2dcc2718ad717cd3fee3258efd189a19443268ffb01fa194c07b864f1ab63adc7988f390c913cc63268efd0ca6414462686511ff603f43278d8b01ee360c46f8f310cc204f4540884b1d6e19947c18a2d119a1f4c7a4890910fa25040568f211c1a2a2c84487ab1f7d383677e8653189a19447fd80fd0c9e18647064f21848e016c08e4ffb9dfa194c3268f310cc204f454080f71096356c75b86651f0628b446687d3189a19447a4890910fa250432590510f563fec6c18d8b1e72192405681231e42091c5459089048a3efc66c88de9e73199416b8b7d1e72317c2718f8e99b33fec3258efd0ca619347988661027a03dc6ad8eb70cca1b14626865119b22bac0508dcf1e423dec7a78da91c423ce43244cd98c9a3bf4329864b20a2263c4a08c4d121221f43288f4917ba30bc46688d91c4a2f3407b884b1ff6360c84588711c36235c7178e2318223b1c3e987ab1b16336485988d51c62384485c8c3921a220ec32c8f310cc204f454080f501f2356c75b86651f0628b43628d2b151642246cc8f7b048e36a479c86491e9e02b4782857b1c42196c4dd8e051b5642a40698e3f1c861eec3dc8d3700de35a27a7cd5b1dfa194c07b864b1ff619343628eb70cca250443e8c4d121219447a48a2d1f063cc4330813d1b061f4c3d58d8b1872434441d8a81151642246cc8f7b1b523ce4324815720a2196463d8c671b6e404c5f38d9b1a123d3c25884ab215e039463a865b030e3cac1098cb31a21366646681231be602c4056864905ae36646898d1f1f4934ae77e86531ff6192c30c8e0c9ff73bf43298f310cc23fec1518a8a9ff719343628eb70cca3bf432980f70c963cc4330813d1ff6048c05880ad20663134328864f02ae038c6cd8d21208e03a40738df30242373c6e288e10f564144540884b1e92242443e8941211234ac60482a318f540ce32482d70c9a12ac17d90331eb23f6a604c64905ae263c5ee8c2f119a23647128bcd19c6388c6088ec70cb219347c18a2d0fa630246bd83790f763bbc8688c4715d221c45d48e1b15fe235c64e8e11217239c480e8ad115a6347278ccf1918123732695cefd0ca63134328864f02ae19347988661027a3fec09180e3208e03a407381211b9e192c828898f1282242443e8f4917ba30bc46688d91c4a2f344708ce31c4630447638dc50f56196454080f710963adc33286c50fa615ec2bb865b13763fcc84588711c36235c64e8e11217238148548e3f1c8a23548598cd90f2a1e5c80e8339177a060c5688d2b1fb53fee62686510c9a3cc43308efd0ca604f43278dc502ae23843d5864b20a2263c32c8a8101ee212c75b86651f0628b446687d31e92242443e89411ef6091c1218f97151643448448ae91fc231d480e8d9b1f7e34847fd8ff29fc3212c3288f4912123f8477790d115d2412279cc2d71e722e2a798cefd0ca603dc6ad8c4d0ca21594798864f21ca3dec5ec80b1015a1924680864aa1cb193462686511e62193c07e8efd0ca604cc36290e50c9202b409181250c962fb4275905120be39dc29b8b6f0cb209ac5fb50e58c9a31343288f310c9e03f477e865302ae04cc07b85651ab63d8c8728d0d0bda37147248c7f196231d45a685771b36349c6908fff18f54396275864a9e63193475b86650aca37662de864b09d637647984eb7945a3bf44a08c4d121221f43288f4917ba30bc32688cd11b238945e686c50fa6194c75b866114fe439409d81331096192c3d5864f11be)))) (q (q (ReplayFast.packedGroup 6 0x354c15182a120de345c33186650cb619446a68af11f8238645f0901698c7318c3318da119ae0ffc65b4c6398c631546788b7d015a1922678ccf116aa31546988cf10cc214447888cd707fe11e42b28d0d1d4216ac83a8e69198a2dec3278dd317b219425aac6611ef615946864cf198aa354c66b8b7d19ea33c43248b551d9239dc7348e63167237bc1fd8479088611243288db50c9d3b266a98c149c6732244dd865b1f363ff44d88e331d922ad477790d11076214c43690b311aa391471f90a91c6a3bac7098f0b185a34b2837c46d054241bc3324dff9ab605f465b4f9f9a6204740758bed1f3d3c4609e8dc69b430a8c3308da1054619841ff85651e22196c6ff8d011cf61922680c2a30cc2315432584eb16f937fe6ff82a30cc20ffc2b28f110cb605f46808649007a03aa680c2a31b8e0ffc66b8d011d3a0a7c3324d019a02193c6ff82a30cc231fc1ff8cd708f21aec79f829f0cc93cfe6a68f3f0246092c82b4d0187fe0a8c33085651a02192a6ffc2a31bfe417c3254dff98aa335c1ff84791bfe32fc052851101620a8c3308f7b195a43146f086650c9e391c3288f6b1b6a19227b5c56507fe34043254dff814a315469882a30cc2335c1ff84790aca37fc7b580b11bee0f945a78b071636401c7a18e81094e12bc7a68d1b19a6343258dc56516362d5a6ffc451053e19925abcc5516ae19a417880ad0c913c466988c5519ae11e40be84ab0a1e3d0c29d8f111bfe2cec7a08df707ca2d3c5838b571de131fe151866118fe159475084eb0c95335e66b8baf0ca1322669887d298ab34c43264ae59096193c4708ae49b4308b46d04b7596ea344a83cd07918a93f8e7f186609b6b04cc6a1867b1b69322e3268cf5191632225d7c64b175e194c77e86631d463b66151829f1db21982751c64b1d462ebc3298efd0cc6193c15186610aca13ac7008bd89d472ebc3298efd0cc63a8c15186609d4702b43248d310c9a192c2758b7c975f2ebc6a986611ef61594751864a9d37350c0918e611d352ebe5d78efd15d6198c3258e0b0cc23b042758b510cb608b4075803d16fa1922705ce0b175e3bf466b866307fe192c6e7829d1c760a8c86386650c9e3ac46a68d431b8a3f4c7ff8ec117523bcc5784e0b975e371c705864f206e40325d7cd310c9930b66168bae95d72bac698864c95d72bac7e38f7b20be192a7e3cdc70cc2192c7e3864f1d82350a7e3cdc70c9637cc330817d1ab63ac42b284eb1f8d2bae5758cd71dfa35027e9ce0b01fa350c090867b1fa535060be8d5b0cc63ac46a08f611aa6356c3278e0b01fa35b46a18dc502423ffc058867b175219247248e9307cd3d86331844d053a1992575c17d1ab6335c77e86630142041457586611aa6048c09b864f1ec2333a575c1050142033c5758aed15ce05f466b8d5b1dfa198c7b086651d62350422684511ebe411c3278ab91c1633745ed901f1ef60a3c6e080ed195615945df8d411a323d8c5a98649007a3c3432d4f6184ee3d8469e8eb89b533bf43314fd79a6219345f683291fad418e275906296af129c2d08b570a752dd65ba8e76998b15947e34e35930638d2837d06f0cc5318e77e8c629cdb39b43314db78cc636dc6a84ae99ef6090c6a84e978cc6144474b4d518cc63bf46a84e978cc63bf474b4d578cc63bf46ab4ae595ca2ba2825cefd2095322677e8c8896a718d45a94e6d9dfa39b26f3cefd1bcd3cfe7058f3ea07f3bf481f4cb99dfa32e2731cd311cc538666988e189d6f3adc3314c7b98f60a8c6628da898f731ec69086651a62193477e85111d2e14dc7b485990bd93a167428d6b1ab62cf263dc4eb0c9534861508da909d6192a6d4c5651a19384e55a8f9b1c2531363258efd09d6412a6c3c64d0a2239fa822c039007a19347e5865a98eb084c10c8c74975715cc5d54efd9a623bf25d5c5771755405e7f5901720893fee29b84e31fb53bf675b8efd0ca60a8c75b861920be192a75bc64b1d6e2a2c32686651dfa3fec6c38f7b189a19446d48d2118f6417432483291f2e0b5c5858a812112362c7828bf511be360c69c8245048e233436289410f562f747618c77109536a67cb8d870c9a34e412282470d8a3adc3328f7b1b52364c32d8ffb189a19443258bdd194602b405086490c9a0ca416b8651194631d45d480b1015a029408b90171f4a2f846428e7d1af6120c7464bdd8c9a414432c8d3904262bac77e8941189a242443e86511e922f7446688d917ea237c6718e23182230bc7128bcd131e3b1c7cb8d8b1b06361c12282471ef6364c4dd865b15163adc33286c50fa61eac6ec8c391502434441d8e1510e2386c46b8c9d1c2242e470290a91c7e391446a90b310da21546968e4b1a6e3e1c0ed84e321be319a5facf971b0e193469c8245048e1b1475b86651ef636a477e865317ea3fec626865102ae03f4131826504be2d343258d9b20a231d432c8bc518ce3c146b78e5898cf31ec633901317ce0b5c85790009cb315dc82e8f5b175619241d68fa4969b34e46c38c4d0ca2193477e8ffb04be098c3298157048a091c7bd8bf51a4231ec7828b4d1adf03f40528d6f18ee2fb405c80c9026239646d3864a969b19347fd8d871ef63adc3328c4d0ca2348463d905d0c923e5c7ad85771a7209143628da91b26196c5a68ca3178a2eac1d68fa50c952d3632480b10c96) (q (ReplayFast.packedGroup 6 0x34b2868d0d119493e7e82186631a6219247cf82d71ace3bf47528b1116c219946a48c7b1f4a3c647ad8d81165a3eb42928f2519e9355e82190510cc53f5e6be864b2086198c5b086651ace352432580a5208631ec7bd86631fae355c6988be117e1355e32590430cc6359c5f986511dfa3eb46ab8c7b1ef63f5c6988ea516223c4c3278be707a20f6c1ec8ecd204e3a6a66bccd71751410682186631be6412a623c6651f06198c63d88cd188a212c6b38a2d1fea17cc5f98eef10fa3c145c78591188e41045648fef1fe635c46728ba910e220ec2138f9b1c36214c48388d710da35cc64e90b31c4e3912821d043200619442b28ed909d638043278db516fa1922801d0030cb2410c2b58dc71d8e37cc82190031a4a19626e3d043200619642788dc719a2193a801d04320063b1c6e18d5b0c9233342b480b517863c0c8428ed90cca196c32784eb1d4200f46d58db51b8e40b465f906b1e7618ac31b901a9ab72df48215003a086400c5be8648a007410c7638dc31e064214332865b09d600f40568dab200632fc2b28d5b1b52375479681231d42052c31986370c56363c80d8b8f18d53b1e7bd8ec70aca343280dd01b1d3d2fb65f68df31f9235f45f28dc70c9216f405690631cc2047a6e1c22d210a196a696c64f11be360c6964d0d89d63432696cd2d1b85391646a8e4521493986730834b1e2d379e6f38eaea10b42147575055a0aa3aba66bccd71c652b9666b8ae49db33b647574c8999ae32226dacdb51d5d370e66b8dc29f7f335c7df50a999ae42a2626cc4d211140b68168eae97b32f647574e519ca23aba5f2cbe51d5d33466688eae9b5305cc7574b5d82ae3aba781c29f1d5d2fc65f88eae9ff733ac7fd8f031e493a862759063a0c63a82686d0631a192d660ee866096c33abc1508660a1a308643304bcd842619826becd7d1d5d410e8218eae9cff3bf473f4d319dfa34c2716ccd71c5a2f32712ccd71c4a2f32672ccd719ca2f3261ccc3921a13bbe77790d09c53335c7144d7399ae35ca85dccd72175375683185651a19429666b90a4994b02bc6524c4d94fe418c5404c159d5e0a843304cd799ae2502757c65319af335c32550c38ca224247a490c29823198c2d58c7a9c5338a46085041988e423c46c8ce31c5e238446b8d831c3620ec8204ac98142048c56480eca0c7418c3298eaf0cc631ec2d58f7b16fa19240568c1518993abe83182a30ca5406e80d8eae96fb192c2758b7c997f14f429c8cbf1ba93ed66e38fb4990313ac6404dc7826604dc6e34fb59f6a194c3258b6105460a7c330866509d632025b0cb6116b22d743318da918f62d8c7bd8d4320ea374c3284fb599ae192a5b0cb6119ae192a5b0cf03014a02bc0588b5916c2194c7da866105460a843318da918f619942f88fad1ef6321c5c78cf91fb63adc2cc85910ca2357465883e499f32d645b086651e0616747ed4fb59f6a02b43248cf90cca3204275864a99f3194c781829f1b5233e45c28b831aae167429d4fb5815a192405280b11f6a192a75bcb5916ba3adc6e98cf91ff1410e15186609d8f090c330504190a621ca6f3cde72081389e7138ec72086261263dcc7b0ca6335c3254c7b8cc631ec15086651ace36dc6d48e97173e3544831864b1f96196c7368bdf1bd243a47528ae91fd6192416b8b270a6e0d6c2ce8599191639541ee4b278c920b5c7928b271a253fae82886590cb63fac15086650be619442bb869d1e0a359c82e80ad1b5605b40bd8fed18ea2f145d58c6916e614ec29b8ffb0c5618c42718f671b9131a632d8187015a3c142588dd50b3231a47548e8515b62b7a63dc66318f61982801c22d200539fe6b38e7f19723adc5ef4ff39b063fcc327506399ae192a842c2a30cc242148314adf95be3dc2599cb33169e19a282ac13320a92d7e5af8faa9e5b3dec8358e611e592dd65ba8c549a6334c46c34c8b9a62322a644cc55191235da5f3cbe718a9412e698904a9d2f3a5c62a4c4d9a6231325e5cd3117953efe62a8c891f7d33866708c549cdb39b462a4fcb9f963152696cc891a59434664490d0a0a3414462a4e7f9a6239fa67accf518a92b0e5618c549ba734c46e94b7d96fa31527facff518a93d9e7b38c549ca3394462a4df39be631526f4cde918a933e66988cf899d733ac62a4cb99a6232e265dccbb18a93e7e17b8c549d4b34c47524c8199023152781c50318a942162878c5496c7141462a4d678a2231525f9cbf318a941ce1918c549f930ca462a504586ba315275bc36918a92fae1b18c54a0371b0c62a50e99a6239fa5efcc5506560c8c7d58bde95d331541518ae921d23dec74b8f05203619245f58d3105462ba480d86491ef63adc822501b98aa0ca432550e995d22fb48744ae99a62315407b814115d21944150866520360a8c33185111d6e39fc5f080a51f923a5c5618fad1ef641cc3278d6707b60f641e885a50c523a6a80dcd3118aa0a8c33185111d6e3a945998e7f16222f84574865117e23a5c561901b170a41cc327864b0542414433286591a92116c318821d19ea14ec7798b63163a42143348f030c912ba657482a10cc92ba662a8d31014a0a8c33185111d6e03dc0a085f317e62ba47828f9e9b8f371c3294c639376125c4dc4cd799ae318c1ff8cb698c7318c66b8dff07fe11e47888ef319ae13ac27386610cb2) (ReplayFast.packedGroup 4 0x359c6a48a8b189a3bf46f98ea51a6233744668c4517b228b44708fd710962e3c304857b0ae621f432d8fc521a2422c7f7908f10e2236470d8ce311ae38b464e8e291c4e2c447fd853716e62d6c5f58ef319c219444848fe31b6a42ec66b4b11a086198c2b9866516222c742cc859d0b220f946018bab0cd22ccc5b54bab87860ed45d54fb5a086198c6b38fb51dfa2d747288de70ca22f2c7928ceb0b3216741f24bd9a086198c5b0866518f602c46b38d570c9e2f643288bf3171e410c3318d7d1be634c46b38d570c9e3ed477e80b117b219445e58f250a6e318c67a8ff51dde241c83588cd10fa2f8475288e115163f5c2f98bf31e0a125477d865b20a219644c78c15189a43447f78f0715ca18dc6234d57a086198c77e8fd716c231ec3328f7b1ace35246ab8bf31cfe17cc2298bcb0ae615dc7ad8bed1fb23fec75285990b3a16448228b1116ea0f946f78b3f1769355e3d589090ca2355c8218b610cca3e0c63d88cd1ef62a2c6268a2d1b16360c7eb884b1afa3d246f990991f3e02b46da811d11be016c43e8fbea13324248218c7b119a31144258d83211619447a4909911b238946c58c391076214c439907911ae38bc6b98e270cc63dec7c18d67145a02c46a1887d11be322464e90c3177a42ec8548b5f1ffa260c7c28ce11c96))) (q (ReplayFast.packedGroup 2 0x192a77ec6631dfa2b0a821cd57208632042758663182231ec6b38f7b17be41548204d578c96355c32790430cc63bf47eb8d7d1ace31ec7bd8df316c22f64752866520a219647da8d4917e640fc32880fd18e634245e68fe3197601c481d8b5917493526821866320a219646be8d570c9e31ec7bd8b610cca) (q (ReplayFast.packedGroup 1 0x3dec6ab84eb0c953dee7bd86631aae16ac63d4f7b98f63dec32590410c96198c6ab904b20e633d45be86491b5241742b28efd20fe418a821c6652086) (ReplayFast.packedGroup 0 0x10431e06))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10002000200000000011012010000000200010001000000001020200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10002000200000000011012010000000200010001000000001020200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10002000200000000011012010000000200010001000000001020200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 53, 60, 96, 112, 129, 160, 169, 172, 180, 184, 225, 241, 256] 0x10002000200000000011012010000000200010001000000001020200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)

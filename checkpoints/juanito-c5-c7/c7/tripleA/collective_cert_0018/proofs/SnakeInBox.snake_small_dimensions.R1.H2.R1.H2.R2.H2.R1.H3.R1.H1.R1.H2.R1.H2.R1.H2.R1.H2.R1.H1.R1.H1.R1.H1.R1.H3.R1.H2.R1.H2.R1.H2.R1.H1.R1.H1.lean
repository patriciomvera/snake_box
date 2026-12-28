import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xe35bf24e)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x137e6827e)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x10d613266)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x18ff1862e)) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf85e93d0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1576a7290)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x124e42274)) (leaf 0x1f23846c899)) (.fork (leaf 0x1b22644b889) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xeedd63aa)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1448d8)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x118e2a26c)) (leaf 0x1e234464891)) (.fork (leaf 0x15a2744888d) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x131832)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x173ee02a0)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13d84a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 38 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(inc h 26 5 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(prev h 63 7 (by decide))⟩,(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 20 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 47 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 17 7 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x129822)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13f6774ec)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x11361f26a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x14e23c43883) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xfcdf23e2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x165ec4298)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x129e4c496)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62744d81b) (leaf 0x123816))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xf3de03be)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x14f69728c)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x11ee36270)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x340580a012223044010) (leaf 0xc6585308)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x108e0a412)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x181efc5f6)) (leaf 0x1e23b4688cd))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x132e5e27c)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1822844c821) (leaf 0xde5b524c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 28 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 34 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 19 3 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 45 4 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 31 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(prev h 25 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [102, 104, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 37 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [76, 96, 16] (by decide)),(inc h 13 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xe65c5250)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13ae6e280)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x10fe18268)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x63e)) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xfadee3da)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x15e6b5294)) (leaf 0x5a09406805))) (.fork (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x127e48276)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13a26c4988b) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xf15db256)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x14b68f28a)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x820fc1c831) (leaf 0x11c63126e)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x15a2744680d) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x106605408)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x153876)) (leaf 0x17a2ec4e89b))) (.fork (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1306594b0)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x14227c4e899) (leaf 0xdbdb035e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 15 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(finish h)⟩,(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 21 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 34 2 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 44 3 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 30 7 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(prev h 24 5 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [77, 78, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x12a824)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x143856)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x11562326a)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1922a44c889) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1005f925e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x16ced229c)) (leaf 0xc216428849))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12c651278)) (leaf 0x1d639c71863)) (.fork (leaf 0x1422744681d) (leaf 0xd5da4346))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x12d82a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x15369f28e)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x12163b272)) (leaf 0x1f23646b899)) (.fork (leaf 0x16e2644b887) (leaf 0xc9d8c240)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x10ae0e41a)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x188f0a2ac)) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xf616c2981b) (leaf 0x134e6227c)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe05b9370))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 28 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 22 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 61 7 (by decide))⟩,(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1288a0)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13966b280)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10e615266)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x2b9)) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x12e82c)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x15aeae55a)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xa212423845) (leaf 0x126645274)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3605c09912c25044018) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0xf05d9256)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x14968b288)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11a62d26e)) (leaf 0x1aa34c49853)) (.fork (leaf 0x13a2344280d) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x105603404)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x152874)) (leaf 0x1b23244c889))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12f6574ac)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14227c4b88f) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 39 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 26 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(start h 4 (by decide))⟩,(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 43 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 24 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [68, 76, 100, 108] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 36 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xe9dcc252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x14167b284)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0x11462126a)) (leaf 0x1de3446788f)) (.fork (leaf 0x1922a444887) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0xfe5f525e)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1696cb29a)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13c8c8)) (leaf 0x1c234450861)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd45a1340))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf4de23c2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14785e)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x11fe38270)) (leaf 0x1ee35c69897)) (.fork (leaf 0x1a62cc4d893) (leaf 0xc8589310)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x109e0c416)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1857032aa)) (leaf 0xb0559232))) (.fork (.fork (.fork (leaf 0xba16c2981b) (leaf 0x133e6027c)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1c62cc538a3) (leaf 0xdf5b736c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(inc h 16 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 41 4 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 28 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 31 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 25 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 60 7 (by decide))⟩,(inc h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xe75c7250)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x13d6734e4)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0x111e1c268)) (leaf 0x1da3346588d)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xfbdf03de)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x108a0f) (leaf 0x161ebc296)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x128e4a492)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b62744d88b) (leaf 0xd259d244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xf25dd3b8)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x14d69328a)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11de34270)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1422444788d) (leaf 0xc458123c)))) (.fork (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x10760740c)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x154878)) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0xf21842c857) (leaf 0x13165b4b4)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1422744c821) (leaf 0xdcdb2362))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 15 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 40 3 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 27 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 21 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(prev h 34 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 18 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xecdd23a2)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x145683286)) (leaf 0x2023e46c879))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x116e2626c)) (leaf 0x1e2384688cd)) (.fork (leaf 0x15623c4688b) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1025fd260)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x1706d929e)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0x109151) (leaf 0x12d653278)) (leaf 0x1ea394718c5)) (.fork (leaf 0x17a2744681d) (leaf 0xd75a7248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0xf75e73cc)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1546a1540)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x12363f272)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x16e25c49817) (leaf 0xcbd90240)))) (.fork (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x10c611266)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x18c7112ae)) (leaf 0x11a884))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x135e6427e)) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0x16a2a452825) (leaf 0x12789e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [128, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 23 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(bitC h 39 0 4 (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(prev h 20 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 46 7 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 62 7 (by decide))⟩,(pinD h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 38 2 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xe45c124e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x140850)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x10b131) (leaf 0x10de14266)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x2b5)) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf8dea3d2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x157ea8290)) (leaf 0x1201c02803))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x125643274)) (leaf 0x1b23244c859)) (.fork (leaf 0x3605c0a013225044018) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12b8a6)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x148689288)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1378be)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a27446885) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x104e02262)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x176ee62a2)) (leaf 0x15229444885))) (.fork (.fork (.fork (leaf 0xba15429815) (leaf 0x12ee5627a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 14 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 5 (by decide)),(inc h 26 6 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(start h 2 (by decide))⟩,(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 47 7 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 43 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 24 2 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 36 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe8dca252)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1428d4)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x113e2026a)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x18e25c47887) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12f8ae)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14d8ea)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x12a64d498)) (leaf 0x1c236468861)) (.fork (leaf 0x17626c4981b) (leaf 0xd3da0246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf45e13c0)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x15069928c)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x11f637270)) (leaf 0x1be35c69897)) (.fork (leaf 0x1a625c49883) (leaf 0xc758730c)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x10960b414)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x1558fa)) (leaf 0x119802))) (.fork (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13365f27c)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c62cc528a3) (leaf 0xdedb636a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 16 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 34 7 (by decide))⟩,(up h 112 [108, 104, 48] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 19 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 31 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 25 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 60 1 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 37 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xe6dc6250)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13be70280)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x110e1a268)) (leaf 0x1a2334658c5)) (.fork (leaf 0x3105209411822042804) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xfb5ef3dc)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x14b866)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x128649490)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x13a26c4981b) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xf1ddc256)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x14c69128a)) (leaf 0x110201))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x1388c0)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x11e22c4380f) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x106e0640a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x17def42a6)) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x130e5a4b2)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1822844e899) (leaf 0xdc5b1360))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(inc h 15 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 39 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 27 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 21 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 34 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 44 5 (by decide))⟩,(bitC h 63 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 24 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xec5d1254)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x144681286)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x13683c)) (leaf 0x1e2344678c9)) (.fork (leaf 0x19226444809) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1015fb260)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x14f8ee)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x1a218428849) (leaf 0x12ce52278)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x17a2844e81d) (leaf 0xd65a5348))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf6de625a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x153ea053e)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x12263d272)) (leaf 0x1f23846c8d5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xcad8e240)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1338b6)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1578fe)) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13f84e)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16a2a452885) (leaf 0xe0dba372))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 17 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 42 3 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 23 2 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 2 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 62 1 (by decide))⟩,(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xe5dc4250)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x139e6c4d6)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1348b8)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x2bd)) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xfa5ed25c)) (leaf 0x17a2ec4d83b)) (.fork (.fork (leaf 0x10c16d) (leaf 0x14a864)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0xd214424845) (leaf 0x13b846)) (leaf 0x1be36c6989b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xf0dda256)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x14585a)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x11b62f26e)) (leaf 0x1ae34c49853)) (.fork (leaf 0x15a2344280d) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x105e04406)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x17a6ed2a4)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xee1642b853) (leaf 0x12fe584ae)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdb5af35c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 15 3 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 39 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(start h 6 (by decide))⟩,(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 21 2 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 52] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 24 4 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xeadce252)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x14267d284)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x108139) (leaf 0x114e2226a)) (leaf 0x1de33c6388f)) (.fork (leaf 0x1922a444885) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xff5f725e)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14e8ec)) (leaf 0x15a2ac1682b))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x12be50278)) (leaf 0x1ce39471863)) (.fork (leaf 0x1ba2844e89b) (leaf 0xd4da2342))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf55e33c4)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x2d03a0380690cc19024028) (leaf 0x152e9e28e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x139842)) (leaf 0x1c23646b899)) (.fork (leaf 0x16e27c4c897) (leaf 0x120890)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x10a60d418)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x1568fc)) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13466127c)) (leaf 0x1e23bc758af)) (.fork (leaf 0x15a2a4528a3) (leaf 0xdfdb836e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(inc h 16 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 41 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 3 (by decide)),(inc h 28 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 52 [51, 50, 56, 36, 20, 116] (by decide)),(inc h 46 4 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 61 1 (by decide))⟩,(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xe7dc8250)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x13e6754e8)) (leaf 0x1111f5))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0x1358ba)) (leaf 0x1da3346288d)) (.fork (leaf 0x12e23c44887) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0xfc5f13e0)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14c8e8)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12964b494)) (leaf 0x1c23746689d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xd2d9e244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xf35df258)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1468dc)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x11e635270)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x14224447889) (leaf 0xc4d82302)))) (.fork (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x108609264)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1816fb2a8)) (leaf 0x1a2334648c5))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x13e8cc)) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1c22844c891) (leaf 0x12681c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 40 5 (by decide))⟩,(bitC h 57 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(prev h 21 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 34 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 19 2 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 31 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 25 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [76, 72, 112] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xeddd4254)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x146685286)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x117e2826c)) (leaf 0x1e234466851)) (.fork (leaf 0x15a2744688b) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1035ff260)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x150870)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x12de54278)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd85a9248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xf7de83ce)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x156ea6290)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x13a8c4)) (leaf 0x1f23646a899)) (.fork (leaf 0x1422644b889) (leaf 0x121892)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x10ce12266)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x158880)) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0xfa1842e855) (leaf 0x136e6627e)) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ca2d452885) (leaf 0xe25bd24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 17 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 42 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 23 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 20 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 47 5 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 26 4 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 63 0 (by decide))⟩,(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 38 4 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xe3dc024e)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13866927e)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x107131) (leaf 0x10d613424)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x2b3)) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf8dea25a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1576a754c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xce12423807) (leaf 0x124e42482)) (leaf 0x1f236464899)) (.fork (leaf 0x1b22844c889) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x12b826)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x147e88288)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13783e)) (leaf 0x1e234464851)) (.fork (leaf 0x19a2744888d) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1318b2)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf21d434839) (leaf 0x151872)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0xea1742a853) (leaf 0x13d8ca)) (leaf 0x1de39c718a7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 14 6 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 38 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 3 (by decide)),(prev h 26 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(start h 1 (by decide))⟩,(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 20 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 47 6 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 33 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 43 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 60 [58, 52, 28] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1298a2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x142854)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11361f43c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x14e25c47887) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x12f82e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x14d86a)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x12a64d276)) (leaf 0x116a2b)) (.fork (leaf 0x17627c4d81b) (leaf 0x123896))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xf45e1258)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14fe9828c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x11ee3646a)) (leaf 0x1b235c69897)) (.fork (leaf 0x1a626c4b893) (leaf 0xc6d8630a)))) (.fork (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x10960b264)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15587a)) (leaf 0x2023c4708d1))) (.fork (.fork (.fork (leaf 0xf21842c849) (leaf 0x132e5e4ba)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1c629c528a3) (leaf 0xdedb624c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 28 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 34 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 19 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 31 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 25 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [104, 112, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 37 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xe65c5388)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13b66f280)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x110619268)) (leaf 0x19a32c4584b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xfb5ef25c)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x15eeb6294)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x128649276)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1762744d893) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xf15db3b4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x14be9028a)) (leaf 0x4004047f0fc1f038060080))) (.fork (.fork (.fork (leaf 0x820fc1c821) (leaf 0x138840)) (leaf 0x1b2354698c5)) (.fork (leaf 0x19e2444780f) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x106e06262)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1538f6)) (leaf 0x1822f45089d))) (.fork (.fork (.fork (leaf 0xee15c29847) (leaf 0x130e5a27a)) (leaf 0x1de3ac718cb)) (.fork (leaf 0x1422744c891) (leaf 0xdc5b124a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 15 4 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 39 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 21 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 18 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 44 4 (by decide))⟩,(low h 128 [127, 126, 124, 112, 96, 64] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 16] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(inc h 24 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [78, 80, 94, 96] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x12a8a4)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1438d6)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x115623444)) (leaf 0x1e2344678cd)) (.fork (leaf 0x15226444809) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1308b0)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x14f86e)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0xc214424811) (leaf 0x12c6514a0)) (leaf 0x1d638c51863)) (.fork (leaf 0x1ba2f45089d) (leaf 0xd65a5246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12d8aa)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x153ea028e)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x121e3c272)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x13225c43817) (leaf 0xca58d240)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x133836)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x15787e)) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x134e624c2)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe0dba24c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 35 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 75 [76, 67, 11] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 62 0 (by decide))⟩,(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xe55c3250)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x139e6c280)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x10e615428)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x2bb)) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x12e8ac)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x2d83b03806d0d41902602c) (leaf 0x15b6af55c)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xd214424847) (leaf 0x126e46274)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xf05d93b0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x149e8c288)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x11ae2e26e)) (leaf 0x1b635c69853)) (.fork (leaf 0x19a2b446885) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x105e04262)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x1528f4)) (leaf 0x17a2b44e88d))) (.fork (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12fe5827a)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x17e2844f88f) (leaf 0xdb5af24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 15 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 39 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 26 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(start h 5 (by decide))⟩,(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 38, 22, 118] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 52] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(prev h 18 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 24 4 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [70, 78, 86, 94] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xea5cd252)) (leaf 0x1d62ac4582b)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x141e7c284)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x2702e02003906c0d014018) (leaf 0x114621440)) (leaf 0x1be33c6388f)) (.fork (leaf 0x15226444885) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xfedf625e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x10c175) (leaf 0x14e86c)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x12b64f278)) (leaf 0x20238450861)) (.fork (leaf 0x1422744d88d) (leaf 0xd4da2246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf55e3258)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1478de)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x11fe3846e)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x16e2644b893) (leaf 0x120810)))) (.fork (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x10a60d264)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x15687c)) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0xf617c2d853) (leaf 0x133e604be)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c629c51883) (leaf 0xdfdb824c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 85 [69, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 41 5 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 26, 32, 20, 12, 92] (by decide)),(prev h 28 5 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 35 2 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 19 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 31 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 25 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 61 0 (by decide))⟩,(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 41, 61] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xe75c738c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13de744e6)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x13583a)) (leaf 0x1a23346288d)) (.fork (leaf 0x11e22443883) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xfc5f125c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x1626bd296)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0x12964b276)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a26c4581b) (leaf 0xd259d338))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x12c828)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x14685c)) (leaf 0x4c018))) (.fork (.fork (.fork (leaf 0x820e418821) (leaf 0x11de34466)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1a22444788d) (leaf 0xc4581300)))) (.fork (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x132834)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1548f8)) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xf21642b849) (leaf 0x13e84c)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c23045089d) (leaf 0xdd5b3364))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 40 4 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(inc h 21 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 77 [78, 69, 13] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 11 (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 31 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 25 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xed5d3254)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xc217428821) (leaf 0x145e84286)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11762726c)) (leaf 0x1e234466891)) (.fork (leaf 0x15626c4788b) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x102dfe260)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x1706d95b0)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12d6534a4)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0xd7da8248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xf7de825a)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1488e0)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x13a844)) (leaf 0x1b235464899)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x121812)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10c611420)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x18c711620)) (leaf 0xb3d60234))) (.fork (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13666527e)) (leaf 0x1161ef)) (.fork (leaf 0x1ca2a452885) (leaf 0xe1dbc24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 17 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 42 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(inc h 23 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 35 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 20 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 26 3 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 62 7 (by decide))⟩,(inc h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 38 3 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 14 2 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x128820)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x1408d0)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10de14426)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x2b7)) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xf95eb3d4)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x157ea854e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x18e12423807) (leaf 0x125e44274)) (leaf 0x1f23644c859)) (.fork (leaf 0x3605c0a013225844018) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xefdd8256)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x148e8a288)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x119e2c26e)) (leaf 0x1b635469853)) (.fork (leaf 0x19a27446885) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x105603262)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xf21d42c839) (leaf 0x1776e72a2)) (leaf 0x19a31446885))) (.fork (.fork (.fork (leaf 0xea15429815) (leaf 0x12f65727a)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 15 0 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 26 6 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(start h 3 (by decide))⟩,(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 20 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 47 7 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 33 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 18 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 43 5 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 30 2 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 24 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 60 [58, 44, 28] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe95cb252)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x140e7a284)) (leaf 0x2023e47b8f5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x113e2043e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x15226444887) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xfddf425e)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x168eca29a)) (leaf 0xc21741081d))) (.fork (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13c848)) (leaf 0x2023846c861)) (.fork (leaf 0x17626c4581b) (leaf 0xd45a1246))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf4de2258)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x150e9a28c)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x11f63746c)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1a62cc4b893) (leaf 0xc7d8830e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x109e0c264)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x184f022aa)) (leaf 0x119882))) (.fork (.fork (.fork (leaf 0xf61742d853) (leaf 0x13365f4bc)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1c62ac538a3) (leaf 0xdf5b724c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 41 3 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 28 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 22 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 19 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 45 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 31 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 25 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 60 6 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩,⟨⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xe6dc638a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13be704de)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x11161b268)) (leaf 0x1a23346588d)) (.fork (leaf 0x3105209411021441004) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfbdf025c)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x14b8e6)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x128e4a276)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1762744d88b) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xf1ddc3b6)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14ce9228a)) (leaf 0x112201))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11d633270)) (leaf 0x1ba354698c5)) (.fork (leaf 0x12223c46889) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x107607262)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x17e6f52a6)) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0xc21642b849) (leaf 0x13165b27a)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1c22844e899) (leaf 0xdcdb224a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 15 5 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 39 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(inc h 27 6 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 21 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 34 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 18 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 44 6 (by decide))⟩,(bitC h 63 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 31 2 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 24 7 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xecdd2254)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x144e82286)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11662526c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x13623c4688b) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x101dfc260)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x16fed829e)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x12ce524a2)) (leaf 0x1da394718a5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x124818))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf75e725a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1546a128e)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x122e3e272)) (leaf 0x1c23646a899)) (.fork (leaf 0x16e2644b817) (leaf 0xcb58f240)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10be10266)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x18bf102ae)) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13f8ce)) (leaf 0x1e23bc5786f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12781e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(inc h 17 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 42 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 29 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 23 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(prev h 35 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 20 3 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 26 2 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 62 6 (by decide))⟩,(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xe5dc4386)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13a66d280)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x10f617268)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x2bf)) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xfadee25c)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x14a8e4)) (leaf 0x3a05406805))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x13b8c6)) (leaf 0x1b634c6589b)) (.fork (leaf 0x17627c4e89b) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xf0dda3b2)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1458da)) (leaf 0x2023e4708c1))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11be3026e)) (leaf 0x1b634c49853)) (.fork (leaf 0x19a2b44e88d) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x106605262)) (leaf 0x2023045e841)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x17aeee2a4)) (leaf 0x1c236450899))) (.fork (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13065927a)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x17e27c4d88f) (leaf 0xdbdb024a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 15 3 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 27 2 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(start h 7 (by decide))⟩,(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 21 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(prev h 18 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 24 5 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xeb5cf252)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x142e7e284)) (leaf 0x2023e47b879))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x114e22442)) (leaf 0x1de37c6788f)) (.fork (leaf 0x15226448889) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xffdf825e)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x16c6d129c)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0xa213424811) (leaf 0x12be5049e)) (leaf 0x1d639471863)) (.fork (leaf 0x17a2844e88d) (leaf 0xd55a3344))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xf5de4258)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x10a169) (leaf 0x152e9e53a)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x120e3a272)) (leaf 0x1b235c64899)) (.fork (leaf 0x13e2644b817) (leaf 0xc958b240)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x10ae0e264)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0xfa1ec3685d) (leaf 0x1887092ac)) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1346614c0)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16a2a4528a3) (leaf 0xe05b924c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 16 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 41 7 (by decide))⟩,(up h 124 [123, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 22 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 35 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 19 7 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(bitC h 51 0 4 (by decide)),(prev h 46 4 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 32 2 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 75 [76, 79, 11] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 62 [61, 54, 46] (by decide)),(inc h 61 6 (by decide))⟩,(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 45 [41, 37, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xe7dc838e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13ee764ea)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x112e1e26a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x14e23c44887) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xfcdf225c)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1656c3298)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x129e4c276)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1762744d81b) (leaf 0xd2d9e33a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xf3de0258)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x14ee9628c)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11e635468)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1a22844888f) (leaf 0xc5d84306)))) (.fork (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x108e0a264)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x181efc2a8)) (leaf 0x1c2364688c9))) (.fork (.fork (.fork (leaf 0xf21842c855) (leaf 0x13265d27c)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c230450899) (leaf 0x12689c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 28 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 21 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 45 3 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 31 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 25 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 37 2 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xee5d5254)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x144858)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11862926c)) (leaf 0x1e2384688c9)) (.fork (leaf 0x19a2744688b) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x103e00260)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x1736df2a0)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x12de544a6)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd8daa248))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf85e925a)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x156ea654a)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x124641274)) (leaf 0x1c236464899)) (.fork (leaf 0x1b22844c897) (leaf 0xccd92242)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400620b814010) (leaf 0x10ce12422)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x18ff182b0)) (leaf 0xb45612c0))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13766727e)) (leaf 0x2023c4778d1)) (.fork (leaf 0x16e2a4538a3) (leaf 0xe2dbe24e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 17 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 23 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 35 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 20 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 47 5 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 33 2 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 24 [23, 20, 32, 8, 56, 88] (by decide)),(prev h 26 4 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(inc h 63 7 (by decide))⟩,(prev h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x44409f4c95896e324e1f88462992305243308663088e12bc2334c8f8cb60cc41c24c8d8cee19d417b822f0619322e0b28664991309045aa8244990f19ac0b581ad031d32164fa8c4913ed31c64518c47114931ee63b87d918f631c263bcc7318ee321263dcc7718f61ec2639c78d18e61e4a63bcc7318ee1e5a642c7af0f6e1efa639cc7318da1e0a639cc73162a1dca639cc6f18e61d8a637cc8318de1d42641c7490e9631fe63f865d06920d4432c80410cbd31fe01e80450cb20d3432f4c7d98f231f44174c79904231344114c7d98f631dc3db8c7d0f821ec43c6879498fb311463e8c6f18e62c5463b8c6d103a1edc40f880319021fbc3eb8c790ea21d8c63f87730f061e5a640c809100e1f7435487de98ff31bc6398b1518da1f5c3ec87bf0f5e31e43a887630ee61e0c3c6879298f31f1c3e28809100e1d243a580770756197263ecc4518fa2012622c7f7188a1fe263ecc7d18ee31ec3f987f50fba1f7c3c687950f6231c43eb8c758f8a1a943e34c718f6e1f0263dcc7718f61e6a63bcc7718da1e1263bcc77162a1dd263bcc7318ee1d9263ecc6f18f931ce6378c730ea531be6378c410e7d31be6378c3f18d61ca4395871f0e421c4437e86f70d1a1be263ecc7d18e631dc63d8c6d162a1f6c3db87c10ea61d943ba87850f361ec43c6879498f731ec636878698f731ec58a877698f731dc63d876698ef31cc63b875698e731cc620874098e731bc639872e98df30fc6378712987f1c2c61f870c98fb31f43db87c298fb31f463b8c7b18da2c5462087b30f6a1e8c63887410eae1d9c3bb87870f1a1e62638cc7318de1cb439787210e262e4c3864c7d98fa31b458a8c7b18ee31046398c6f18d61e743cf878b0f0e1ddc3b387550eae1d243a0872d0e5e1c7c38a801d0dee1bf263bcc4118ee1d0a620c73718821ce263ecc6d18fa1e22636c77b18961df263ecb1518fa1de258ac76b18861db263ecc7b18fa1da263dcc7b18ee1d643ad87490e861cdc58a873898fb31f463d875c98fb31f4636874698fb31f4638873498fb31f463a871c98fb31f463c870898fb2c3c58686f498f731b463b874498db31c4636873298e331d4638871a98eb31e463a870698f32c3458586f298ef31b4639873098db31c4636871898e331d4638870498eb2c2c58486f098e731b4637871698db31c4636870298e32c2458386ee98df31b4635870098db2c1c58286ec98d72c1458186ea98cf319c5634c69958a319e3378ac298b7316c4bc4c6598b625da631cc5b12e9318662d897298bf316c4b84c5d92de316e333896c98b30024361800a98af0024360800a98ab002435f800a98a7001435e800698a3001435d8006989f001435c8006989b0024355800a9897001435180069893000434f8002988f000434e8002988b000434d80029887000434c80029883000434b8002987f000434a8002987b19c43348682987719bc3338680987319a4338867e986f199c337867c986b176c0054c338bb2002a618c5d7001530be2ea800a985b174c0054c2b8ba2002a614c5cf0015309e2e6800a984b172c0054c238b8e002a610c5c50015307e2e1800a983b17040054c1b8b7a002a60cc5bb0015305e2dc800a982b16dc0054c138b6a002a608c00b0b660022607c00b0b620022606c00b0b5e0022605c00b0b5a0022604c591000d301e2c78006980b16340034c038b16001a600c589000d2ffe2b4800697fb159c0034bfb8aca001a5fcc563000d2fde2b0800697eb157c0034bf38ab6001a5f8c559000d2fbe2ab800697db15540034beb8aa6001a5f4c551000d2f9e003854f00092f96003854d00092f8e003854b00092f86003854900092f7e003854700092f76003854500092f6e297800297b314b40014bd78a56000a5eac52900052f4e221800297a311040014bcf887e000a5e6c43d00052f2e21d800297930fac0054bc787d2002a5e2c3e700152f0e1f2800a97830f8c0054bbf879e000a5dec3cd00052eee1e5800297730f240014bb786d2001a5dac367000d2ece1b2800697630d8c0034baf86be000a5d6c35d00052eae1ad800297530d640014ba786ae000a5d2c00306aa00025d1c00306a600025d0c33b00052e7e19c8002973b0cdc0014b9b864a000a5ccc32300052e5e1908002972b0c7c0014b93863a000a5c8c31b00052e3e13d8008971b09e40044b8b84ee00225c4c27500112e1e1398008970b09c40044b8384ce00225c0c26500112dfe131800896fb09840044b7b84be00225bcc25d00112dde12d800896eb09640044b7384aa00225b8c25300112dbe128800896db0024127800a96d70024126800a96d307c40024b6783de00125b2c1ed00092d8e0f5800496c307a40024b5f83ce00125aec1d300092d6e0e8800496b3073c0024b57839a00125aac1cb00092d4e0e3800496a307140024b4f838600125a6c1c100092d2e0df8004969306f40024b47800a06ec0034b45834e00025a1c1a500012d060d18000967f06840004b3d81f2000259dc0f700012ce60538008966f02940044b3581460022599c0a100112cc604f8008965f02340004b2d81160002595c05500092ca60298004964f01440024b25809e0012591c04d00092c860258000963f01240004b1d8002011c0014b1b806a000258cc03300012c5e0188000962b00bc0004b138052) (q (ReplayFast.packedGroup 6 0x13944be4e718026003433c4e6f87e2103a736c665013a058a735c4830cc139a66e2865e9ccf0fc42174e6582c6199272bc6630972395a731c44d0cc1398656882b115a5397e1f8846a9cbb0eac1d68e0e9c3f19743368083010a31fc3478e1e9cb72bd457c4e5980ce01b467c4e57888e353272acad11a222b4a729cac91b662b2a6f9c4471be5394609f86629c9f0e2432d4e4d850e03c2725c1830cf139261db83b11c1d372e0d88dca9c8f0a1461d4e459c4e07946e74e438f420ddc3d14e41860a19da71fc05f039138f64218407108938ee201867a9c03197c70080f29c731a3c0414e33876638ca71bc2010ce938d609486729c6338c43364e338cda0ebc718c5230dba1482717c3150cb138b60f186729c5706443458ce69c5331046414e158cba00e470a4e2783c60902712c32b0629388e4bd84f112f938864c6898f02fa061c33c4e1f8a4a138c32c4e1d9c3607cc0fe8dfd186e075c1214e1b848a09040ee8dfc9c27384c7074e1986d60dd461c4e178076385602d8da89c2719b436385269c2310a406486629c1f148c3364e0d9b52016c32c4e0b8cea0bd418282449c130e1c32d4e0789b21b4c26a4e058cea07cc1794e0387aa1972700c65f0d2203c26ffc05f00b237f61098217186d37ee24286609bf30fd42314df78662103a64ecc9d040a02126fac06500d230da6f9c66109721212594c66302762ca409f4df185ea19d26f7c5050a1e19ea6f6c3d5040a36a26f5c14d0cca37a625f86609bcf010c03f4de58ade15ec61c4d4380de350c61b4de3878a19726f0c65b0662160c1c24ddf87aa197401c820500fd377614d81711a5936f667982871b7a18026c1cd830cc1376e3398d110c85375e6eb868b1931376632186729baf19645918b2700413756043865c9ba70e3432d4dd196462c9c64d865a96a32d445b08b23186d373e31d86729b9b362467f4dc9842e090c6e48dcb8a7a19b26e4c1b10485371e16986729b8b0fc42174dc3888e11346e0c13d0cc5347668e86749b7f31fc01d8d810cd936f629c866c9b7702c405a86591b730cac2074db7896a13726dac20505e536ce15086130ce536c633681ad1b5f05ac0ce4dad8ae615ac61c4dab8c7619ca6d4c07f0cb9369e3308447098a12126d2c18f0cd5368e32e83c10d9a0f126d0c4b7095e197c331867505ce07dc6cfc28705e9367614f82a108c535fe33a82871afd366e1c783970cf536660a481669a270ffc6894d97867a0d0433d4d958cea0a7c17b4d938cca19442694d918cea0a7c17c4d8f8cea0b846c6c2f90d6e0bda6c5c14902c936262fa85ef1879361e33a81f305be0bda6c2c14d029235346c1c4470cc5360632f85e7085d33d63308cf5090935fe33a81f71aa935f61fa846a9af319643498d789af70bec33a4d79804619626b6cd6d147135de6b68a349aeb35b451b4d6b9ad62a626b9cd6d147535c66b68a3c9adf35ac54d4d6d946231445194d6b952a315c54b4d698cea0b9c17b4d679872112c2354d23883e348a5b1c67503e60bdc5b182469acb084c0f982469ac719840a4814d0cc6111c2414d2f9a5e29526b0cd2f14a1357e6978a529abb34bc52b4d5b9a5e29626acca69043e29aa6abc1fd0391355616f82f49aa7197461c8393077d35460a481629a9f315412b4d4d893e198a6a5c5a10cea083c3364d49989e0a740e44d478cbe10bc21b8c291a4534fe1578d3e9a8b06543354d3f98a234fa6a1c39f00e6198a6a0c66507aa134a69fc21703a934f63098d3b85e619d269cc2e105e92d5e0c9866a96ab19dc5aa8b57061934de17b86749a6b197c21986d508612e1e32f866d0bce2e1c1454d33880e1982698c0c7050203ba697ca4d18a6293a67ec42519f934b613582569a5719043394d2987ee0fbc693c6030c0230746128c3c9a4b16642cf8c389a47106c61e4d21888e198c0a48c969a3f111c25684689a3b0a741794d1998aa178c68c4d1b868e147a68cc4ef0b7d345e04b83d90cb92fee5fd8c389a2b30e4225836b090533d667a8d13880a30f2688c6230cc1343e17082f69a1b0cc42074d0b840a080432e834f0cd934261f983ed1879341e32f80b901d9341617186769a0703040638c3a9a03196c1b5838a99ff0c3c33b4cfd8852030c61e8cfb98ae30ea67cc1df03b230da67bc30d0ced33d633083ff08921212679c2890bd2197a678c3f508c533be04a809919db134c3324ceb8c9a02543324ce98c7e19ca673c1970cd533965808b1099c72bfc5884c85990a280a670cc851401337e64289fe99bb32144fe4cdb990a27ea66ccc8513f131c663888b099af31c44574cd598e222b2669cc711155334663888a8999f31c44534c7d98fa210263ccc791059333663c882a999731e44144cc998f2209a663cc79104931166228802998b31144004cc3988a1ffa660cc450ff932fe62287fa98f731ec3f84cbd98f61fba63bcc770fa932ee63b87d298e731cc3d64cb998e61eaa65bc78d0f2132d63c6878e98db31b43c04cb398da1dfa58acb150ee132c658a876e98df31bc3b04c8399061d3a657cc830e993106620873c995b310439d4c3f987e1c42655cc3f0e1d31ae63586fe995331ac37e4ca796061ba2652c6710c31328e33484f4994319bc1544c9f8cb2007c3428020993b0f8432d4c9b86560ccc64cc0270cb1325e33182e10182) (ReplayFast.packedGroup 6 0x33264088cca9ca7394c6644cc7901a3322658ccb1198d394e658880e998b1fb46624ed18fd63312661c7e9198533063f38cc29cab39546604cbf8fc63302658ccb1197d39563f28cb199621f22622ccb10f9931ce6398c44997332e46224cb18f7232c43d24e2999621ea261fcc3f1c513c6e78d8e2899c72bf46714cab8dca32aa767c6e71955319e6338ece98d331a472a4c6798ce3b42634cc691ca53b7676e8ed89cfb39f473d4edd9dba3b6a73ece7d1df53b7676e8d6e9cfb39f46b54edd95163b7273eca891cf93b8e7718ede9dcb3b947704e819d0239fa780cf011df93c0e7818efe9dc73b8c6ad4ee59dca3572740ce811a5d3c067808d5e9e073c0c6b04ee39dc6292a772cee514913a067408a469e033c045224f039e06290a771cee31ae13b967728d729d033a046b64f019e0235d2781cf031aed3b8e5108ee29dcb287c7724e81943a3a02780ca1b1e013c0e7818a09143133664ef8cd898bb255c62e4eeb9dd63b52776ceed1dcd3bbe7778ee89e173c2c7834f0d9e1a3a0a782cf05123e3c22787c8f71e1d31c66388ed699af335c77b4cd599aa3be2669ccd31e2933466688f169e333c644468cce998f202c6634cbf8fc232fa637cc6f196d32c66588cb498df31bc6364cb1996232ca637cc6f162932c6658875f195e1c8c6564cab9956329c37d4fa383ca3aec3354fa19b6619d2672cafb19ca2bd457b4e679cce197a746c4af1d19377e1f08dde9bdb0f846f64c9d993a1972647c09d191d3c96792865e9c7f313c71f4e0d869e38327cfc1490ced377662a8ddc9b6b36d433a4dbf807236fa6cccd990cc934b662a8d2c9aaf313c6ab4d319a62197a703ce070cc93e766c586649af335e464c4d3f83b234fa7cdc1410cc53e6609d86629f2f31340544f95861219da7c9c4a30cc53e4626b8664988f311c2224f8f886a197a7c6c4330cbd3e2e26d86649f1313543324f878932198a7c2c49b0cc53e0e24e86629f0303bc32f4f7f832219aa7bec2d10ce53dee1e0865c9ef3009432c4f77804219627bac63d0ce53dce25086629ee3121c3304f6f890a19827b6c4810cc13dae1df865c989331242984f6998a6164a7b3c5210cd93d9662c85dc9ec7315c2e44f6189fe19aa7afcc5103a93d7618586769eb704e43314f59862219da7abc5270cd93d5662a85be9ea703cc32f4f5181ea197a7a7c0ed0cbd3d360b386649e970b643394f4985ae19ca7a3c63f0ce53d160b086649e8705943324f4185f219d279fc4370cbd3cf61de865c9e770f0c32e4f398632196279bc0830cb93cd61c2865a9e67067c3364f3181021972797c38b0cb53cb600f86589887310c1b04f2b89fa19aa794c5010cd53c9e27d866a978b30bc5e24cfd819a33f2792c0b101d93c8e5e685f10cf53c8628f866c9e3f313c2ae4bc5983e2f1278ecd130829344668886769d4f0ef46f18be918023a9a61fcc3f0e4d3c6e61f87249e3322cc45a4f17916622da78ac8b311713c4e48689109e2324344894f0f921a243a786c93512713c2e49a893a9e1324d449b4e839d062522783ce8312953c1674189469d033a045154f039d02289a780ce81145139fe73f8a629dff39fc52f4efd9cfe298273ece7d15213bee54e8a9e9cf739ec5534e539ca62b3272ace5515a939867308ae69df322cc45d4ef7916622f277ac90d12293bce48689169de3243448c4eef926a24f2776c935127d3bae49a89409dd33a0c4a64ee79d06253a772ce8114593b8e7408a2e9dc339fc5324edf9cfe299a76ece7d15253b6e54e8aa09db339ec5544ed7916622fa76ace8312a13b4e7308ae898f331e441f4ed19ca62b3a767ce5515ad31f663e88589d9b19343044ecb8846107461e4d11856234443394ec98ce616043204ec7851e0a4c61d4ec58cbe010c14380ec9d8737d409e4ec187ea0fc432c865f0072341a75fc2d50ce53af62088bc1081d3aee2c2865a9d7306d43004e0d8cba31fc1a58e0c9d6f0fd46dc4eb59b72196a759c32b0cb13ac619783270cf53abe63f8039077d3ab660f8c3c9793307c5e48c3c9d5703c432f4ea985660b6a753cbb718712f165e28c3c9d4b112c2354ea387ea0fc41fc86590cbe00e40774ea18072197a74fc44908d53a7622484649d3719dc74cc2e10cc53a5e22584669d2b1984229836b09053a4e223846a9d230e4c1ce8c389d1f0fec68c4e8d87ee111c2364e8b815a03bc59b80249b6319b401f8db09d1302c432c4bab8cb619741e083bd173a2efc5d5867b064e0e345cc84109d0f0c5c32c4e8598fe0d141a78db10cb132f632c801f0d0e009263dc42f0cbd32a632f841b086931ae08681269903196c1c2838d0ae215f45d88c38988301b461b4c839a261212622c7b70f7931f663e8c7998f231146398cb718da2c546378c83188230fc39287210e3e0ccc32d4c45988a31dc3db87bc988b311440d8cc5103232043f54c3f987e31ac65386e70dca32a437b86890df131166228c7b19761f1c3e28cbd0fba1a943ef4e838cee25146f589429d03288c6278a249cff39fc32e8a5d040e296a73fca5d1a96296a73eca8d18aa2a3a73dcaa318b22a92730c67515ca34145714e539ca619d272ac6771caa39843394e4d8086393273ccdb305e539de19683f5081d2d3632e808300fe1a84120824519122d345b28c369ceb344467b4e7392f6))) (q (q (ReplayFast.packedGroup 6 0x6144c64daf9b5e19b27f8cff10c112fee5d88bfa9b7f38346c04e399b96180279cc65d008606b45a64e878cb23a1c3638f389fe7344c2084caf9a223dba7e6ce190c4239aa7e2cc7f1f89377e1ef83d50cba08141f08ddf1f9a32bc7f986591c7236fc5b48ded1646017467c86769fe7377c195840e9963183c2708f54995f19cc7e68caf1bbe0f7c1ea865d040a0f846588cf30c9a31ec63f8b4d1b961802658c673195e377c1ef83d50cba08141f082890c9a32c27e6c4a70cc60b8433b4cb18cba395430086591b9600e45a64caf995e377c1ea865d040a32c46ce8d3a9963129c33182e10ced3bf62ef8c3c995b31fc02180391c5e138c3364caf87aa197410286731a7a32bc33184a71bbe11b42238660995f0b8433b4dab8ce6160c6d54e558656103a61fcedb187e3304664883b1caa332c4318ed719a232bc76c883d10a221a463c8c7d10ae21ac63888831dc232b477e887f1dbe23544688cb111d6239c4718d6d1de63bd46ba8ee71ae635c47868fa51f9934663078d189f9b3b546bb8c5f1312261c4c2899f1336265c4dc89b513623c544ea89d11f993fc637086029fdf389c3354ddf87be0f5432e820507c20fd41f886590cbe38e46ef8b6900ae01747f78cf90ced3fbe1fa865907aa19741f8865f07c20f7c102803907ee0fbc5a686730c9a372c7f18601051234f27f6ccf90ced3fae12383011e953fa612386b104893f9e6938f749fcb14dc3364c9d82e2353a71cc3d50cba08141f08e3919393f8e6938dd89fc3187c7a34fdf883e30f27eec16f186d3f6e58b800f0cf13f663318cfd1ee53f5e4e1850d13813f3e4d0899d1f523f3a7eaccfd1ea13f4e6fe82469fa30dcc33d4fc199fa3f027e7c9b9136a274c4e78fcd9df23eb677b8a1314223eb46368a81199d3f2e25c8e9a9f9303945a64fc798fe10b47c04fc5885a3d3a7e1c4bb1d353f062238f729f7f0b847b94c6f80ae017461b4cf99bfa33e41234faf868619ea66cccd91415394e4d689cc9cf726b44e34c5d9302264a630c98113313c167828c609ac3358462e4f119e0a317277fceff1e2135d646f8f109e1f237c7874d6b9ad6231a78ccf19118d32c66b588cc9e0f217c43b4efb9df621f276bc85f10f93c5e41b8848999720dc4274cbf997e332a663ccbf198d3c067808f171dae3a0e7418f071dd33ba46588d751ac335846adcd5b1dff3bfc77ecefd1ad735ac6b7cd6f1df73bec76dcedb1cf6395672a8e52993b0f5464e4e55988a395261fcc3f1f5d3c6e78d8c6e99733c6c65c4c739e3631ca7decf1b1f5d3c0678d8f009e2f3c6c78b4ed79e363b5a741cf1b1d053c1e78d8f069dd33c6c7744cb19e3632c26bacf1b1ae9358678d8d609ab73c6c6ad4eff9e363bfa77ecf1b1df935ae78d8d6a9adf3c6c6b74efb9e363bea76dcf1b1db539ee78d8e7a9ca73c6c7294e559e363952714cf1b1c51311678d8c449f77168c27b4fb98c4a18727dbc6490c353ed60a782aa9f67053c1464fb1845206e263bc299020531ce6398c769f5f31cc3e74cb999723eba714ce290f9531be63787ca9f5f31bc3e84c4598de3112769ced315e132de65b8af098cf2aec6334cb39572319a76ecedd1561333e6678ab09dc73b8c6594f039e0632ca7d6cee314ed3eae7818a76990b27646424f1593b23c527d4c9d71e293e9e4d289bc9f4b268c4de4eeb934a26fa62dcc5b13153b9e773898a9de33bc47754d5f9abe3baa6b6cef11ad9329e6af8d6c995b23644774ed191ae23ba662c8d711e131c64438c709cff221c73f4c7d98fa21ba65dccbb198931de63b8ed0995f32ec7684e299c521eea637cc6f0f752c565798af899571bdc6554f098df232aa767c6f91d9d39f673e8aae9dcb3b947844cb39dca29e2636cee514e53a067408a709e133a0453a4f019e023c2265acf0114d931be63787a698e731bc6394e2998de38a2769cae11da532de56f8ed29cc32b747304c679582319a634cabf18d13b765438edc999f2a1476e4f099e1229ba771ca171dc53c0e50a8ee29e133c247814f179e122832642c9f319093c564f88c8499c327bc6704ef993da338266fc9eb19bd3bde4f48cde99bb279c66e4cdb93ca337276bced719b533664f08cda9e133c2466c4ed79e12278a741ce8313913c2674189c49e0f3c1c4d74e839e0e26aa774cee913293c1e7748990996332c44c14ee9996225fa62dc96b18b53b9e4b48c5a98cb259c6324ed592ca3192631c96318c535de4b08c6298c3257c6304c5f92ba31826bacd7518bd31764ac8c5e996332c462e4d759962256a775c9331dd535b64988eea9ddb24bc7764d73925a3bb2777c92b1ddd35c64948eee9e17249c7854f0d924a3c2a6b0cd611e193c164908f0c996332c47824d619962248a778c90b1de1357e4848ef09de7241c7794d2f920a3bca77ac9031de935764808ef49e2323fc7884f1391fa3c426adcd5b1e253c3e47c8f12996332c47874d5b91f632c665888dc9dff2384658ccb111893bf665888c898e3227c6384e7f914231c266bc89d19ad3b8644d8cd699ab226466a4edf912e3352669c89519a533464498cd29ad735ac6684f19911e3342658ccb11e3135ae4488cb1996221d26b7c879196332c442e4efb90c232c665888469db7212c658ccb1106939ee6588838999b205c6664ed9902a3332665c8131995) (ReplayFast.packedGroup 6 0xdd433051098ce607641578dc6a20f080c5a64e0d9a163832882c201050e3a2287fc65b1b960cc487f86751e6a3aec36f8241040214dc336510383fe37d2880c4b90cc141c625c86609c8f09fc72350ffa1fe197c1f8865b0662103a87fc15f0cb60cc429b866d21fe0a1c33a50fda1fa3cf287fd0ff20e2103a87fc3f1081d43f65d88de2a1f7372461b50f989ba428c0b450f7854e355a840c0bd21013a8625984b11d421972638c66d0a6e38c47908c0709be30e26bdc67505ba09f46bd4ccd8a8614fc1204c3f85ee19d2836c6751f9634da7d6c213048d43466e585390481433e86790d11f593f3e86790d11f9d433686690d120da433c61f4f01a1a243348368f009dcb43447724cb5a1a232d2741d06d219a3a0a774d0cd20da3ba26add0cd20da356a6b7d06d219a35ba76dd0cd20da3b6a639cc73199931f663e8c709cff31f473f4f1ba0da3c6a65cd06d197138a68368e28988b41b46224efba0da433477d4ccba19a332a76ccc731db13ef68368fbc9e0743447814effa19a41b477f4ee3a1a23b8a76ed0cf1db93c5e8668f16999f433c6674e7da19e39f27d5d0d11f5531b68688c6c9d0343447404d61a0da43346b04d6ba0da43346b550f5a19a20ea879d0cd107931e663c8856a1e331e442a50ef805a103a720c64b0c9a091c7208f42a09f150c29b904f04812ec65d88c0118713f7e2238d7c97132e247ef50ed9a261982875ccf3050e3e3a874cdb31a0a34da84fc66b09c6427a60ac601182a3f8a873c2890c11439632e8e911ef5438e33985710c4233a2744ce890ce943866888cfea1bf142c281867a9a0f0fc468350dd87ea11b286dc65d1e761b4479e50d7a1ae196a86cc6631f061b6c7c250d786563cd286acc7f069e3d3a869c17309ca19aa58cc9c30a22270264fcf77193e2c6433c4cbb89be3c7a63ac65d0cea119c23184471f8a198c79e82e11a9637c25a2ccdb19ba39ee8398e7a96272c4c5a2867898fb31e442d8c7c98e741b463987df0fba31d465d507393b641cc4ee50d1947e3e8c52050cf955a42b45554c7998f2433641883f9106541b632d872106661c7a65dcfbd197540b6816906d0cd52fbe5f78e2ea1870cc479a4e89853e34ea83dd02b20f6198a83acebd082241d46ec4fd3a15a19847e985e70bc2179433a866d217636cc14f8d099a2634227e9cfd3215a36d27e9c65f1fa619b433a829f0cb63a248614fd38cc2177c2f18675053e2fec32c805b1fa6196a865c6b31e91432633a8d05041a37c2863c5df1d5a3fc2862c5832189430e3398fa1081e36ac6e78ebd182a19ac7f190c30b02161c85550c58b02161c855866a9fa7197c3398fa11b56373c6dd866b0b02161c855866d0dc2178c33a8fe3054e081475e832b0cb200e40448dd11fa619da861c6e10cd9430633a8d051e8142fe0578126a17b25ec0b9897c9d873b0c33150bb8cea083469d50b981a2198a85bcdf51f3142d61648dcea167137c7934e8980860cac74483310cd60cac32c805b21630ccc19590af8cb205ac79650ad99e619d2855c1ad04060902854c675053e36d2853c5df0cd942963e383a50f89348e3318d231ee5428e6f58676a143344c2288f6ea13f0cb4793509d894e198a6f3c20d1bcd426e339861f1ee9426632f80c101563d4284bc65f007e3c9284acbc50829424e32e83451e7942465f68bf91d21423e7638cfe9d171964745865ea11b111c67a508b84d20ab46e350898c563dba843ce4b1c5534b60b88d2ca073369c81c5085931e1abc4c6508392f605e44be5081818a19e283fc3ef08d541f63e3839f0f8941ee4398cfd10e141e61578c369a633e0469880c1187541de5348a6b044e088461b5075984230f2839c9c30d6a2702838c3f507f241be32c803f1e9d41b64bd84e712f941ae8318d4ca0d3263c0c0898ca0cf37d479b506599f63b2a5c5cb75171630ea831cda90d4a0222830cdf51eb5417e1f8865ea0bb0fdc1f78c3ca0b7103c75e83f71b99416661e83ef1e39415e3d083790f4541567898f0ca0a73134763504d87424132828c5371e41413e101866c9f5b31844db89d51df231744d989d11f5941366a183952097314461c50498c3e3762823cc7f01ce31ea822c415178a3e3a684c6731bb2105430f8d08a087350c6e0503f881640fa5fdcd1320692ed65da8bf9187130166028bfaa08329a45358215043230da81fc409187940f655a8ec7156540ee33b90398292198a81bc3a1072a30e281ac4150d8a1042819cc551d8d40c6331810701823942817ccb3196d40b64bd816d12f940ae43980c910e140a66f58f42a04f11241f78468976f3a44331810b176e37041d08c38a04b30bc3044e3b880238ea811c4010806366a810cc2f084e182c299867aa03f10a42128c3c9c5738ac335501d8c22166c2758f1ea03719741a28f3ca03331fc03d865d1a963cf280bc65d067e3cec1c88399187140561998f34a02719dc6f58f94a02337ac33b500f90e63b2c438500d82be33b2805c65d09563a446d150099182398c4615007938627047fb85070cf5401655a8d8915653a6e25e8e9aa007086c0d582489c9705ec7255001940e372c5024fff9b6634ea7fecdcb0c013fee1fa8e549fbf2dec61d4daf8cda00fc6d74ca99f1e32a47ef4eb380b63acc79a4ff98f8e01ac3e24ff79386144c4e04ff5931e)) (q (ReplayFast.packedGroup 6 0x45ac8b88f1e99e719b41fc8cf322e6459c32d516b8c2e18447be5173816e02b48b94cf38662196a717c3f90cda02cc05880ab0cb20d1c2758e2f065a45ce8b98c3b19e602c432c832b0cb533ce33a827f18b22ee4336859f07f245c4679866305ca3d046d98f1f09d23c74330517387f219b48b986630cb6459c0588cf2a2e719ac0f18bb90cda45cc32d8bb90cea1994336859f07f20ccc8b380b122e245ac308846508c6398c257916d0ced45ae7be8dc71b662e0478f84ed16ad45ce33283f901ba035c06280bd1e8a3d3432d81311be2421c8b34bb98cea1994336859f07f204a4330865b22d2198c8b380b7015a2ee419883330cd6078c8b9916b01ba035c06280bd018e30ec1348f7f0c2245d62be8f1e9eff19947bf8db322ea37c48438e65192219da843c66b0122026c11d9086a2eb0b8433b4f7f9e8234ec7a581311702399411d8f7ea2d719b433a8665025245ac1fc86610cb6459c05b80ad0d222ee48b9897d066219ac0f18333065645a4331891d14f6390c71e87b710b6236c62789db22ea398c2358465096e185c3088adb1ffe3aac7a0815b05ca201c61d826920023d2a7ffc65b066219ac33683f922ce02b405b827f187609a47a582ad0ced4006445866b2002078c4d4902b15da338c4aa8fff1e8238146da82e505c204cc5c487dd157a30ec58a87c515663fd45c082b3196e3dfc61b8cb3045a449c53490cca2eb19d4332812907f219848b4916d0ced45ce332865b06620ccc1fc812922ce02b405b866122d2198c5f984ed08ca11348b9916d0ced45ce33581e30cca035c06280bd018e30ec1348da516ae06cc7258091028e39928b6c66302920b847284bb997722fcc5f584651c9e11cc20b4bb99772105c8b68bed1c9e3cd423983af08d545b6232846308e60ebc6e94bb98cb619b42cf841707fe101477e8f210a762ee423284731ba60f447aa916c977319b420b83ff080a3bf4790853b17da18547278f35177245b6336841707fe10148b651678cb20d1c8b3517197d60fe4336865b22e2196480ec32b203945c632d857d1f462fb45f583f9016202dc05684650cc219b422484150cd6101477e8f55187a316461d908b0ced36b629e8606a2db413c77e8f66a1db0fe43308473082d44f677b913ca03b19641a38e2ea2d745ac2bb865aa2d7454433683f922d619641a384eb1c5e0cac32d516b8cda167c33a916b0cd60fe405880b7015a40741348c3b21da198c8b48660a1db09fc62c82e51e8236cc78f84e921da105280ec0b107f233cc80e866299e745a4330501d8cda19d433586650b3e45ac80e8cf3005a02b405b81e30cee0524170916d1b663c7c6d684ed1e8608fc6d2516d9e963d04156827f187540761fc85750c22192c80e865901621194322865b07ae45b28b7c2e51e8145b679784770cc145ae33985750c22192c6e75169895e3a4a6d6c6630cee0b840a4859f1b5a0fe408d84650cb6398c64b857707ae394478f90d71e6a037406384ed0cb20ccc7a080b705860ae41638c3b19fe2df45ab4dad97be2f846d68cba9dfb178c77e516789d638928a4c9b1136645244d4516595b22bb465b4e078cca19347034d1b8a6e346a8b0c661097245825facf2917ea3c9a846d08d0cc1458e32d8de5218545862238b7ea2bf0ba461d515d868e3cf2739d0831ce619b28adc3d51e7945667d28fcea2af19741eb8f3ca2ab19941ef866509723e428a9ce811505454632d833119e5414e8298d88a29f19dc6f58cf6a29b078c335514b9a220afc6955149934e421462e51479bfa33da8a2c21b0cf1450e3308e191ed93d867b086dd1e552c5e58b8678a283385432c513f98fe010c63d513d9422447a89dc067188144e6670911f142244de77b8cdf20e6272a807c0d1201d44d663d86ad087144ce6258c36a2630dfc7354e179c2e1972897c64d09a544b61ea8f34a03719741ea901a9a3719b42718d1a978330645e08c3c96ff3dbc5ff8f7097072e0c5bf8cfe99f719640318b2700c219e40158c989dc73ea44e98ef91426273c77b8a111dc6272c66d8a0f1dca3b745418d591d0138fe15181df03f605d471f511d8f8e1f1483e8d430cc5403e807911d19f544ae53e91299cfa2ada893c6591e1200647674cc9999243d2883cc7f1a2e0eac883865ca24b2134431512390e61084438511f94263b8c636911ea05b160c32d5083a10640b432c512180b230da88fca81199d40fe422903f1085447643988712237108406a8662a2330a1c69d4c8ba22243fc6e5865b066219d4102853f012a14dc336840f0cea0fc432f82870cee34ec70581211915445e00b8658a22b2a046338a7d1cf938c63368e3b209e0cfc7185113882611cc235504f8802100c6f78d12a21b19842238f709d772f2c7c74cf38cb60f5c79a51118cea444432d8dcb012a33cc102833104823aec88683b51e6944366e58205012a33cc32d8331221a197c36a840e99e7196c198857f0b523cd2888c675040a196c6e58331222236cc69d8cf31fca197c1f8853f18f602548278c7f1d762d341d88f349fcb0a1c7f251118cb60cc429f8411012a413c75d84671c9e11cc33050ff9b96196c87f8d1707be0f54266865d0cea08146ef8b4d1be231fc679910d1cd1443e23f8e4ea21b19741988cad16993e5e2038f96995b00e432c83f51959440e8818dd4a217) (ReplayFast.packedGroup 6 0x42b46f85011840a090275cc2411fa63ae28c7d18f2022196c1ef83d50cba081472282411fa64002722d011231e36cc32d83d507be19741028e44a31f463c8c381171d9234ac85184dc9a57394425c84dc9d93461c26e90112146463c25c81171b82198c764829f0ce636cc695865b0b02373a695c65b0cee0a948c791871a56453c7f48b7b206a340c5c44d2ba30e0a9c6d982171bfa37d40378da31ef619b46a581ad1c8a0902764d011231e461c14f8117054e36cc26e90a309723b246e086770cc6438467f8f5d1a562d6c6fe8fa31bea01bc6d18f7b0cda352c8c64ec9a1464384764865aa06b352c102915aa0230a7c8c3918f1b664042806cd4b1be140468088d17201a376c26e8cff1bb211ec20a903507e20fbc1fb86590cbe36248738ff1212e19b27c8cdd908f61052806cd17201940468088f90a31f196c8c38ddf09ba3f2c330518d835a09028c3c4a70cc6461c1708676a31716047d18246a30f129c33184b30cba12c432f829f022e0a9c0928db31bb2344432d8205230e345c04a86771be2462c0328dfd229e3e228c5cf312313037c7ad51878966197410284b10cbe38547fd8658a30b085c1234deb9bd619da7f7cdcb0a7214dc7f751838cea0b7c0f98d36a303055c8088f8a9f23345c0ac8f90a2ff12cc6764f619ec219aa8bec2c71a7545ee0f1866b0662196a7d7c33f1f5d3dfe8568f7ea2f302541255105a20a19d2679cd9d0ce9352e6a58cf30cb945de32d8e191e5d348e63f8d22a19b197c1a78d80a04b04240934ba19742378a691cd4b00fa3cf27cfcd031ea1385e6a590ed9a16081479e5141a15a179c5dd866c986b26a484289a6a003372c3004bafa15a42ea618cc310ce92eee5dd86749ecf42b48604c31850e2eee1008d3aa29b345c2638bada1463d0a755c66502523d125e5c4f10cb1441e883846108b23e8432d86731796345c7558f4321462eb4686914c975b3afc688840f06fa39aa890c05f224137de32f8e0d18f5345e68b865a979704a43328eab0cb5441e7d091070cca3aac32d4cf58c3e33d27ffd0ad1ffd45c616f86769d5719d41ea865d040a377c69b4b899a16197a883d1070c1e118478e8660a20f441c5c486271d5619d48b8860f08c2116422f8fa1181e2f2c7a18e65023e045408d865b0cc2103c6fb8db9064e2eb41be84150cd61964735840121de2eec6188f671a6e34f43258fe90cee086c10e82e10cc632a407d80fd01ca326c796816f1ce237f27b3c677040a080432e866d1a9637bc8758f650c0e14cc33d8427085645b2875c66d1bde17fc2f58e0f067e19ea618c6590cea30cc87490c1186230ac8758f8f01ca19b4796860702e614cc102867b0cba0cfc6a58f669797441c5c486270cea116422f8fa1179630cc87490c118621adc33690a30cee08140a4865d0cc63e4c3308f6f1cba2ebc29990229797428c6079107171218cc33a91710c1e116422f8fa1179634dc69e864b0cee40040a483050cbe3dcc6a68fe9048a0a1c61a8dcb0cda397484f91409797441c5c486270cea116422f90a30cee081410081491ac6197433686631ee635347b78b99179630d472e8baf0a66366a883c60f08c2441c85685df21da19b2883cf1d0cc12e263308b89215a183c23090ed0cda177c78e4fbf9b4e3d0a5c4c6611d5619d4307846108b2117c5c490a31f7d2e2675586750c1e118422c845f17123efe8b88f431cca04a47df865a97132e2433a91710c1e118422c845f1f42196c1eb865d220e19b41068e170cb20cac85d90e9050e197c7cf86090832307c6915107a20e2e22765cecb22d9441e29c8600a12b14e43004b899d5619d4307846108b2117c7d08b89212a04a432d86611f7e39b48518f1d0cee052488390251ee5441e33a90c11856439a7dfc40f02a218241c18f75082a3c74688847b0cee2f141ff8c2b1f7e373284ad1711d56183c230845908be3d0c30490a3212a198478e8c2b0cee362c7b95095a12a18225c4cb890cda19d48b8846108be197c7068c7aa00319d48748d3705c2348a5c4c45f08c219d4755820121da0a1c8748fa11a6e196c8b88c7b1712047c7a190a320023ff48834b8998fe3e8433a8d3721d23aac8b884611b520eac80090a31e86046c6fb840f216342c433550018cea116422f8d4d05c219da755cfa117d6196a7ffc5390c013dfe7f28600a2e70a1c3364beb8cea377c5f550ed8cea080469e4beb8cea0f5432e90f3840a34da87ac65d1a964392633c65b0ae20dd4797502198524082722c6b11c89421e11c908699f72c8c67d4e7d9cfa319a63ccc7910d943c6878886a997f32fc87a4c7398e643ca76cced921e545c668b865a99e7084433a4d1787c2345c3324dbf9b7e197a863c5e3218d34c6698865e995332a432f4ea79d4e19728aed15d0cb9456e8ad865c9b17362c332512fa25e1992896d12d0cb5422e84586729ffb42b47fe4fc787f23f1a7e2c3f91f8934661fe8d18a03b407432c51678c223c7a5dccbb90ce619b41fc865b0afa459c308846519d2198423a8414a2cf0fe40589166a2d7398c7284bb98cda0fe432d91671a1a02dc056866b03c62ee413484151876316433083ff080a3c7477e86151c5f13a47aa4bb9977238bc8b583f919e645c45f5846521da393a8b8cbb922d619b42cf8bdf17c23c7c8b88de50cb545c6336859f1772)))) (q (q (ReplayFast.packedGroup 6 0x3cd41b59163215e197c84883a10cc619dc0a48c0501923e641708674980b196c1988f352122247446d9009215e222c32f86632056216c71e88090f6e390c65c836b22c60e843e28f1b19863324426886310f6334446588e31e263c34604857b180a19dc0a48a6b180e0ffc8028d1308020dc41b683751f42343422d919b21fe19d47538e57050a42b4303905b1f320ab4681519b9e7e39cc80490f110123b644288867110a3b8446988eb18fa3b446978ef11ae6316c43f8edf119e239c6ae8d7118ca2624631898713423bac4e18de115b6454453d8ce312aa466c62f87dd130a331c4ce8f1713763c1c4e98f19190a3c3c7888c61136e45244e789cb19c2337c508911f1e7a3f148568f651f5e19b472d828715d62af48174e858cb60cc4208519b812a39927b2c5eb1ec9454632d857f22a143766f78e0ea15f0fc46864e579a0a19dc17086631d22395a81ac4b11a1640d2849c36b1bc9423e84786769e7f281c6e58a04a08f19948388f8aa137197c1f8909b1e3a178465450f38cea12b425b86630cba0b848794e95882a2f1c235503b896637e26fbc27d187540461a391730cbd3b2632e8f3d1d92368a7dbcf3d17e243f2666c537199a2fce100866c9fab0cd432d4eaf9d5e3f52720c9971dee26dc4e74db38cb60cc47d081e31f46454479a83d51b66307c61e8c251c8214dc793860117e618d43298ca51f6e1952720cfa1186219b26d9cfa11e5630c43364f2b8a6e181c7958c231df93a9e1708f40a31f119c36a8464a26344c432e918f0cca02547534cf58cc2303c67a4ea7a262463c14f8121024a3a9c6d98e410ce63d0c33290110cb6463433685e707e237dc256903a9c830a7c72050118cbe390632e8de70cda19cc7208fd3212a18046e58fa32021390632e8fa3040a39046d480e51be136ce75391310cba463c14f86730242045c0928db31d2a197c6f3866d1b9e192c33b82051e8636a470a80e50cb2382c6f88dcb060a3fa484f4e9587e21974332867319d23a5433b8d8b040a198c6d484ad01ce197c32e82051b5231fc82385e51e7d3a9e8c781211e8944c614f8673226219b475390930cb646362c08fa30b0619ac100918ca1273a9c898866d231e199414f86730242045c0918db32126197c1438ce91d2a08047a28f430cee466485181491be242bc2578d0521ba3dcc32c803f08da3e041fb901ea1273a9c8c781211b6612dc1f8846d0cee42be6c58d829d4f44c4336829f0ce6048c0928db31a2e3a9c32d90d7202a19647978de10cd642bc01f865f096e0fc42368f4708ee198275ccd0505c23532753c65b226219b48c78665053e19cc816866b1b6604941538123022e3a9c68b80951d7212dc849865902d60fc48cd85811f4615f479e8f7b08da439463f82010122026c74281ad0cc63ccc17582491686425c5db8145193d3ae6339902d0cd619b432f82870cb6080475c83f523293a9e3328673205a19ac3368d4b1d4e117425b865f050e3ae432d91958656103a753c67323362fa46a5902d0cd6025468b866d0cc23a9c63f919507e20d142368659215e00b46e98473082d4656339902d0cd619b432f82871d723adc32d4eb99b621962753cea721fa11b486e83f10cb2197c0b5803f1e5a00b46e9519b8ae2196a898d131231e199404a919b0cc644c48c7829f0242048c15381251b663ae43398ce91d2a198c2578f430cc2428c22391950cbe437432c8039040a418c6a68f93186641742365195888e12bc1f8846c9d2b187c3304eb99e8a19943398eb918fe0d3c1a3865f01f603f432d90750b063e8c33582050482462c04481ab19f637f433b4eb98ce612bc332865b0ae2160c2c08fa30afa3a4433582051e863ae4851862d0cee358c74a837f1a4a0f1a8cdd131231e19940908677012a362a898d18f0cca048408b9131096e12bc32f8663233646546a591750cee4666331916d05c2036c6f84ecb84fe0b946f851759b3219da8cdcd171f3a19da8cad131095e198c25b865f231e199414f86730242045c15291951e760d1c32c8de1233603ec33b916d1b1605241708d03018a036c6f8822f210e2dd47ae519b9b3219da8cad131095e12dc32f918f0242045c15382a50cee198c332916d1b1605241708d991a06370406d8d431be20ad41178cf6a263463c332829f0ce6045c09181251b6644c46d18de10cd619dc8ca915d233645d41ce83a11d9545d632c8f3d18fe196c640802d1e5a05cc8ba9198a337196c33985711e5e2ffc6745199a1ca466461c51958ce6196c2cf91950ae234947489199872a3b2e33181491a8f0b846e04f3f8cbe3cfc6a38ecaa32b3cbc7a38bff176140860a48676a0eb19cc325910d8b02373a898d18f053e04846d986771a2e19947ce914d2262196c3398dcf1bb22fdc3308663088e0f441e98e8d06fe0e0c2be910d20ea3a44201840120423e4a898c6730cc2198c223865b07a20f4c746846d07de44c4674861f232630f42999195221a465e1be8410a32b198c8118e3b084e3e4a898c62d2261464e1f783f71dfa30f43039191985e30ac7b9518f853e19cc326918ea2c3458480550978cc641347ad4b5b9a4a32ea5c4c2df03e637c2742c65d0b0615c4335846d1c2e3a147534d2b98663e4a764c59f1d21461e32c8b37200332643458f76a31f19848c7866b053e36cc6d5865a9c8b) (q (ReplayFast.packedGroup 6 0x2d8c1ff8405219219b477e865b1a1a0cc48578e971d6e0fdc68986750c0e19dc6168c2b178a197c656865908f211cc87882051f0e387c6d48e5900da45f68c28c6ea19319d432d90af0cbe31cc1988c051a1a32b43308b6307ee344c75b865907f211e4239836b1d2e3b14143820d02b643247518df122fa36a479b8e1116d204d47c38c6f0cc60ea46f28f3507ba3682602c65b1a1a31cc32d90af0cbe301402186611d2e2d8c23c847306d60cc41fb8d13188642b46148c2721763b047518675053a056c1068da91e6e37c45918b69026a198c7c383a91bca3c8479a4da1a30a19da790c6770b5633e2621c66116c604a41fb8d1318e6196c857865f180a010c1fc847908e610041b8836d1d2e44441018607178a17ac61586770cf619d4762828702b637c479b82e11885301632d8c73215e197c1988d0d195a19845b183ff080a19b477e84010cb60db41b88129215e3a5c23c847318e6444432f83f507ee196468986070bd630ac5e2867b0cea19dc04a820521e23cdc621c663074e3e1a5b1c65b0662104274bc12918e6444474b86610cb60cc41dd83b50772374c1b6837116c634341f783f7082219b420084051a263bf462190dc98e73a5c32d90af0cbe1984198865d22a212bc331867518e63014625836b1c9e374c7d18d1707a60f4466684111e4230c41008da1053a33e433b4c058cc2196c857865f1d2e1974257866318e619d41988c051c9e374c7d18d1707a60f4466684111e4208041438df105c219da790c3ff080a0ebc3368efd1c663c84270904e980b198432d90af0cbe3a5c32e84af0cc631cc33a8c0506620dd41b6837116c619b429b8b5b0cee05241708d0d07de0fdc7ab821f0822101477e8f5d1b12181a7abc66d0cb60cc41fb8f570bbe344c2084f578cda14dc32e865b066210442008d130a123d5c72b8e0e9eaf19b47198e0f1eae3cd46248fae96b737945ad8c3896c73a5c33a84af0cc6196c857865f04020a1c6f882e10ced31ce32d86750662352c1d98dd306ea0dac692866d050e37c41708676a25731b47408a8122553a5e60281290cb642bc32f83310cc23a5c6398d4b0cea2d8c32e8467088e198c6a38e4f0ade349433682871be20b8433b4d4788e610425b1c1290cb619846028c7306622d8c1db8d471ba52d8e0948c050cb633c432c90af0cbe19845b190f10ced39260348dfd186e300e1578cf698e704a43308c0518e619dc32d8cf10cb242bc32f90f116c7198c2238466a1e319d417081490cba00e404a82051b523cdc61f8b2300ba451e15c914698e704a4602865b0cc20cc42338c731c9e11cc2084c738cc2196c1988129180a119c639846307ee409c87891111a8e374c1e88b630cda300c202904f1dfa3922601c65b066210426a3c65b0662119c239841098e7196c1e98dd308e61042878c129180a2d8c79f865b0cc23a5c6f2866d1fae276c7398467088e247447988db201242bc445885b1c7a43c432f86632056220c77088d311d634bc6b987b71c8632e43ee8cc118e62144433887f1dbe233c4738d5d1ae231944c4858315b631f47688ca718b6409c23183f7200a454453d867515da351c6018c0914d61f1c7bd8f1b1a2e0f5465f880712aa2af44268cc71aee218c78b898710f63c1c4d08cd11e323bac4658f0f1f52238c7888f131e1a317c4c2899d18c226ec4db914913a6273c4e58ef91dee336c5098a11141e447c6368e8119662a0453e8cb7225344a46728c6917b739845774d478cda14dc32d86611d2e379423183f7204e0cc46a383d1082210148278efd1cba3da43038bdb1c61351e23384470cc611347bd83a10cee32446a34b638252196c857865f180a198423384470cc619d410082871be20b8433b4c05980a2d8c7d0865b215e197c19886751d4a36cc69d8e4f1ba6160c2bd8beb1f720fdc6524fb98cb60cc42074ea58cb60cc42bf8e4e9b67196c857865f0cea0cc433082050cba374c68b83d307a2103c1fb84111b66344a624c4f918912d8e0948c0516c63e8432d90af1862197a5b1cbf11a963e8432d90af0cbe0cc4330866d16c619748a88e4f0b32374c2c186751bca0ecc1ea8e791d4a0fdc652cca51f72195c3298f7e96c7352c32d90af0cbe0cc404a8cad1ba60edc79b8da91646393c2bf8fa31f422d8c32d8eb70cb201747f65119a23219d2602c129180a1974888865b215e197c7428fa10cc219d48c9905b850e42ea8c9c4050cda19d432d865d08f211cc7d08d0d08b6464c33b82e1040a34da5d1c0571bf930163308e850802196c1b8836d1f4242bc32f8331180a2e8c1e9854118863ebc618866c980b196c33090af0cbe0db47428405180a056c68683f720b62f046d9c3ff080a3e8433a8c311b6619b46668efd0c0e17ac718505b86d60dd47d0905a980b04a432d8e850cc20db41b583751f4242bc32f8331180a0f4c60b8c312226349433651139a260ffc202865f186219b429b8efd1c6217ac3034c179f420fdc60b8c131862444c33683af07664142602c6611d0a100432d837106da0dac1ba8fa1215e197c8b1905b180a305c6098c310cda14dc7908f570a063eba82dcd25233730c43364c05825219844798e85180a344c32d833108020dc41b68fa1215e197c8cd91131ef60f1c8888ec1215a30c433686071caf17ac7d7519b88b63432602c65b0662) (ReplayFast.packedGroup 6 0x4012704cb991c11470e7d38c16a38335cc76a51bda37a3c328d7cf1b235d46fe6818c3b05d239428d6ccc7235944ee852913a9983330485e502fa05e3c5a8decf13237721ec66888e29c9b393432f51b9998e1f1c78d51b781a230ea8d7ccc7235d46d65958c36a36742b469d51b183ea3eb2780cf011e2146be78891ad9e2e3c067808f0ea35742f46608cc30fbe46a683e8f1a9def3bdc65f51a7998e3c5a798cf111991300e33b82e118053ab66128eac9dd33bbc5db4c5f90e6030c4384d77980a32b2672caef19c944566368e8122293bee7cc8b351b8132b66a38867194a32e466090bd109a218c4408cd71b6623ac6978cad1f72239c6ae8eed1daa38c477d8d6f19a6464c4718f131dde35dc75289a113723c3462f8e85133a26d44ea8ef9181239fc7788ee71f4e3c5478c8f0f1e22433c6308e7313a23bdc65f8c6d150239f453e8e811fda2d1462e8ee9131e26340c38f30a34b2d2c12051a398be3a144ce904aa16f0ab41578d03216d46861028c26a33f30dc6fe81d70491467632c8ecf1e12004400a8678a09731844db8e732273275489c4c05980a19627e6c6611f9a30e289ccc8522712d8e14e8e48a2771f1489d8b63209545d65b18c389867336c7f651959ae22ede6bb8ea49c4721cc80f8870a2771f1c89d87c4a28b08748a250cfa19e318461a89b71c453cc6439887101a63cc2668ccd12325425e6b88b439e1a41466bb8c5f1d4a41427e0c66309723f02817cf1b198d403e439900f10e13d9662f8e849e63033c33c4dd59baa1a9c79850519d0a447a889cb630f89305e76b8cd12326238c7898eef1aee3a9488f8e8518be3b467868f0b12363c3c8158f019e0e3c6259bd001166e3d42800d0010cb14566737865e999331844db8e73139e44dc4e58cbf19b631b47f68a811d0229f48a44bf598362fd28a4cabd1cf937166e2865e9ce739cc8a450bda17a332279fcf3f22b13b8e79f8ee2a19f39cc79f90cea01339cc80490bd1e7e3c02741ce73201242f47414ee9a01242f47398ee89ab7402485e8d5a9adf42f46b74edba17a3b6a77dd0bd1df5336679f8cd8998f42f46634c5b9ce6316a62ece7318b93c0e79f8f0298c339cc6304effa01242f477f4fab9e7e3eaa6b0d009217a3582773ce731dcd35ae85e90091ad53c668048f189cff39fc8048ed0998b402473f8cc4a32740244654e859ce626127f6cf3f141d31e663c88829db33b644294ca598f222127dcd009119d36ce80488d29d4b39cc4c34e319ce6262265fcf3f1421302679f8a129a8f3b644284c498a6e181a72bcfa1053e11a27abc9b5132e388e4ea8e229d8f196414b82951d8e02b47ed9000a2ab199425391549a9307846a4504f8c023af48638410a197432c75f4b638f8e3fe45b14cfb855a09a47a54d4f853609ac0b88285016e353a720c5df0bc63c727e7cfa11a6d375e32c8b271bad35260b78d489c9319dc0328e48a207440c6d44d938962364a599cd3716e637c2598cb311666394288fcf3f134226744dd89d31df2321488f8fcf142230d47204e59830605ec049808f0cf13a2e6f48f889c4726c489ccf3f227131f61ed865109b92d167298b44a1073b6485e90091ce63cfc428886710fe3b7c46788e71aba32e46608cc9109a218c43d8cd11196238c7898eef1aee261c331891d1ff23c3478d8c5f198e261478b899d1e0e26d478c89d51e1e32147888c61136244e64e891389883390c3304c8399061982655cc451e3632ac3e387c5223a2c9c620865c9cff31e473f90830cc631f4891888aa10731e473f8c7d2056222263cc6611db231e471e88509ce739cc33590831c4619b273fc8831cfd3d7e30784629bbb37f47f44c279a7219d276cced9217b202468b88069ba300b46e88fdd9fba3cb2711ce23217a1962790cf210ced327e2238c9e9e433c8461386730cc219d4887866b05c20b7c16e8663088e377464fc4af08cd37761fc83f50cb237741f886610cb6078c32e8ec1012a36d4102803901f603f415c8da9193e31bc7f4824b0b56169c79a8f2f005a0ddc7af817f03123a2c61d4f218cc219d433b82e10cc6111c2324c278cea443c335864b184e056c07d80fd0cee0b8416f86631e4208147f48217193e103c72c86590656196a72cc03918de36a42578462993f085c10d821d07f20fd4751865901b231bc64f8e5902de33ec6fe4f218cc619742578467088e1982613c64d0cea309c73280951e42198c17086769e4319742578467088e1982613c6750c9619dc0a9910f0cd60c147f4820519221972621c66b02d609a47258e2b16ae06a40158678a21f443c32d4da19a262f146148606a21f0cc42088c730ce6160c7a38331221e1982708c0951cc9396610280889c3f3e847a0513d9e7e315c5bc8c3d131a2c644cd89d3136a3be44e7913ca193428c25c8e649d3f0fbc74f50f18cc6111c74884af1a992f6e5ed8ce4980b3c2400d8ece96c70ea43314d65855a19da656cedf19aa2224815887aa10b26844dc89bb134e42144cd51119a223d2a74bd0ad1f4236d2639cc731d2e444432d8331012a42bc727857f1f46197c6568d0d07ea196433b8675040a35948bed17d1b5144460948c732222196c3308b63180a34341fb8d130c0230943014c0598e6196c1988c0521e2025486450f18cb615fc1ee8f34a19304a463991110cc2))) (q (q (ReplayFast.packedGroup 6 0x35c46328cc5194e316c3368aed0cea0fe422e83f707de0fd476088db0cb242b414288e3007247e47898f9f1e1a318c4d08eeb22fe2b6c42d866d18ae30f458c8d7110f633444718f131e1a318c4d089db1e0e3c647878f05133a26ec7dc8feaa2ff19d410282cb22fe477404a8fee9fd7276c3368c57187a2c647d4900514f644a463989531e2219dc72d8d59196e305c6645129957a29ec33589a91fea26d44cb89cf13623bdc4e58c331dca2a0478186771966356465b8e812251480e33092030cbe196c1f88675040a3fac339864d16b2481469b4feb8cb619d41028d9d1a6e377c7e5920523ee3e2c3268feaa40f3a4c33152038cea1984102865b240619cc3268cef23fe48166ef8fcb09b9480e33a8661040a196c90182cb0c9a30fc8368ddf09b9480e33a885b0cc2081432d8adb198647946ce8c3f20da377c7c58feb812a3fac33b4cc38cea198471e88f307f20fc41fb83ef07ea3b0444590050cb20a1401c8abd1ea2351c742907b10fe3b7c4768cc51a5e3bc433a87b70cb6390c65c89db0cda081453d8aed0cee396c6ac8cb719663f0461f8fa102420a74163846711b6111c22688e70cc624746ae8ff91a0635cc6b88f1b18ae316c6328cc3187a213458c886310f633444718f131e1a318c4d08eeb223e3d944a98095029246147614fc19a0a0b847e04bc9840a33bc7f786009c4b31fc7508e250cb213bc1958bc9083148068d08676a3ff30fc6f88fa11ffa3ec25accfa1024232128bfc64d0cea081461f80391a76377c7bf8ffd19da45fc33582491c56129c8b88b590cc631bc6ea8d491be947f633a82051a2e37b402b91e0992712c464951b7a23646da712ce250cb1430e32d857f218546b60878142a0e73c4c6ba88f51e3238f483950a588de3e2a8e5cfbd1972472c852503f98f223ac6978d73199621fc76f88e71aba35c46328e7f194e316c5db89a11dd6331c431887b19a2238c7898f0d1eca267488f89bb20962c64788903f235947e68fb8d1723f1440e01c9102a3f73e8c8bd8e4ea3f300e432d8fa322f6076479a83d5220541fe227907ea3ef3e8c8bd8f34a3eb315c68151f3815a02dc61d51f188aa47be23784149a2b10347b64f9f9f3e197a74ac3ef1d29442e6888e6b221634527ddcfbb0cb547b66378dd4a3d7273c5408ef718d947a66e58c14a093412433951e798fe03ac63d51e5a2f6103a881d10303ea01a479b5103807231bc8814df39be6198268acd150cc13eee79786c91ba5328e1fa8cf2a13f19ac02180390cda427c32c4bd9a3ae3f72794c47d1e5d3ec683a82411f46373a6ebc44708cd2d065ba8b4104da375c7d8826e97eb12e47c5513d9a06197a842cfcb1f112de604a824696df19dc55e8b6f215a30ec81e8c5716f209a45ba8cb30cd6269c1988cbf1fca421475e84110c0e3c5489e8401080630342708bf51e522f642fc8ca31f7617ea8f1cf7d16ee3afa84fc537213d47861238dfd0ced41866819060a25329f489451df8c9a3ff46f851dd8c9a180288bc32b222e326a8edc677056a085c7ac51d985c23f2c6ef866309523e2a8ebcb230111374619586590072374404451c39daa470a8eaccb319c732dc72dce5b19c52c5658a8ce2a17b11fc7274fb993a63be2743c53b0c012f265e48e869cab0fe40588e550cb136ce4268ed89d4b07e416f8d3696572cac8004fcd874a3f32718c27f05ca0bf265fc331081d2ebe5d785e70cd93aa60ed8ea8988f311c75850a18cc2428461e4cd799ae197a604c3a3074e3ac2770ccf71e672dec7ae4b6796ce3cca66bcc7b0dae3e326aac1f91aa92e166f88b8519fd39ce7718c6198c239ca7f6d1091bea375276ec66b135241a462e8e5299bb423c30450dd8cda14e486e510da21a19ca85bd0b70cc539ee6198e7b19b9454e33689db200e454a65acd1121953eae66d8c689d673acc32d51539dee272c6368c3322a63eaa66cccd919693c0e7818edc9f573eac76e4ccf9f56333a66eccdd1fd932966528cd698f331e47704e85994a3b8276cced910d1332e76c88669a8f351c4334cc7998e332a782cf051d0933866708c0899bf337c65f4c6598ca38c2631cc631d49335e66b8db29dc33b846d94cd599aa3ee276fcedf1f71330e66190bca1d717f48754dd19ba21962795cf2b0cd5474e26e8f42a37f46fc3314fff8c9e3ffa67dccfb0ce532ee2bd8cba97132e2433a517fa2fe199267acc0b19e93b2e7658674a12b192c84a50159a2e405280ccd1720314746856828a9baf372c0db51a1a34219d26eacdd50cb9432e865867296472c8c6eb4de79bce197273ccd4b1cf132867d08ca09ecf3e847b34f578cd626a48348f56a393238c43191c8a39f15b42bb8c38a3730fec2074b458cb62d1479a85771c313c5e43d8ed710e63c5c24591b8a32726e484289a899a7334c8c94e6199b631a47304b439ae23c4c5a151cd8cda276c58c8cda9df33be46044ed59daa38c2895c99d132e267c4dd89b5227326c489c4b459c9e1b3c6e95137a26e2d14895517587023db2852c7c5214a45d2839d1a71e0d38a63db8e289fa31e843d1836f1fa147068e08e30990b0fc42314f159e2a321483989d2a0af415c61c91cb8f420dec3d151c990f6334266dcc611ce626dc4e889cb226e336c895ccbf1fda44aa6c9c66507be364a8e3c5950b3630e28e2d03d189a) (ReplayFast.packedGroup 6 0x30fc02e8fa123fa119c8fc8d82a4070fd432c803907de0fdc1fc8675198619b4102865b02ba19dc90191811f1636fc14e82b921f2391467f8dcd229e2cf4624821d0426085c10d8dfd0cd631bc8eb9001164239c287cc6751f9619826dfccc302ba196c1fa865924063e2c33a820520da19826c0c05d1a91480e01c8675040a377c6f68c3f00ba0b1c8fe4c939f4244c46494cc38cda19d41028cc30ce61934901865f09620fc467790cd1b0231fc6df8b4d08c63ff469e52038cb6480c66190f90cea19cc326820523be3e7c8ff8c3f1a2e02547d091311f12376423284710cc13e7e32d8cc30cea480c87c84a70cc60b8433b51df894e198c25984b10cea19cc326820507f2116c1fa8ec11bb6373c32c90ad050a3ff47d18039169a477c7cf8677012a3e245b682e11bd2337287cc6750ce619341028cef0ce6193433a91ff1bbe43e46764cc3a40619b433a82051986129c3318fa923b60b1461f82e10ced476e7d4866d2406330c258888b0cbe129c331902b18f2331425987df1ff23ef46608675040a3b2c48e89db14f6196c3db8aed15b6476c55e91ed1f420a7414f82c108ca236c73188eb1ada427c26789530cee396c7738d592342462465b808f012619844798e431c7a34bc6d98d7310fe3b5476f88e71aba35c45db89a11dd6419c33589a92006216c75b8d7716dd419e198840ea13f198c7318675040a328c330909f1be2419c04a91ef1f11427e33a82e10ced328e68b8ddf1fde391430051ed894e198c33a8205187e0b8433b51db8cbe19d410283f907ee0fbc1fa8ec10cb242b414280391f3e3d445ba826916ee19ac8248c4905d637347ac91db0cee04bc10991ec9f5319b49018cc30cea0814258865f094e198c259865b1f52328c326909f1f420a7414f82c908ca398c8ef866120c237c46b29066a0c319d41708676a3bf345c6ef91df0481427e33a8205187e0b8433b4ca39986129c33184b10cbe12cc33a820519463e8414e829f05361194731909f1b8e19dc88482e1055a41826b2c0951f1237a48415067a31219da84fcfa323ee07640f1909f1a2e419a651c6750cb630fc6518f7c9f5319b49018cc30962222c32f84a70cc640ac63c8cc509661f7c7fc8fbd1982247433a87b70cb60fe422e83f707de0fd476088db200a196414288eb007247e46b68f9f1ea2315c05e80c520ba2c6433088f31c8638f46978f1b1b6621346b991a710fe316c4328edf10f6239c6688d5d11c635c47898c651e1a318c7d4864d1aca371a7d4c675215a276c336820515da3dfc33589a91fea3e947d4899f1372266c4e98ef9220647747fe8fef1cb238aa881cadb1b8e44a41598f65220602544a94cc38cea081432d8cc30cbe0fc42f38d9d1792193433b8d371bbe0b848fb86631d7e0c045bc9046998719d4102865b1986367461f8d3b1bbe42b48fb8bc90c9a412433b830105c219841238663012a2fd2661ccc30cea081432d83f907e20fdc1fa8ec10cb20a1401c8f510cee19847e08c3f1f420a7414f82c108ce47f42238cc90cc5412633a865b187e3afc651cddf23ed330e33a865b19863e8414e829f1946367423386591d8200e41758661088e198c8fc91fd0cee33268418ea19bd205247c54cc38cea081432d8c3f1a76377c8568bc923ee19347be52038cc238f442d8d470f6e196c7218cb911e63adc32c92030ce6193466184b1094e12cc750865f1116198c48e87df1d0a3fe48158cc1198a3c6c43f8abd109a329c8d38edf10c63b5c78388ed19a23c6469788e911ca35cc6ae8f1318b635c47868c6518c6332432f8ad911e619844ed866d14f62bb433a83f908ba116c1fb83ef1d823d4446d90491b56401461e82850cee396c6818f0f0cd626a458c8d59196e3fd47828f3f1965330e339864d19de19d4102920523fd480e9018675040a0b0c66184a71a6e198c17086769987480c16186750cc2081432d8cc30cbe0fc469b8ddf1f9619dc7c582e10252481a661d203059a2b6c161867510b61984102865b187e41b46618ddf1f1604a433b8e931d31480e90184a70cc612c432d867522fe19cc3269081199319cc32684a70cc6198433a8205199202548ff82e10ced3326339864d0cea42148ff8c3f1a2e3e840908f8908ca11c46ec50818cbe08141fc845b07ea3b046e78dab0cb20a147fe86771f4619ac01c8e2b0482400c7cf8f510306023c0499080a2ff480c258865f0cc219d4102865b22fe0b2c3268c3f1a763dfc7fe90850cd6025471351898cc60b8410291851bea462479b50839c92370a8bfcadb240645fc33a84a70cc608148f29083012a133c1208cc91ffa37c2664c67505c219da841c6610cb632fc4d484a7123a23cc258888b0cbe198c8158c791c7a1edc7218cb909661f7c6608db310fe3b7c4768d2f1ae621347fc8f1b234e219443d8cd111d235746b88c6510b63c1c78c88e51e263c3463189a1137233146538c5b1f4e2af433a89db0cda081453d8aed12a63d944ce89b513aa3be433b8e5b1ab246841708cb7050a30fc7d0812108ca236c2248f0f21063c446598cc9156a2acc802903d16320a4c7478e250cb202b47cf50859bbe42128bfd203094e247447984b11116197c331902b18f2198471e87b70cb6390c65c84b30fbe33046d9887f1dbe23b46978d73109a3fe478d91a710ca21ec66888e91aba)) (q (ReplayFast.packedGroup 6 0x9fc6bd8d4b03e607f479e8e3718d7193433b8ebf055e0ab48908c3718d630ea71bd0ad0cb6427432e83d509ba38dc8734d7b8cea103c6a4865b203642ac09483310cd60cac7c4917b1a6e35ec83cd0ab1a6e196432686510cee3afc7be9183055e0c048908249031a3cb26a4d09d0cba196c1ea901b215604a432f8c310cda19d4198866b065619646a7917b18fe348c79e8d3b1a6e16642cf827f1af6193433b8ebf23060abc1568661224230ec8bb81271a92043483c4d7b8cb648143304e378c022f4c5df85331f5d2ec63048bd50c012fbe2b783751c9d406e32d909d0cba0f541fc901b0cbe02c432c832b17de44143364bef8cba19641a391d917de368a80dc3f90cb6427432e90ab2036196405780bb016243343368bb1081e0cc43358269187619dc71b8d7a9763406c32c80b1213a19741fc90cd0cda479432d8c87081d378e0948f7c97d3374c5f48f34a037196c84e865d07aa406c1a2832b21ae378c6e98be997d22ec25f7cdd31e6a2fbc5d8cbf917613ce632f914118f545f67868ed1123a46a48d350ab853e19d2821d0430cc5476632e83471e7936761988ebca0cb2f845f290e4a237446c83250b9884242e28c9c9a123253f06681803f1f0145c66ef840e979b07cc6b44b9f8cea09fc1728d909d5309a475450798c723afc33b918320f1377e1fb8ff29a37346c33650c5a13a19928e1cee7238542de2238660992742b430051558c2219127c4c32b005a196284ed09d1f1219d48aa8c930cbd463e7d09131231d3e2633a82051a6d45567fd91550c9e427433a82051b7a37c284ecffb22aa19d4330865b0c9e427433b4e9d87de3a7285fc10d217d45567fd86510cc219dc8aa86730cb60f7c33a90850cc605247c4829b192642dc32f4f898cee196c7fd86610ca219d484e82051a6d42162538d938972137284ec2e1213a48128aac6611ff6196c32891551b26197c842867307be19d47c48de9218a0a6c85b4c4d989a3732862c675040a34da842cffb0cb619d43308651210938e65be8e2aa27f03147104cefa20e11b26eacfa12262118a82acf191eca239482a4e49a07a44a285bc675040a19dc33182e1187e0a748988fa12342420c85b8e4908ce33dc7cc8dc1096637f406f8b251ba948067d091311987129c6eb51eba262119a817c7b70cb63c4c6ba88f51e32390c8178f06999f266c66789b523d5389e0d68e26a09314dc3004ffb9ff64124339864d198619d4102865b2402197c2588c93228233bc69b913f1cd23e3c71c91dd218a2d346ef8609173e3cd46db8bcd17aa3a6c75852019ff641243398cc30cea08141438c311a7a44c423184a72402198a7fdccc30cea0fc432f828707f23b1482482051ff645c46f85049998619d4102865b2092193433b8fc11b3a197c2588c931a6e377c17091f70cc6476404a90ab048e19ac1808c731d7d47665fa86609b3b19d461882871b3a468484e4fc18cee19d4661820507f20fc41fb865f1862010c143829b1f0237c48d08663094e3f0433050498cea330c102865b2092476425884b30cbe0a1c6f8917d012a3ce4686866aa2fb196c8428660990f0cac19886590cd600b464351d9a09219d4102865b19de367469b8d3b1bbe3ff48fb8240a09319d466182050cb60fe41f8865f1d8a010c1438f811be2412425384b30cc604d479b815f210a1982661c66d1986197c2588675040a324c69d90ad1cd20d3c1f891e723b219cc3268cef1ffa2d328ecccc30cea196c32f8c930962081469b8ddf0cee460c33683f11a7642b4734834b0cb20d3c8f391f723b202548be51d98cbe19d464982051a6e19dc8ec8660962736945898ce6998719d4661866d040a196c90184a7194619cc3268ff91fe2462460a86770ce619343318675040a46848ff8c3f01b6057c7d091311f1211946f4916a982b19cc326845b07ee0fbc60a8ddb1b9e372c7d182411b9a057c7455189994619cc32686751ff2081432d8d1723fd3fe690184a70cc619d41708676979321ec8d38864a2e3129c331867505c219da651d203094e198c81584b30fbe12c444586751986276c33682050cb62bb465191f722e23e8414e829f0536236c5e4864d099e2b6c4a986771cb632dc8d082e1157a42b406d80e51ff21194731916b23123d6c5968b3b164201d40328df51bfa0abc1248f591b9631dc7f686071b723b1c5a04c77825603fc63b812c9ff319dc1fb91c5196619dc6ac86631ff23ef4660891d14f61edc32d866111e6216c7218f1b207d2f2633a9171053a328c8fb9203094e198c661866d179219dc33a82051be2036c72286011ffa3fbc124815f1bfa3e246f48b28979319d41708676a2e319d490184a70cc6081461f82e10ced328e33a92030cda081432d84cb1945480e66192031ff7196c339864d19de19d410291ff1bbe37843358ffb22e22f246da8d3d2262119c7d88463178647a25e4c6590072038c7fe82411912077463791d7186d480e33a8cc3040a196c9018d9d187e377c5e4815d1f163f2c33052038cea330c10283f50cb2480c6f6918117923e8414f846723fa37c406d916b088e19828fec67505360fdc1758ea30cee3f0433050498cea48143304bc9a3ee330c33a866d040a30fc69d90ad17921934824867705c20c043308663048e057c5fa4ded807219d4102865b1a2e0f546ef8ded1c2a) (ReplayFast.packedGroup 6 0x30ac2f585ed06da0dac7c38eb1238e2e7486e4bd98cd62f64862865f0cea198c33083f907ea196433b80390d16196c04a8d570c9616046934d578cb208147f48213042e31bc6d491d71bba07746ab90f71f42327a5ecc66b218a197c33a83f907ea196401c8bd90cee349c675864b236208140ee86b103ae37747028c8a9a4f19d484d83f707de180469390ad0c8a081469e4bd987ea196401c83f91f4602545ec91b10ced2f662c0865aa36319648d88205230a31bc5ec509ba18a19d404a909a9fdb3adc32c509b840a426c7f68daf0ce5426e1f886610cc6372c84d866d0a7214dc335865b1ff619dc7058e1b1c0a322412283f90cbe3f2461f8db5060a39940728eb70cb2322e63791d69f93197c29c86611b96198c7d08121193e2d3401c83f50cb1382e12284471e8a3d0c70583051a6e3e84898918f193e3f2432f509b8cc2198c6e5844721361b8c1f8865f050e010c5a684af1b5e19cc69e901108cd426e3318661213636be6fa8dcb07e20fd432f86591b5e322c335509b8ce6373c7d0845b0c1e446484d5199a33219d2889cbdf222541468d490509c97392c33550eb8bda43aa696c0d71a59377e6ef840e9bc7378c3394d9f9b3e19d28f4c4a71d253f867f086729d4b3a9433a4d559aaa19d25f4c3ad17d1479e85691e696833e848604ea79d4e19d28a5cfa322953b1e84e8664a35732e48d5511397c6444a7f6cfa318ee19b48c6865a98ef08148684bc1983e2f026fac2051fdd2c866888da6983b0fdc82e8c1d211936ce71e8db29787118c5e184669677198433184470cb643c41ba8b7f1cd610345fb8e4ea223198433184471ee619cc7ec842904d644448464b2d8cda276c7eb9050a227444c7e1865ca3873bb48e14f5b86e20db47d74e8b87e23c72696cd0301b634b28ffc26904d6340a60ac2351c55462667d8e469ff337347f84ca39f46373a5e4cd5d1dea23d44718e3d1792334288ac0db1f3141ce8988464a2f306b48bc51c9998e472483951b9865646e47f952039b6e26a48158c79198a23ac6b68ee71f4e19ac9019139234e388478d87c700e21f12725c2911c962dd47154daf8cda0a1c6d750bda17a10428afc6771f2a3d74156915e9a8b2d746a2501d8cb20fec277901c99bf12bc83f4e539ca6337c73d9114a40736dc82591391e223c3c78c8f0710e621c406580bf1c41339e68b90d69a5734ac6a64e3799ea41728dac6751a76049c10491b49ac33c446b0907d1239381610981f30489380e32d909d1c052fd65fa87c6a02319d489891189d133a241a290109d1331fc1a28f4e9af738f442d911c974344c446d4fc38f8e40dc3e251a999723304426886310f63b5c81591a72352198a8ddcd711dde246c789902b237544e64cf8997137244e2828cd47197233044268863110232944758d2f19aa239c6ae8eed1daa33444718f131dde45f48284db7936e26d461a8996a2e745cc6f84c6b9ab219da5b0cb611f3145c66a58d051a6d37de1418df6a3b3197461c859721c93c06331891d20563c028d1cf111e16468a6f2c675054e07f46874e3183fa37f27ffcfff0cd944068808676a03719b40d6901aa29f19d41428f40a203427432e84b322013cce799914e9e533ca47ba51018cea19cc090864d2202198c170865b213a19741ea8d0f1e82352c8568c930c122f5426e8bd3175544066c9866097ab47745ea8608a1630cc4858511b970238aa687cd0f0ce942e685c911a9b3f08046cf4d938cb6427432e83d50956364a80dc66d040236ba6a4cabd19660a1481e51af8cd6078c6a78c3b0c9a33ec33b511d99723304665887f1dbe239c6ae8d71176e2134431887b19a2238c7898f0d1eca267463c88eb1a5e35cc76a8e7f1ada3b9c4d08eeb23263c547ab904b223a46ba836cf89213a12cc32e4de98cea37a479c906ca04b36247ae4dff9bfe40946fe50798cea0b8470b8d369f133e2483c83f10cbd41e632d909d0cba0f5483c8f8b1a92198c25c86609a9337a485586770cea196c84e865d07aa0b8469b8d490972198283cd0ab20f219dc8c18c310cda3e2480d865b213a19741ea812923ee44043318ea11c614406330864d21563afc6888f7d0cb6427432e83d51b460e741c991011ba63cd45f48e191bca4764627866b0cb209ac8b88c5918d544062068df2a0f342ac618866d0cb6427432e83d509ba37a46d190792202198a83cc4931c6319d433b82e11a923652897c661097237ea5fad04d0f893e2633a8f890cc2196c207832b0cb20cc4335917b213a19741ea90ab19da3e2c5fa86771bd23f2c331912f0cbe353c8188d491c62193467d8c3a9a93198c32e8d4b03fa3ce45a3810920863dea79cc1fd03e619dc6fe8c03186d44be32d909d0cba0f543308f8917ea198c7c58fcb1bd219dc207832b0cb20cc4335917b215644bc67d8f391a9e40c461d8e171c613ce679c8d0b1a6d44be32d909d0cba0f548974f898cb6103c198866b1f120c9c195917b2036427432e83d5215604a433a8d491c2e34ec69b90ad23ce41e46db86090c023f0c74d8bd51b2e3ac45d084389a93196c20783310cd619d480d90ab02520cac32c917b0cbe353c6a48d7b1b223a247c08e05171e07f463592050cc131ae8558c6a9af7427432e865b07aa406c85581290cbe30c43368da30cea103c198866b065619646a7832722f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2a0c7818cb3196e396a60ecbd9081d3d1684e865b1a3219cc70a8fa117b23d147a190cb081e445e33a832b0cee3a941818f4101c6445a70acbd90cc2198c22384650cea44c468c867317b2196c84e866502523d0c686866b219608146ca83030ced34663308663088e2f6433a8d190cb611b423284ad095e197c1028e150cb20cac2074d19a13a19d4102865b0cea19843318bd91a323e8460e8e0d2192399482d866d1f0a12bc30884471a7a43a469b90ad1f0e3f3479b80390cb237d46038c011c26372c29c8245060a19da6fac66117b234647d08663183a416c336865b1a7a111c3088e0d219242b47328e191cd6189c33b8df50c013f361d48fcc9c1b255448d88f31a3221cc706888b18f219845ec86751f42198c60e905b0cda3e1422f88db11d634bc6b98ed5095e1f7c6628ca71dce276c308860f10b62af471e8d471e3a21fc60885df16323b7c802909511ce29ec6da8d5d040a03946b88b4d176e3ff44d086351dd619dc72d8d5922ca32cc88f8f651e1a3c4c4718cd110f6218c4268cc10f6e472a7c2c6631f423074223846b040a198c2238d3d21d23dcc7c290c9175a039408f90629c1b3e84330866317b219d468c8c1d20b619b42568baf0872383433184ad088e11aa60ec65f095a2ebc7c74d198cc22f6433184471a32307432f84ad08d5416e82d8674983b19843318bd9183a34646448675088e43bc614864d0c9619dc73290c9040a33d480f8e4d0cda39047e78fa10c4e34dc8508305185e3fa4624866a9f9f19845ec8663088e1192614c6610cc630745ec8d19191230a433a4df58cea372c1028c771bea14e41228fa3060a3f3c6e74c29a1de3c746148429185e393430690e70cda081463b8df51a7a328a644d0ef191219646dc865a991300e433a8f1d082a30a42148c2f1912038c3048675088e192c6da82051f4236842348dcb095e2d32644c0391f0218246d08fe50c96372c102866b0cee322470d8b4d1c0a31bc8eb84af1fbd346660e86610cea2f6468c90110cda3d5402d8039016232c478e84150bbe30bc6248ff11b4219ac3258dcb040a19dc8eb8e1aa1df107c7454f558cb232c65ec8db90cb5346660e86610cc6197c20f8e8a983b19845ec86630c1e111c60e8d190cbe12b42364d19a022346433650118cea08348084d198c1e34642f1865919623d5402d8039016219ac0b990ef1e593076307844708c933be677846a9d573aac2354bd987e22f628c8c6610cc6111c8c88c1c9a2b34546e94d33908634cc4224ec1933a36da5ecc65b17b2197c8628ec11aae19841fb909b066219d404a84111b4231cc3318bad088e08148618cf9095e3dcc8748d0499f319d4102866107ea196401c909b1b52015c02e8677066237f467c8ddd048e314c6bf8fa323f63864859866ca18716ac8614d058cea119c7b98d051b29355e84d8bd90662198433a86730b06393c102841107ee198c223847908fe3684674845b21d23dca760cbd90662426c33086030c0230946ef4bd9a18a025432f86630cc219d43358bd90ce60fd432c803907f23b046ab86769d83198c84d865f0cea2f643398ec1213a198422383f707ea196401c83ef1d8a34a420686030c0236f46d38f6f040a36247e98f431a76347433b82b91f42404c64f8ba31b513b164d486630cbe19d4862866b17b219cc84e895511e6246c44586610cb6390c3db91ab1b663a146628ca71dce216c71e884d10c6220476f88ed1a5e35cc76a8fa707ee0fd432c8d4f20f621ec66888e91aba35c45db919300720fbc80283f91bbe3b147518d55041a42ec8088df11a3a3e8464f8de71e6e015c5b48c3703b60fd432c866b0cee3f748bc4d5598b219cc33a86591a9e00e44aa8adb15da2af433689db163219dc72d8d551b2232dc46d8cb311c63c4c7868f65133a26d477189b1132e3fd48348c3b18de461a762c65f0cea3b046de4bad89722eb2760d0c5012a19dc33186610cbe19d43358bd90ce60fd432c8ec100720fe47628d578cb2355c0f1868b23613b162d385ab1e693b0684e86630cb6197c33a90c50cd62f6433983f707ea19646a7803907de426c1fc840d1d823b1433b8e970c0e39148848ea31b2233f46da83f707de362420683f50cb200e43308663088e3e8464f8fbf1642428c60e8b7f185617ac2f6820d1f0e302479b4b219e863c8467f4fbf9a220ae47df51099b1219dc32c80390cc219d4339866322123e8414e913105e20bac64f8da900ae37f47ae8b211eb144266c4867701fa03ec32c86750ce619ac3318ea52212054488b8f951b9a0bbc7ee8dd11fb6076c8c44fdd80ae01746fe4fdb8cb200e48008dd1011208941118fdaa22f19640168039055a0abc7238c6f222e3f72884cf431642432a722c095218942a68008b39024d3a5e1fa80950cd619643318e970cc1364633a8673025244c46c88f430606432a74bc6750ce619dc8568d550072196c84e82050b4e16ac0f18e97215239147978c9f1e420ddc6d48f4318de0c148848d3f0316092a762c3f50cb200b41fc809503c646c433b4ec18cd6197c33a90c517b219cc1fa8659005a00e41fc86771d8202540f191b09d832f6433186610cbe19d4862866b0ce6426c76090ad0c0e0fdc1fa86591a9e0fe401c8f5119fa3b1432d8b7f012a43225bfc66d065e0c9c20686610cc6111c60e8b7f1ee2) (q (ReplayFast.packedGroup 6 0x3b7c4768cc51f7a3304426886310f633444748ef31de23b9c7d28abd15da19d456d8cb719663b8c58c905d20e6078c7a5518d812a43fa8d1ce15095e197276ccc791f7a330478d8cc71db221fc76f88ed1db6219443d8cd111d23bcc6b98ed5198a35b47738f071e32239477a8d71176e268477591932392468c6adcedb1e0e3c647878d5b165738f447a4d61988a469c7838f191e1e3582849cf352126374a684c14b01222faa5f7cbef0cb52fae5f58168a3d32ca46fe51eb9f4247aa87fcec71e85479668b8f34a3a70cc47374cef99de3dea5f5cbad1e8543b66a590ec975b05740ab8bad17d6197c8e984cf0c9a19cc33b867523ca43fc75f8f7d16ee198483691e908d6198c64b8e471d4d42d67d090b499e712cc67951d382ba057c0ab8bad17d6197c8e9909d0cba380c33a84b3226234247c48b2b231a373c7978f750c222ffc87a900b223219b28c6c65b231a15f48cd866c965705740af815717d6197c5d691d3213a197425986752262196c6848db91caa198c33092050cee2cac7a04d09975a055c0ae815f213a197425991d31f1219ca8e9d09d0cba12cc23584151c06427432e84b323a611bc3304fc1a3e63f027ddd121186e42fc61d4e098cb619ec7588e09082d2fae2588bad17d633cc5f58fa11f7617842f286730c9a34243304beba2823eea5cacea70ced3eee5d684b10cea3eec7d0913108c53eee7dd909d0cb93eee32d815d02be2eb42588675081e3eec20a8b950c9a055c5f591d3179e385c3268675096234ec69b80e91d362f546cb8c7aa1ff3e8485584629f772eb42078fbb0cd60cc432d4fbb82be2eb42588675081e19cc20a8b951f76118c7d090ff219a40d432d50cd8cea12c469d8d3701d231ec8668ebb0cda389c3288c7d17623a6c6cb4fbba0da19ca6c6cd8d0ce92eb65d683f10cbd43fe84e865c970b19dc33a82dd17092eb60ae8bad21fe3eec339864d2401466e84e865b1c0615c480552018cc6198425c8675232248047f8919a9f7719d4331909d1c0619747dd866b0cc2364c326906d1986480422390cb18623444336912f1a2a368c2069091a1223cd25d7c5eb0be241727ddc65b213a380c33a83311f763cd45fc857b201619b41438bbb2402198287fc67707ea19d487f80e501b60b845d783f902ae057c0ae8b2b22b234dc1fb83ef1fde19446de4fef850e19b47f790ad05c247846e68606a3c30a7417082b723c219849008b28a2b3196433a82870cda09fc85682e107f20bc48ac8f3916520fdc1f791af1fca31245f98dcd1c8e344408780170cc23e5c6f951af8cb219ac8d691aea2b319d417083f91efe456433591ad1b7a3ff470e51ad964646b287fc67505c22ebc5d683f902ae057c0ae8ea71be20a6c6a583f507ee0fbc1f890ff17e6340c7518fc722b6196a5f9cc57055a37343038efd17e543fe6a5820521fe19ac7598c7f22b6196a759c65905360b847c08d031d66078c8454eb3855a372c16482c5199a38ac5be8cfe975f19d41fc815702be19cc32683f507ee0fbc33b82e11656387c6e78ddb1b9a3fc4336918d0cb52cae170864d1efe036c0728c9317b219ac6e58e1d1646050c592cb2516552eb6259909d0cb9456633986751d4e3dfc723866b055a432a68cc65f0962411476650b59f4642d2763c1491c29333e1428c97237e315c61e8b1913a63be41428e47207a3fd46678cb2a0e73e848394e159c2a02547634bd98c9636f270ace150cbe2f6433590af0cb52f6632d86631c2a197c3308bd90cea34643398447095a395c7638e930252432c68891590cc2198c68c8e150cbe12b476386750ce62f647498129175a111c7358e57175e31ec677846d18fe198c32f84ad07023acc10290e920d5385668c867317b2198433184471c2a3e8432d909d0cca32fc3358f451d263aac0948f432196445c2074f45a13a199468c86731e8a31cc33a88f30cc6246c68c8e150f6e198432d8e43213a255442d8e3d095e12b4445845f11b646ac6d9884d10c6220465288eb1a5e35cc76a8cc5194e3b9c76f88e71aba35c45db89a11dd6464c78a87df1e2e33444718f131e1a3d947608fa120b6276c4ea8ef9183a0cac5b489c1171a19dc1028675157a3e8475286730cb236046a7803913521f7c82d89db15b62bb46d4805718de41dc83481db132e33ec4d88c3b13a2317c6028ef7188a31b48d38f071e323c3c7888c5d1dba39ec7408a831e06396c65b8cb31cfa471453f861519b244ec7414b8d8cea09fc5c68f4096d319d47d08b6904fe36d25b4c955123623cc33086631c8646ac6d986751a32216c71e884d10c62204652845f11b623ac6978d731daa12b44458edf11ce35746b88bb7198a329c77389a11dd608145b44f17a35621344318f1696d30cac22f88db095e12b433b8fa120b6276c4d486751a6e196401c8f3716d219cc6c08da900ae30dc834899b136a273c77b81db157a464c4e98ef91a9e1f7c44591ab15b62bb483b8cfb18da30ec62f8c05188a469c8e48f071e1a3c647b28f0f2082265c78891c513623b7472d86151dc630cc8048cb69b03082c6c050098fbe08146ac8da91d0201746378a83227641a473e900914fd410682d89db1d82273c77b919313a63be433a865900723c5456d8aed040a34dc6d48f37157a017402b8b69186e41048348c6d132e26c44e58c331d02) (ReplayFast.packedGroup 6 0x19dc33182e102a2056c639866b07f20fc41fa865f0cb246846a7827f01b6039459491ad053a451a8d6c677182a0b8461d8d37235a3ce2844d091081a12bc22391eb211232bc7a6501b8cda0a1c80d5089a14640e48448cb497ef0a1471e84af1dc630648e2907b050e19b4856838f072e0e741c984471c2a2bb41f88bf7168a255425c8e0322b646448488db50c0e103467e8533188d2fde5f883ad1a4a38648bb8bf71a292d161f8888b15da216c70a8b44995f111c25784b91c0613743269091219610346574db591160fe463f8f51175a255442d8b459236236c63c88eb20fa3ef43ee8cc11b6621fc76f88e71de635cc76a8e7f1ada316c426886310f633444718ef51ae22edc4d08eeb23263c541ce89db1ab2390c3db902f1e363c348d38f651e0e396c760899d1e32275477c8e4320fa1edc78d8fbd0fba33044ed866d123612bc771844711b623cc5a28f0f23223c447f8860719b61b8c53d4d7d9ab223cc46d84af0cb63a4c1f8888b1c7a390c3db91ab109a218c32f8ee3183241ec43d8cd111c63c4c6a38e8511d634bc440914f11ce357477691bb18ca111c8f58c3113b619b45768d7d0cb241f478d90c11b6a34ec73c8ea70fba246c8d3917d1e0e318c78c91931e1e3c547828ec1133a275477c8d07175a25547889153073a336c5a28a7b1fb23f1c8ab51539ed6436467e8fc6968b130426184af0cb63a4c1f8865f11e6236c71e8e430f6e46ac42688631116351c440914f11ce35748dd887b19a2238c78987dd22fa318c83e8f1b234e3c1c78c8f0f1e0a3b047888c6113a2276c74288eb1a5e3bb4632919313aa3be44ce8abd0cda3b8c2238cdb14f60f5c5a28327065e454c6598cb715b6184463390e499b72af460c88f3207e32cc65b8ed315b631a431a86110c56336c7f8914316322f02683c3f10cbe0fe42238d071ea640648648fd8a34305245f581290cc20b8475391a117123e8414d829d0cba327c5a38c37165230546814b478292309c5a38f38a31b2f745f08d2518e6137c339857922cd333e32d8d0106ea4762848d0911ba53b8e223846698870cac207514f9dbe3354445912310f52ed68f28bb51ba533c633a86772346391c6784b1ba062391a7f6cfed0cca2c6c0a48676979b2f3433a4b1b8cee19d41708de51636343c102865d229e310c6fe84af1651310e33a8b1b1a1e081432e8ea705c23b8472384af2061381e7868e071da1453e7f686751636343c170914f1d4e340c06d8e65045e3b8258dd1310ce92cbe1178cf69c0f222c256891c9bd737ac0a48e069fdb12cc7f64cf18cea0b847a04feda13a197282fcf331c8d2e0e4328e3d234d323627486151e3d420e88c866c982b468c33a8c152106198422391eaa107305433b82ad0cea0b8467f8b7d16ea468c3309083025232345f550838cee19d41708d3719ee3f7c32c822b045a0b6c6398e2a982b19dc33a82e12346198460a865d2106081469b50838cee0b8414e908323d5305633b8675182a2fac094866105c2468c5c1909d1cca417c7d091eb192a398c6e1865f00f2466282fcf411a6e01e47cc8dc301b6417c2354b83a34619dc33a8c1517d604a4330865b1d3e236c73f891d11e6329c1708b831086216c6a38e430f6e32e463989a90cd60ab467f8b7d131a0a445ba8abd16d62db48478cf715da40f472d8c570fba33044268863110232944758d2f1ae6316c7d28fed1f420b1c16591eb1baa33c464a8adb22d6370c1fc905d07ee196432f888b196e2cbc58d8e2b23523b7c6598dcb19a2239c4718d5d1e2635c47868c6518c6464c621866d13b63bf458c8ee30c09310e33581af18853b8e4cd89b51e2a398c33a8ee31362265c7b28955175a380c3288c7514f635646674fed8cee19d45f5865b18e619ac1708cf71a6e078c1168e2b1fd9305633b82ad0cea0b8467f8b7d16ea468c60a86770cea0b840948c7319ee32347d082c719e2196411a8e2a982b19d433b82ad05c233dc1198d170cee0ab433a82e119fe2df45ba8cf723460b6c6e38fa1053e37846fc8c150cb1468e33b91a30cc605241568b6d16d640f433a82e119fe2dd45be8b83108646345f58cf7191a0a7404a822f1bfa19746f88b29096e12cc32f80db1e99463633a86770cc60b840a4918d05963d0469b8cab0cbe081432e84b3191a399406d8bff96523ce2655c4b7040a19728c6c661157a19dc33181490cea0b8467b8aed1cb62b6c65b8cb3231a197c80ec4b70cba19dc17090f3053a420c8c7518d8f6e196c3308e43197231cc33588f310b604a446d86750cc60b840a4891d205635646cf81e3042e19b44ed8f4b053a37f4594918d1be2468411682310cba1f747158a7b096e12cc660901d1956222c4aa903ea31b1edc07080db1116384432e87dd09662554732911d046e29ea708d09d1c21468e33b91a3231a468470a518d895e19728d1c4ad0cbe19d45b68b6b0cee40f41568e5b18ae468c0a4848d05c2122481587c719fe2e0c8478b7516fa210c4c6918d095e19728c6cfbd095a222c63c865f0cea0a1c4ed866d215a129c4aa84af10b61f7c6a38cc110fe213476f886311da21ec66888e91de646340948c730cb61edc46d866111e619ac4d488e31c8635747898f1b1dda46ec8d38ed5176e3b448c9899b1eca26d45ff82cf012a31dc3034bff932e26c463c8d4710fe))) (q (q (ReplayFast.packedGroup 6 0x3ca4649866d050e2e52794ce03213a13248fa91f70ce52e568798673210a198c85a8b9499273e8c701909d1926137429b866b03c63ca2649cc9321e619ca649cfa319262f0c8a58eb71b9d2f0e701909d1c3e3f2c26e4eb7a34243cc16d8eb71b8e3e8414d8bc2a3eb193426e4bc3a18a34f481d8659175a42747018c9508ce37847af8bc30cd6406c6d1864d09ba428c247866323ea3b346e68fcb0cc143ce7d1917b1c063cd26a6cd3d1ed635346778c7f1a1604dc1fc8f809c43431469e83d518e9427625990c49fff19d41708f4097ff198c33b82e117fd2d8e5b186769d6f42ac16d51e79a7a1f72862c65d1a7b19d41028d3c978f0fbc5e351ab857219ca69ec6751a7a19cc8d590c49a7b34f485691e71d6e372c3004eb79a7a42b475b8c7f1ffe43148f3909d1c42025412090b521e619da8f3d1e718aa34f48568eb718fe44ac7348fff218a025433a8caf1a2218bc33b8ec721e639945c2913105d62c7c67f8b3d020204147d98fb523a232840cd91a4995f479c895865f07e234f4856860f18aa3adc63f8e691ffe431404a8675195e36a467490b919ae34d458f86771f460bac3318ec70482066c5c3916b231d2e1e5c380cf1f6633c28f3d12b23ce197a879c65f21e6399a85cc65f1b8a43cc33b512b8c9a38828f3ceb718fe34f4856867507e203ac8f38f8d19ae198c895867705c243cc59990b922d6463a895d0c51d8e19da7ffc64b1d6e31fc69e8fff1c42197c1f890ad19ae198c33a867705c234dc7d08665225643fc8d0910d0cb544ae69e8eb718fe3ffc04a86649c43199475b8d3d01ca02546d4c6651b5239927ffd0ad0cea39a41438ffe9cd3197c2588e68963b31e46628fbd1982332c43f8edf11da35b47738f1b198e218c43d8cd111d23bcc6b98ed51f4e3b648e48bc9233a3c346b88b1d1eca2edc710912a9d6f3adc69b86750cee0b8470a4f5f87ee3d7a6d4cec70ced3ade84e8665012a19d48988eb70cbe3e8469e83f1192a36a45a9918f1cc642743328caf05d619dc76384150cc2347c5a6864b08ea33a47618fa323092d367d086751bb211d48c74eb7a13a199469e867505d644c47d08caf0cb641d404a8eb71b963f945a6866b0cee3b1c70e8e6501b62ca464f86609d6f34f485686070cc2427433286751a7a32bc7d0865b20ea025433b8ec71cca03f407d80e305d62dcc8988eb72316316c7a3518b8cb219d47d1918b0b0609047d69185167e08743358c6f200246c4044802b162d316e33b8ec70cea3444870861f211e17bc690905d08c947768568fe523b934f633a8df11a7a198c1708676978f2f1c20a4d3d8cea34ec8988d3d1be2196c84e86651e6e0fdc1f883ef0cbe32bc04a8c5b1e423f8c6e58fb098b7199404a90ff0ced32be04a8cae9953197c2568ca90c1e11b28d5c095195d33c608281009e7330546814cafa13a468487f86769e6f375436c9072a03b031c7004e11882e11cc6e95147895a3a4a8fac65f215a3bf48fa8e00a34319dc09491a10cc6451c0a48e110cba40747d08c950cbe305479b501da03a46843318677195e19dc8d0866305c2052460a8d371d4e3ce414291a39a062ca280ec6772342198c17081490cc240748d1865f1e6e30fc6788f3901822ca279bc6770cc60b8414d829d0572340c5b1d1e919ed468633b91a1095a12bc32f865d040a02547638e15184e384417080e51a6e2d8c79b51a18cc204a422386770cb631cc33591eb08d6397c1fc83f50cbe19646a791a1235605241708c151c2234dc681865d1a963d4463f8d2322b639b28d5d1a118e626a43308e3d10b6351c32d8e430f6e46ac4268863110232948a788ed0252236c73f88f31a5e3bc44738d5d1dda316c33b844723d6397c445865f237631947d38e9f08d60fdc335900507ea196480d8d4f07f2396c70a865d1afa2fdc6d18d171c0639b48648d851f2645c475751a191e604a446d865b0cee198422391eb1cbe222c42d8e3d1c861edc8d5884d10c6197c23583f718e619ac1fa86591a9e41ec43d8cd111c63c4c61889db15da351c4408ca5229e23b469788e71aba3bb48dd8c651d3e401480d8ee31ab2396c5d691a11f56255455e891b1c2a34ec5db8f0d0cba1f7485691931eca41f4760899d1e3627548d38ef91e0e3c647878f11168a29ec81f8cda968b385432e81290cb6198422391eb1cbe197c639866b186211ac1fb83f50cb2353c83d8e9f200a406c71e859d16893eae094865b0cee19842238e5f0cbe31cc3358c3113b623cc71e885b1a8e390c3db91ab109a218c4408ca5229e23b469788db11ce3574776888b237631945d68955176e464c23583f707ea19646a7907b10f633444718f132342246c7868f651d82275477c89a91cfe3bc462d8fa71d3e401472d8e150cba35f4856899d0fba3b8c3368aed1ab2352c0fe8fab14f62d161eb8b451b453eae479885b0cc238f4721907d1e36469c7838f191e1e3c448d5884d10c621ec66888e31e263c347b28abd088e35ec66dccdb19663f5c7d58ed2a34305440ad8c730cd60fd432c8d4f07f219dc8d0827f01b603948d64e5fa1e6397a8a3c1510cee19843319147227a197c80e8caf8cbe0b847538d37215a342c733513da28e19dc33182e102a2056c8d080db17fe34da8a3d1470cee198c17081510cc20a6c6ea9073203a468c89e916aa28f) (ReplayFast.packedGroup 6 0xdd46928fb722ba31fc32c8f252132391c33b81491a1e0b84732822f1dc1379633186750cee05246f282e11d4e413488a50efa20e117c8a0865f1f4230c43368da30c6618446ea91770cc14506307845f220e11847d0867720f2450433190c521de1982862cf8f087230c4885866c963b193433251e7a3ce2c726b0d1e71ac24312848d091218937ae6f590c49db3479c76c4d5ba3ce356a69ecd3d19dd46368c690c49af743148f38d7a9707479c5c14ccf9a7a333a8e4d1e723913d6e7ad90c497eb2fd48624cdf99be431259dcb3b21892f268f38bc8a407479c9014b2da18a479c5965037a06e4312832cd3d20c941e683c90c4a0a343148f3905097d32fa48625043a08643128bed0c523ce45f28d4d0c523ce46a28eccd3d23b1447686291e722393f0e7e190c4a05f479c817503fa3ce40fa8d3d1e7234d331e8f38cc69983479c6604cada3ce32b28a8d1512189327e64f90c4a1e343c48624b5b96b643127dbcd3d1f6d3ebe7d790c49d9334f47644d239a4643125dccbb9218943d669e90f4a2bb34f48ae50eba1d643128b4d1692189439669e90e4a1b734f486d507da0fa4312826d04d2189405e69e9016a047408c8624d6fa3ce35ba76dd1e71db53bfe8f38efe9ad7479c6b54c95992a43125d5cd3d17553a3674690c49d233a448624e5d9cba43126a1cd43218938ce71990c49b4734f46d14d539a7a354a8b0c343218942de19f90c49ef734f47bd4d259a4a43127b5cd3d1ed542ae2cc90c4a2170d3c8624cf38b3a43126cdcc95218940ee1a390c49d0f0d148624c9199224312902c3d321893dfe1e890c49e531b2c862500d875e43126f8c4af218947d61eb90c4971f12dc86250d5872a431270bc39f218947c61cb90c4975b0e3c8624d19872243126eac39d21893e461c990c49a831b448624f3d9a7a3cf279dcd3d1e75394e77c8e5298eb3cbc63a8e6aa127424c32d5083a18a352c2ce90829f8b431463f834f1ea13fb67f68662a2e743145ee8be11a9634948b951239f963d3266bd0c50cbe179c1a78cd699a73344669888b22463c1a597c2ed165d47768ee86749e4b3c947e2846aa3bb431425983d523ba3f2c67651dda3ba0fc432f51dda18a477425983d509ba35047c886609a8343142598d411f96197c6ea91dd0ce6183c8a08d18a3bb431425983d519da3f2c26e865f07e247745d6846323e219825d6d0c509663e228eed0c509660f546768fcb0cbe0fc47c4846aa1e743141fc8f4f1a4634ea63acfa31f4234443148ebe9f97380c69e909d1f9631d433991a121e6478c8ee8bad1a763d046188d4b0cda457432c8d3d218a352c70b8f3d1c0243545c791f29f9742747e58e0323e931d670186610cee34f484e8fa1226247745d68dd507f231d27e5c4c91f9619b46f8909d1baa30c27e5d1dd0cc23f2c8068d3d218a427479491dd098e3fc433084b90cc63f2c8518bad22ba19647bf92051c020d3c79e4f7f96e23d02902c0c1211e2ddc6814df1a3ba2eb484e83f907e23d3c32d90c5098e348c6f892050cc1477632d90c523ba42741ea84dd1efe12e43304c819a7a43146d1839d19013dfe862909d23ba0f5426e8677050e19b47f88bd3215a18045d8866305c23dfc74386609eff34f461f8d4b17553a1e84e91dd09ba3a1c7bf866b1f4244c481d4e879a7a43148ee8f7f0cd63ca4143866d1fe242b47438601176242741348e470cb60f5426e8da321462f4c5df8bab17d20c9c7588d9b07363bec9028660a3bb196c69e90c523ba1344143866d213a368c5f490c50c9a19cc143866d23ba167c2cc8d4b1e5219dc87984d109924274198866b04d2391c679840d22163e8485591eb192242dc64b510b9a7a19cc8d08ebf187e442c8b08303192d33ce8628673234233cc75f8c3f22160c0c85b8c96a3bb4314326867321e64684143827f215a47743358d1b0cb23adc1fc91f319e6478a75bd0c5050e4774335864d0ce613443368285175a427475b8c7f069e3d4479c8663216e34f4862865b1f120cc423390911b453ce633b81491e713ade69e84d1213a3cf28eecd3d0c9a19cc2688f29050e19b413f8bad213a09a472391dd1d6e330c59b915b0cb52cde8628c7f069e2cda661cd3d218a3ca432686732342427413f82870cda134413491dd1d6e19648798677175a368c79e8c7f069e3d448ff8663216e47ac75f8d87055e19848908cc3211245a275bcd3d050e457433651dd9a7a47cc8ae86589e533ca484e91dd0ce641b48d08eb71efa3e846ea91eb07f2196c33b8bad213a0ab43308e211a42391a8eec64d1c06477484e8eb70576440414291f5214641c433186611f9637a460a91a2a203477475b82bb1c06427426e8f411f9619828eed1dd0c9a380c84e91010cc2196c8968659016213746c99205214619dc331903117d637946ec91311c8e37fc7994dd99be23d041178fa11cea3762896ce031a7a431432d8bad213a0cac8968dd30ae215f487e8e551d114776330864d1e52380c84e91dd0cd6137484290a31f9640ec69e86770cc63e843078e1f187e361c8568285050e439c7fe8d4b03fa19b48ae86591c5631345c08b5d1a062ca461b4c4d989a337281dd0c51f96428c84e8dd92076409c6ed84710cb211a480d83f71ff147763268e03213a4774649864d205a373a649ce1f1f961372794c6611c06)) (q (ReplayFast.packedGroup 6 0x37c47d391051f423b8c3304bfd97d604c46cf4c2383c619ac6b4866518e647dc68b8c230cc62fac0a486769847078c3358d690cca45ec639865b23ee481468b914d0cee37c420784111f3a46443308607088e377c29a90231a5542be0f1866b215e196a7d3cfa70cc637c40f1866b1ad2199463991f71f4645ec7278c310cda103c8a685371ec20fbc1fb84111e4e308c5fe8f2b09be30f45e28e9118563e0a7d3c1e30cd635a43328c7323ee345c7ce86769b730fd46dc4eeb9dd63e9c61a899e9ce73b0473950a5a26e31a25e5cc051ac1415e82b8660a1a7434c5e54c8d9a4a3f5c58c8c39191a30f272bd07f1ebe40126b4ce0323ed2d8633182e716c235a258ace3d0cc1470e223910708d93b5e73f8ed719aa239c7798ef119a2238c77a91c2a3d719d43318677187e3ffc5ff80c11c8d2c7614e8b1d23d53d467a780c11ea1366e5ff8c3e9d17356433b506da0da19cc32691dd0cb52e2e1948410966b2cd45c54cd39dae334a61fc2e1187d3b966308ee49cd31984734865f0bca17847454e699cd2366c7d0865f221619b433b909d162a0fc472f8f8f0cc20fc432d91dd0c9a19cc33a8e03213a3a4c72b90a50829339631a91b69b372c546cd865e9caf198c84e867705c23a8460a8e571b1d2c5683686730c9a477432d4ee5939630cc7728a811e0632cc65b8b1519ca35647304bcf98ae41728dbd1dd0cb5395e331829b1cae46dc8b54e3996ea38e27a7d1f31c8e3d3a601c677042e300a58ece632085441e883845f163a2f3c7dd86730c1e11847d091b38cea43b469d90ad236610545e28608a36719d487691b321893eee88391f708be2f3c32d8fbb221619b471f8c01220e2c7467684611f4219d45dd90ed215a0a0c13e8d950c0218246e58e871bc6183c8224e879d0e1964885866d18fe2ddc61d80af081e474c858866b02d600b45b38d449f773004883845f08c219d479e8e79215a31ea71fcc01220e117c2308e3f1e7a19d473c90ad18f538fe5e7910b0cda441c22f8b1d19da04a460084611f422eec71f81d91d7e183c85690450c1138fe33a8bcf221619b47d0910708be2c746768bbb21da365413e82831d0e196463f81291c7e19ac857865a9c7f19b471f81e3035a05ac16d8b6704d23eea5b3c66d03ee2d9a600d10708be3e846008f7b1b46352c88c866c9803441c22f8bcf18023cf4885866d1f4230c2600cbcf163a117c8838ced02521164600867517e219847e58e7901d23d34851865b1c3231d25e7cb1d08be441c22c8fa10cbe2f3c3368da32246196c8ee8675175639e45f88c0117d242b413f8bbf02520cbc8fb8d191d7e478c68886612286386463a8bb12146408c6968f4c9a33441c22f8bcf0cda368c5d5865f163a19d473c84590c1e34625dfc65f179e19b45d59107163a19d422f8da308b219cc30786731cf234665f4865b064e0cbc6008bf10cc2319c8bb8e191a4a18a47b68d191cd6344c5df85eb21cd2eae8838bcf0cda448c33a845f1b462eac8d081150ce619843088c6721ca40dc3318c131b820b8433b4c13a20e117c33a91231756468433986110cc2319c8728663029219da5d5cbcf0cda11845d585df18263c743304bab979e19b4883845f1e7a458485b8da3163a11845d58f2f177a3e247f88e0917a210527c4c5330c012eae883845f179e19b458e865b08b211843008ff10a6610542078bd107022eac63a5123a20e117c58e8cec979f197c7d08c30977f2efc5e7867a963b117c58e91230cca3e2433951238cea2c74339812908be441c2308fa10cee448c32f8f7d055a0abc6c68f3d1cf242b463d4d8d98fe442c743866d0cb2363416e82df224246d461d90bf1c7e30da8dac659224202ec1418177236a3dda7becb1d0ce604a47d08ebf220e47da891c677163a19cc09491071f42448c7be91f71d7d3df67be845908be118473c8d3d1f423d0416e8d3b16be441c6918f3d163a19cc09482ad055e19847c88bbb0cd93e466ea8f9122ba45847208659016242a461d8c551a9e19ac20a8c491e3a17ac81151239efa2c7433986770252117c8838fa1050e19b46d18f911baa448c7cd8d951a96348c8ae865901623d2415682af1c8e460c8544f49a20e2c7433981291f4247dc75f4f9b8cee2c7433991071f420c0c8fb8ebea2473df4883845f050e19b46d18dd51f222c743398677025211847d0912301ca038c7cd82df1e92391c64c82af1d6a42a632c91212152458c3354c99a196458c3354f498ce63e848fb91e29f370a1c336827f050a19dc33981291b2a352c8ae8f9b18760ab467f8b751e913e6e32c81292246038c0728f9b024e42a459c866b19323f542074f9b9b2a04a45f58677045e33dc1578d8722413df622f91071f42198c7be8f9b1ef6352c68786769efb2c74339910723ee3df283cc6630cee05241708ea7182a2c6a7bed10717be2f843318b1d0ce604a47d08f7d23c641e432f8b9f22c619ac13591ff1876041c8b686769a8b351489050799f42441c22f90790ced3e6e58e845f220e3e848a086769a5b198c094865b06560cc46dd86590cd6353c6968c3b020e049c7cd805f209945063318673025241e40a48d0f05c23a9c32f91232062391c06d91e31f322d248264b1d88be441c22c8fa10c2218cc33a8b1d2282197c7e58c310cda368c87786631bca196c797866106d6) (ReplayFast.packedGroup 6 0x2edc8c989d31df247247688f191eca3c3c4ce8f30a2d306b48cf4c23888e308c8b451478cc212b41f891c3228d3f2e7e58e6899af441c46d4d998cee19d48988d9919ae342c6874d998cea36648988c310cda276c851885b157a441c32d907514f61edc836895522623fb43308e3d1c86351c8d486771cb632e46ac8c3f198232944268cd51e7b218c44050d1986234ec33690ad21a21802851d0a3045e345c6cc820122623fb433b8f3d0cc605241708ee12062391c7a04f3d8cda196c6a58f3d22c2368c883866121c619cc8e184471d1a320487a8bad064e15f48b391751b9e147428d90eb0c0d428e330865b1c861edc65c8cc11b662af46cc86730402276c33681fd1a962b64836895522623fb4883885b20ea38f453d91a9109a19dc72d88631ab2220466a90a3188636ec6528d8b02920b8408a8f41215a039406d814322da385c8e18e8d1ed6368c1f78ba9216e3dfc6d2866b164638746fe90251b593296330865b1c861edc65c8cc11b66216c71e884d10c6220465288ed198a23cc6978ef11dce2b648838663123641f48e184471d1a35cc78d83f107de401476a91a711163bac66988e91aba35c45db917520aa32cc5768cb6a2eb19cc330905d1a26377c30f91751fc141566078b191c46447c7839054a1472554330865b1c861edc65c8cc11b66216c71e884d10c6220465291a919aa23b466288f31a5e3bc47738fed220e3994851814915da198c48d8cb720fa470c2238e8d1ae63c6c1f883ef1c6e33d48028e231daa469c4458b1919663c1c7758cd31e3223a44728d5d168536663308fed226204a46cc845707ee45ec836867721e62fac7ce902923223454882866c9a2b198c7f88d152072320c2ef86070a6634ac29d90229a2b34443178ebea1e73fb489881291b3245ec68b865b21e642b4143866d1a2a344475f8c670c5e187c31890e7176241748f28f2f1a0217b4193836d1a4a3ebc79e4d159a2e3fb46cc90f3050e19b4856865b2262115c68a837506da0dc41b58d251e7a42dc8b08bd30c0e14cc7d78e3b1bf6130483c4bd3975e2f4a6d2c3311b4a3122879c65b1a2e3fb489881291b320fd433b845707f245ec8798ebf1a220abc68a837506d643846d18d251e7a32ec7489140997731fc32c9131220e313c65d866b1a7607cc8908c37164a049a870d1050cd92f4e6928f3d216e45847d78e3b17a637ea6d2c4111bbe3b262f58e3aa1e736641fa86591a2e0fc48988fed21e6055432d867707ee45ec8838c671bc219ac80d8d4f1b463b248298da521c215f469d8e91045e2ffc33180c122bd4386797864508fa438417091909b4b345c6f0866b0cb618e483c8d3b202a3a446a5823b045e3c7c7ca8173057a3692764cda31fe218e483c8d3b1d923a446a58f1f0a3a146c3034d998cc2196c8838fed08da343433591c30cb6310c32c8663025244c46dd8e63024e353c6cc8ca901b6340c69d8ea903e64482654d16d0ced3666094906d1b3219da7f6cdf11fd9310e1fa8c4299af197c1f886631be2470c330517b9ad2197c1f886751a1619dc8bd8c270cc6335c3368ca922622eea654c6770cea35a4685917b184e198c330865f07e245a28bdc6611ad2197c1f8917b1816303c78e517b9ad2197c1f88b8f215a31ec885866d0cee19d4330917b0cc6363c7d09131192945ee6b4865f07e245ec33984471951342e32f8b8f0402342c3368dc58bce37126b4c65b1f4645ec6b48c2512aa2d2c83e8fbd1982216c66586611c7a21344318881194a453c4768df9220e236c73f88e71de63bc47738df11fbe111c33b8fa11b0e19cc308860f1e42276c85a8abd1ab22bb456c8e4319be395c72f8e5b1fce222c65b8a7b1966323433589a903ae07743db8c372352312c8938cd11ade238c78c8ef51aea3bb47778ed5176e3bac85e8f651e1a3c2c48d902b1ab532367218d69184a255483e8fbd1982216c6658e3d109a218c4408ca5229e23b473f88e71de63bc47738d59066210446ef84051632388c43d8cd111c63bd47768ed51dd623cc3db9050a17b3b0488f91391fae2c644c7898d187213cc61e4fe78ce6192c29c8fe69bf319847d1917b1ad230944aa8b4b20fa3ef4660885b199619d433b90b51e42276c56c8aed1cb632dc6fc91311b0e42f4335865b03ba31043db8f1b198e218c4408ca5229e23b466286731b72075c61b91271db6334c4748ef31de23b9c6258dcf0c9629ec7a38abd1ab237c471e8fe10c42470c74683f107de4014711888b191a32cc6b588e51dea3bfc7768eef1daa2edc775911f1eca3c3448d814905c230fc1158e74a17b45ec7d18f470cc2196c19890bc9bf3327c3304f21969619d46188fa12262327c33050b58cee2d2c6f886751ad23e8c8bd86730cda0a1c61882011b3e3e8489890b51e4237e432c8db10cd6323c6488bea997b31fc65e4d2b8cc2111c6f88d2b21192d2e33b8d690cea198c8bd8c2516963e845e6814905c23a9c61f82391692399406d8b2916aa30da5a5c6630cea3e8c7a386771a2240841708cf7045608cc6138c3f1cca036c5a58b62984b39a47e586749ad3196c332917b0ce619348ee4c23a20e11b28bdd17b0822103c6118d69184a307c82e4d69984642b40f1866b1ad21994857865f1cee19648bd840f07f23af42088c7323ee345c7d18f2b0cda00fc7c08bfd0cc6)))) (q (q (ReplayFast.packedGroup 6 0x22048a788e71aba3bb476a8eeb1ab23e848c191071be23f7c2238c531ad230c44ed866d14f6184430790d11a9607f46e48e29234e305c4e18b191a263c746b3905d1aa63dd430f8bf91ed9359e28b85190c0137268938ecf186e31446e48d671872180469483ef1766431c7b64c53a13a3f2c83e8fbd198237c463d865f16262fac33a8d691f4230c44ed866d14f6222c3078cd71cfe441c6298dd521563f5c6858e8b0cc223cc87284471b6638f4742884d11d634bc7788ee721da458485b8dcb1ece11ac83f8abd200a19dc72d90d11fe236148b281fd1b1232cc42d88631102453c4738d5d1dda3b547758c17234e38a48938dfd186e3d747ca8dc905c23ae46888ead209e333c86c84c31eda2e4c7914f67a13a372c66b8c7b111641f47de8cc10cc236cc74288eb11e6197c33a8b1317d638f44268fa1186219b485590e51d16342c7eb89db14f6183c7b38b410cee396c1429165157a41248e2907b19663ff433589a910fe38748938e291706469c42d8ed69b9742745898c7b0cbe2fac33a8fa1186219b447986611d16342c83e8fbd1982276c53d888b0c1e335c3138dcb0c8e2d0433b8e5b1a2642341429165092a2af48e2907b1966246c42d8415207e41747508e289b9747747e5909d0c4e43b466b8c7b111641f47de8cc10cc236cc74288eb1cfe23cc6978ef11dce197c33a8b1317d638f442684471f4230c43368d0b0cb242ac8728e8b1fae37546f88d6913b629ec3079107157a41fc72b86771cb636148b28e65196603f407d885b10c622048a788e71aba3bb476a8eeb182e469c7148ecf1e1200540089145048e090c6e58be30c0e42b42ef8efd0a32387c6a68d131bbe3da426184c11ec62e445eb8fae97c742745898c7b0cbe3e84618866d0cc237c483e8e3d0c22222c55e91071cae396c8b28cb310b63ef4660884d10c62f8c5f38d4ea1db31ec32f8fa1186219b48558dd51be23daa63dd1471f962e3c33a8fa10cc60fc433b8ea702920b846c790ad1a6e19b48858c7b01d247745c78e6d21d93dd6589861f1ee93d4656c8b1315b547ce7e58d9911b5407680e91f31ea1449689291bc97d719cc5f585810cb52fae5f5866d0a7219cc3258dcf207242b430050399f4246825f5c6730c962fac6e78fa118612fae2c0865a999f0fbc77e8600a0df0fe41fa83f120dd46868a891a0a27f02f489f51a18cee41d48d08674a0eb37c47538662a343196c8fa866b234219cc2c08f2f1d4e198c83a8611199e19828d0cfcb162646848658d110cc22fac7e5865b23ea05246b190390cc60dd41b58df11846476420685771e692fae7e591dd23422fac11e8d3aa13b47744aa4fcb8cca477633091dd0cea3f2c84e84b91c063e2a750cc0518ae391a8eece030cc6477484e86771d4239a433a82e11b3e19b43268da30ce6300c58e8d371ffe47ac0fe8bff050a3b84156904304563d2c59a8cfea3bb477432d51bd8cc6247481591bca06f119c7bd90371b8530ce4ce8ec113aa3be46ac8c61139630cc6db89d11dee3a0453e8c6d15023c0c8a48ce29a9f37c47488da2a2df45bc33a4b2da3522cb28dbceed1da93cf66658e8511d634bc77988f511ce38f476f884d1e79375e6f88dd69fdb11947f6846c9f0f2e3c1f8846c9a8335047c34ead8c023ab43014b138cb62c4c32f8675236e19946a78fa105760a7c14e829b0cee324479c8c9f0cc13ce633b86631e720b845b151999f42119479b8e632331353e33a91b70cca4684589865f186219b48db86651a9e19ac2c18de1066214dc8f28e4f1efe48148a68f611e4e103c5cd8c1b1d7a1044795904f183e17f45e88bc5187a19dc6f78c2b1f3a39747198f829a9f353c62186589a9f2c4c8db86651a9e18dc32f86611b3219dc6488c9f182a198a6a7c6751626197c6a78d011a2e45346cc90f11b361982878c6751f962fac315860f0c223f2c33086771ac640e47ce83751c32344c331864721e13406589865f0cea353c0f18d011b32455413482db055a19da680cb130cbe19d46a78d990cc2366e33a8b130cbe327c33186771e7232446cd4c15982a47aa8aac62b0c6a45543078f35065e3cbc589865f0cea30c4336866118ce34041b691771a4a343c80b86631a0633945e9845b082a3fc47648f1c97a71984193846b17a63fc2672ce6322da19da589cb1319ca0fc468b86350c1e3e845c791b299cb2c4c8838b8f07e233943318e930cc1339633a8b1319ca19948d08f9d0ced2c4e5898665236f19348db4b139b3232528cfc1dd233d35466a886649f833f0432f4f8d98be301476c4f298cbe3e3c7948f8c96e33ac42074f4f8cbe391c335901d1e9e30ec01b8e0102e22dc405e8b1296d72dac724501d8cbe09fc80e50e59be22f7c5f18d1721c92fae5f5866497cf196c8fa8a7b1efe481446d8be317ce34942fe85ff174a103c20a8327183e2f4487590df1c1e40347af8e9518792e962ff85fd0cb62f8c5f38d25175e2e9419390eb20ba17cc86f8b999f5e383a5d2cbaf22263ef4660885b19963a1447588810cb636e43db89db1fae2f8c5f38d251d16104460f8bd120ba43ac5d28b99172e100c7e88e4f1d9e23d42c18edb13523b5a595cf13165640ba687cbdf17c637c48724d0b97c62f9c6928dd51be240ec7b551c990b64722798c29f0ce53b467838edf11ce357477691bb1daa) (q (ReplayFast.packedGroup 6 0x325432f82870aee29ec42d90ad0cda303458a8abd1116313c5768ba11c561edc48e86630cee396c6ac8cb711e6403c721866096fb3cc47d08b7d0cc6327c3304b7d9e623e845be8dd70cc12df67988fa1192a197c17582870cda2df47284e2b9e623e8474e866096fb2f847d08bdf17ba2d6c3358cc11e62325432f91731e3e13ac32c90d3189e19dc88891651dc233fc1488b7d0cee4444335917b16c638ac5ab80c5036600ac8a24e519ca2444433b4e519e623e8464a865f16e60bac8b982870cda391c78f84eb1a06434c5dc8c4f1ca22ce433b8b6323563d347ce80e5202a3de2606cfa1181a302c82e8e2e9c731964335901b2216222c8ee903b23ce44443db865b1cda0b848158d5923e6352c10081fd03e608e4117823b047a276c6208e3914f6407463f8f4f15da380485682851c8e2af46028f3b21b63e64699904d238a0fdc30a8e2e9a67216c65c8f3d1a662134665887f1dbe239c6228bc9236e47247749193234e3c1c4d4866b123a2ca47868c3711e63d948348d611d82394c6308c5d13aa3b4c4e88ef9214938e65bb8e3906252dde5bb911a9de719641708d9f0cda442c8ee903b23ce44443db865b018a3bcc11c822f04763d3c8438e4b16ee0c4a7a7c0c122220b847238ea71e9e3d72779d1dd11e63bcc89f8e3d0cc13bce7218660a27f0b846cf89db135240ec33591e7227e24748f9902b0cda442c4458c7911d6216c6a3887f1dbe239c77991c1133e26e48d48cd111c63bd48ca899b136a275477c8cb9109a218c73f8d6d1f4a3c545998d03018240f46138abd15da356453d91bd1eca265c9018b6b136235244e189c113a23b4c634913718ba35848ce9127200606640d5919e9e6f366463d8c910cea103c8cc8fed1e6e2d3c1768e63178e325c8b58dc101ae03648198f5d042e37f45a8865b164e326a819d0331b1130fe33182e11ffe30fc7ae80db03fa47a289ac7b72239442e6cc86612306398c5c783f12386442c2f3913522da19da807d00f200a44746594f57933a26a48c98f151eae44cc85e4f519ea230ca84ed09d165946668cc8fca9f1b42747c64b6b9ea22daa772cf511dc93b4684e8ed0a3bb47746a84d999b323f2a810d0211f95358684e8d609db3427476c518da31a3f2a6bdd09d1af5480e84e9202a0a342748284f01a13a3c0288ed09d223944a67a89128a07f427481f4f65a13a3d92656d09d1959443e8878fcaa2db45b47e54bb9a3ba2ee2843d0871f9532de7a88cb69e2342747884e6da3ba39b27ced1dd1f3944460a48fca983303f47e54da381f63f2a83ac15b1f95479e04d8fcaa07702447e54c8f991e3f2a648cc911f9539968ee8e649e9b47747a64f43a3ba3d0a729d09d133626d44cb89b113a239fc6538fa510b63cf478c91c11e1e464c89c8f1113aa317472950c198f632528b7d16f1875310e7d08f31192934262b886211e8d403e807902b0cbd30c68ee8f51213a3f2c32f8c410cc641f448d885b1e86345c7a680fd01f61edc55e8c310cda2bb46848d5923e6222c62190c11a763d046a5823905fe436c5598e5b207632dc65991e710e621c46cc90751b46125c248846708d631ec60c911098873f2c8ee909d1ea247cc32f885b20fa3ef466587b718823c6c66388631102453c473888b1e7a470473f8e8511d635b47758f4d01fa03ec7a18abd1862276c3368aed1a123564856828501b621c48e48bc918863c34774912723ce3d948c98d5b1e2a3c4461989c31382141c8f882ff156647528f8c66d1a2e37c46d191f1175a34dc6a5822f21b6145c3038f5d20a617dc1fb8b709a7334e433a4b139626373a7a3cb131e8d4596156867299af0abc3394b9984d619ca660c2690ce538d671a8fca9dcf0a743394bdb853619ca85ece8b2179407680e865e987f30fc33a4c239be2308a8e1d1c31d253b4e7698f5117b53bc684e8ef11dcd35b684e8d6d1dcd357e84e8d5f1dcd329e84e8ca71dcd32e665c8cc09f7b3ef466051b7a13a46da8e0d09d23813ba684e8ee8a32b42748ca4dc58cbe2e3c8858dc49a433f2c8398f371cc634848df4b8b88062e2a616c3ef20ba3bf43038baf185a2e628c1cb8f07e211aa63dc66118f6197c33a8b13157a460c3318fa11862276c336888b0c22183c66b86771cb635647538c3f22ca0a140fe91c517ea32cc479909d10b62c4c5f58e3d1f7a330442688631cfe2474331902b18f223ac6b68ee71a8e21fc76f88e71de635cc76a8eeb14f635746b88bb7207e38a48de8f65223e2c645fd8ea120b1460e8c1866097974274445865f0cea335c7d08ea720562f2c7235097a13a425a8c1cb13220e37c48c18e5b22ca2af472b8cb318f6189c629865b23ba42747e58cd7111641f47de8cc11b663a144758e7f0cbe19d45898beb220e18446f88fa1186219b4633885b1e7a3bc47738e3d109a218c440914f11ce23cc6ae8eed1daa3bac8dd8bb70cee35647ef8659088e276c53d860f1c32450c6b18e6b080a344c7328e23163203f407d887b223e305c6688f65234e238c7148f13180a3b3c7848f0d002a004448d91451d4e0b8482f51838cee2af43088b1318f6197c7d08c310cda319c6f891071cae396c4799165230632ca633cd1718ce353a8c1d09d19ae31ec445907d1f7a33046d98e8511d639fc32f867516262fac42d8f3d1de23b9c71e884d10c6) (ReplayFast.packedGroup 6 0x356446d8fbd1cb61edc78d885b15da2e0c65b4b739b3237843308c2307e2197c143866d07ee37c483f8b73215a3bc453d91f5210614e468791cf0c0e2ebc7978f5a9de336643308de1193e1edc6118df120fe0fdc8028fdf1c86356446d88f320fa3ef433083f10cbe0a1478d828713b619b4576885b170632dc72d4b8387e2222c6d983f70cbe41ec43f8edf11ce357471e884d170621ec66888e31e263ba48be8f65133a3a144758e7f1a5e3bc48db8eeb23263c5455e8cb3207e4144867891b16322f3c5e54f2f8be617b461e503fa38a41ec81f8cb29eb7436c7ad8f2e9bc319dc3318b731bc2197c8858d8f0cd937866f086631b1244441708abd10b624745b990ad050e0a1481580e901b62f64336888b14f647cc6ac8d9918f645ac23283ef07ee2bb469b9005162a396c61f81fd188232dc8298cb3189223cc89a4de19b12198c5b98d8f0cda442c32f82e11a6e477468b8de11b7238e26c4c66322220b845b98d8919ae459469b8d8f0cda37141428d0316522d840fe8c369b133624331911105c22dcc85691071a6e363c6a5866d1b8a0a146c3917b03fa3d2c87d91dd1cda08bc1898b751c8e340c5988c971df62ca47e28c371e76314486a904d18e238e41fa8ce717da3fb287dc663222242b483a80db0c0e2ca429c90fa9b13198c88882e116e6362467b8d371b1e38c411791dc9c63198c3368dc522220b8467b80db165238c2883d17b1d7d36268b28cd70cc644441708d89220e2c6c331911105c242b432f8dc507e23e1c3368df71e513626331911105c242b46c48f5d0cbe37145c791830cda3e3c6fbd16b01a237da7aec66322220b845b982851a6e340c5948b6103fa30da6c4c66322220b845b983f107de0fdc32f8d89050a34dc7238d031eba3bec5948b6503fa30da5b9cfa105e22dcc1758c950cbe34247738f310cee32447f28ba10cc633fc8d58cd722ca3d347238d0323323bec59483f7186e414c5b28f5c99ff324467f908f20a6325c1fb846497433cc47d08c9f0cc13f966848f311f423f9464f86609fcb42b45768e5b196e2af455a8cb31fca2e843024b7d8cc223cc71e8b7c97432e8464a888b0cbe198c8158c4f1a123b9c5fa8fbd10b6332c43f8edf11ce31e44758e7f1e7a3bc448e91c11dd63cc47d0867719220a1c4ed866d05d61edc7688a7b23ea33cc2d38f2f0cc223cc71e8e431c320dd46ae8f1b1fae40dc8ca91c9234e381c8c98f011eca39ca768cd091e623e8433b8c910f6e3b9c6278c6b17423254445865f0cc640ac5fa8fbd10b6332c43f8edf11ce31e44758e7f1e7a3bc448e91c11dd62bb472d8cb7050e276c33682eb1da2415c78d8ed9198e47245e490971632449c6fe8ee11c8e19848dc8f8ca24f34247988fa10cee32443318c950cbe313c1758b29224e036c1fa832b23ba39b45da90729fcb325432f8663205624746848ee7050e19b44458ba11fca14e453d8c6b0f6e19844798c411af5342633b86611f42325432f8b1315da396c65b8c4f1a123f0c62f8d5914f62af44458ba11c7a390c84e8ab319662474331885b1f7a3cf48e0902b199621fc76f88e7109a218c43d8cd111c63bd48ca91931cfe31e44758d6d1dd61edc5958f1b1e1a469c7b2899d209623cc780509d9c8638f47d08c950cbe2c4c178909d1a223d1c7d185830cd6400c4d48aed1cb632dc6278d091f86317c3318deb050e356453d885b123a2af44ed888b16e62e841838b7b048e391c81d91e70f6e23cc6568d2107ea301284ecaed1cb632dc5d08c951116197c62f86632056216c6278d091f863ef4665887f1dbe239c48e8e7f18f223ac6b68f3d23823bac6f582870cda35647d08b1314f62af44ed82eb16e633dc3308e3d1c862134431887b19a2238c77a87b716563c6c84e8c39189637f4153844b08ca0fd41fb91c519663e3484b8e4716322f3a589c5810c962c4a684cfa11a12198262fcfa10cc244c464f4ed19f7a3254445865f1742310478d909d9996331c43188811e7a39fc74288eb1de24704775828713b619b47eb866111e638f484e91a71da2317c6a44c959f4244c464a50d7980a35825bed1a71e01313e62782eb1f422df42be90d717be198c7a38d1120422d8c06d865f226232525efcfa117be197c256913119092f7e83e8fbd21ae2df42be8c4f17be2f745f08aed174239fc1758b731f4242b41439173177203a460c8da301b6039433689db157a3c7c4458bd910b621c45ad8c0d09d63d1c53d8ccb1e7a31e43358b151a2221fc475884d0cee396c76f8ef110c647146ac8cb711ce21ec6598cd111c63bd48db8eeb228e33dc67f821d043637f4829919d16462c943038e29028614548e4891b1386425a8a3ca7b17421edc8a350d796fa15f457682eb16e62e847d090ad21ae3bcc1439173177219b455e8f1f181a434c2758f47162641ec688864b0cee396c53d91c51ab232dc65990150f6e451a80ac677189e39947368cf7202a436c65e8dfca28f451c4458be11f422f7c5ee8b5b189e408448d866111e6390c6bd4ef3a28e197a86bcb7d0afa313c17582f11f42198c7a38b131a2240847a68e650cee33dc68b901521ae37843358ef30cbe371464a866d0226046408e8d791b822c9c5b2864b22d13bce33b866305d6192c5b180bd1de52df67988fa116fa327c3304b7d96e62df42bd8f311f42))) (q (q (ReplayFast.packedGroup 5 0x24748f9866310b638f46a3902b10fe3b7c4738d5d232a266c4da8e7f194e3a144758d2f23823bac6358bf522723ef48928f649b33366463d91310cc6430432f8b1314f6323c445885b1bc22af47a385710afa19dc72d8aed17123a9c69c8cb7169e080433689db1f8632cc55a8ab30bea17bc6dc905d1e6e38e27e1c6771ab2236c331902b1f863ef4665887f1dbe239c48e8e7f18f223ac6b68f3d23823bac74e8c391fae19844798e3d1aba21348ca8863223e46f47b24e9d8cee356446d86632056332c43f8edf11ce247473f8c7911d635b479e91c11dd619844798e3d1d3a112c6ae884d1fda465443183f7237a3d947ab4f47a262198c860865f191e19ac63d8de11e8e344481086771d4e34e41708b4f165e33dc5b18dfd1cca035c06c8db9164a2c8c6e04c8fa262198c860865f18f6160c1988f471a22408433b8c8f22f60b8420784111d7a0fdc6668c211b9a367c61e90a70c0d44c68988d9918f6327c3305131a26241f47de8de123e639fc8e18e350cc223cc3db885b1be2390c6d98e93193e111c71e8fdf1e3646841fc83f107ee39e45a0884d0cb2469c53d865f1116218c6698f3d1102453c4718d5f11ce3bd478991b71dd245f477591931eca3c5466f90db1a1e41947bd8fc722c62eb4848866b064e2e9c80d8c9d15da3d045dd907b19fa04dc4ed8f071236350478c84c11e1e19dc8038f111ea1337e8e1885b20fa3ef48f98e351be2198474983f111163cf46d98e3d109a218c440914f11ce390c3db8f1b234e334c4718ef5236e23cc7898ee92326197c8be8f651d8227544ce8e7f1abe3bac78a8de12262468453d8fdf0cb20fdc1fc8cdf17de19ac80d900515da2eec4ed8ef9193a2af4711907b18ae3c1c78c8f0f181e273c77b8ee51e22358448d8c0522dd303e6078f7f0cc2270c4e08ff70a0e465c2608eb11fe5465e3308405088e465a711cabd14f647cc7118c3d18b22c644e78ef722523b9486b8c3a993b2e6464e4bef9efe345c8e18e350cc2378464f8e791be23a4c1fb917b22620cc45f7918d09823fcc6668b8b1776303c616866ca31b0fc432f8b411cf219842238df11a760804336918d16763a442528f6b01923f1a8e1d1c31a2e3d0c8988de122f63afc7a083030ced470e33b8d990cc2327c8e18de1226239e46878df120ca46848b18a7b2195470e256866107e2470a898d1311f42327c33050cb8cd6432c4d48de11a7607f47a08b5f1ffe0c0c66b8c31186d35066a08f729bc3378433b5197a32e3dc26f0cd991bc237c483f907d0cc2327c7218c231fbe0fc41fb865f200a0a1c142866d13b62dcc5f08be51a9e47d453d88f30cc2) (ReplayFast.packedGroup 4 0x3b7c3304fffa262198c6f08fff0ced46866f091310cc636648d091f51e623e8462b91dd0cee3244170919904623b828eecf311f4219dc64882e123ba34e41178ee098af47d462b8e2d0cda44c433183ef1dfa2db46cc8de123422f6c7988fa10a7219dc64882e122ca423c30351f59bc244c4716866d23ea198c8d08d991e622f6c6818cf31dce3e8433b8c9105c23e646a18cd716c533ce6798f3b1f8e41cc731916d0ced38b66cc8e6f0cd638b40d682012262198c6f08c871e6a34ec5ed8d1707f20fd4837865920ea00fc6988cc116ee371a68bcd991cde19ac6f082011c5a06b468b8d3b1aba41ca643c2011b3239bc3358e2d2262198c6f0832b190e19646608b991d963f0279ace6f0cd606b41008d991c5a090468b8de11e6a169c2d28d3b1c220fd432c904f1b6138468398e110cc1345e68b91f50481357670886609cdf198489886631bc239bc6ae8fa1221d39be898891d0cc6216c1988e6f111645448f987b71c8632e479e91c10cbe40ac71e8d4710fe46a466a88e719a2238c77a9195232639fc63c88eb1ada3bac42688631bbe367468683f7200a2af453d88f3237a3d94760899d13aa3e7468b909322263a2c78d8b7d15da318482589d10cee32cc67082e11da6367c8e68c689f3b44c43318f9d0ced35767ff86769dbf)) (q (ReplayFast.packedGroup 2 0x36666cc8c42a3432af48d091f314f6222c8988663205639bc3db8d9910b624747ff8ee717b62bb462086771cb6356465b9111162a471465988f32239444633b91a12262198c7378fff15da396c65b91111b322f6c7738abd0cd629ec716866d111626a41fb85e3181a41cc73188f3192e46fc81e8ff51966) (ReplayFast.packedGroup 1 0x65b0cea37848d0865f1b32197c8858bbb0cd946866f091a1221619b46cc82011a75))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x5002010000000000012102000010000100010002000000001040010001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x5002010000000000012102000010000100010002000000001040010001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x5002010000000000012102000010000100010002000000001040010001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 40, 54, 60, 97, 112, 128, 148, 169, 176, 181, 184, 232, 241, 252, 254] 0x5002010000000000012102000010000100010002000000001040010001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 20 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 27 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j14.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 74 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 9) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 9 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 88 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 116 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 51) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 51 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 127 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 62 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j15.mp hpred)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (leaf 0x1c619c31823) (leaf 0xbbd70238))) (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x16a2644a893) (leaf 0x113e2043e)))) (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1ee35c69897)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x7f07e)) (.fork (leaf 0x1da2b45588d) (leaf 0x14c69128a))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d63346588b)) (.fork (leaf 0xe21b42682d) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x2023e46c879)) (.fork (leaf 0x1ba2744a81d) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x400708de1b836050060)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21a432829) (leaf 0xc8589310))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x14226444819) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1ec3583b) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x1322540c815)) (.fork (leaf 0x1762d4598a3) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1e2384688cd)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc51883) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15626c4788b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x119882)) (leaf 0x17e2ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x2023045c841)) (.fork (leaf 0xde19c31847) (leaf 0x11e80c))) (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1e23b468871)) (.fork (leaf 0x16e27c4c897) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1c23644c859)) (.fork (leaf 0x1f21e434859) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xce12423807) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfe1c43782f) (leaf 0xd8daa352))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1161fb)) (.fork (leaf 0x1822844e899) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1ea394718a5)) (.fork (leaf 0x12e23c44887) (leaf 0x131832))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x2023e4608b9)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xcf597242))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0x1151df)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ea2d459895) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1ba354698c5)) (.fork (leaf 0x1ea1f43a835) (leaf 0x12789e))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x42004)) (.fork (leaf 0x15a2ac5182b) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1d638c658ab)) (.fork (leaf 0x15e27c4780f) (leaf 0x10de14426))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb65652c8)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 96 [92, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(prev h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(bitC h 60 1 4 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(bitC h 46 1 4 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea19431825) (leaf 0x11d88a))) (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e23bc74871)) (.fork (leaf 0x1aa2644a885) (leaf 0x11662526c)))) (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1f23846c8d5)) (.fork (leaf 0xf21dc3a869) (leaf 0xeadce252))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x2a04c02803)) (.fork (leaf 0x15a2944682d) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x19a32c4684d)) (.fork (leaf 0xfe1c43786b) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1ce38c51863)) (.fork (leaf 0x14621441803) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xb215429815) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1ee2e45b897) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a424829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x13a26c4981b) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c237c6b8cf)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12d82a))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x16a2cc1a833)) (.fork (leaf 0x1141b3) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1b635469853)) (.fork (leaf 0xfa1e43a855) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15a29442825) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1f63b4758e3)) (.fork (leaf 0x15a2744888d) (leaf 0x10be10266))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11a804)) (leaf 0x1f62ec5983b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 29 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [25, 26, 89, 90] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x400608be1782e050040)) (.fork (leaf 0xe21a433829) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x16e25c43817) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xda1341680d)) (.fork (leaf 0x1822c456891) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1de37c6788f)) (.fork (leaf 0xe21bc36851) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1c629c528a3) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1de39c718a7)) (.fork (leaf 0x13224444885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x2023c4708d1)) (leaf 0x1f23045c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x360680c918c31044048)) (.fork (leaf 0xfa1b43582d) (leaf 0xd259d244))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x2023e47a8b9)) (.fork (leaf 0x13a26c4a81d) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1c23746c8d1)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1ce38c33863)) (.fork (leaf 0x1ea2e45a835) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1b235c698c7)) (.fork (leaf 0xf21dc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xc3)) (.fork (leaf 0x3543a85d0ae1562884502a) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23b45686d)) (.fork (leaf 0x1a625c49883) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xb8d6a2d2)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 56 [55, 54, 40] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 90 [92, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 85 [87, 81, 93, 69, 117, 21] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 2 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1822fc5c8a1)) (.fork (leaf 0xd219431845) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a2644a885) (leaf 0x114e22442)))) (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x1c23646b899)) (.fork (leaf 0x101177) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1468dc))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1da334658c5)) (.fork (leaf 0xda1942682d) (leaf 0xd55a3344))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ce39471863)) (.fork (leaf 0x12622c42883) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x1722dc4c897)) (.fork (leaf 0x1722dc598a7) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d21e438869) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x108133) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2744d893) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ba3546689d)) (.fork (leaf 0x102a03) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xba13425845) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762dc598a3) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1c234464851)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x16a2b452885) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1f23a464869)) (.fork (leaf 0x19a23445885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xb1d5c2b6)) (leaf 0x1762cc5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 96 [95, 92, 80] (by decide))⟩,⟨(up h 50 [49, 52, 34] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 91 [92, 89, 83] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(bitC h 24 0 3 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x20230450841)) (.fork (leaf 0xce18c23827) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1e23a468871)) (.fork (leaf 0x16e25c49817) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xb214424845) (leaf 0x1322240c809)) (.fork (leaf 0x1de2bc5588f) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x19e32c6388f)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd9dac356))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x2023fc5f87f)) (.fork (leaf 0x1c22844e821) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1d239c718c7)) (.fork (leaf 0x14e25c47887) (leaf 0x105603404))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1c2364688c9)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xfa1c43686b) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1f23dc74879)) (.fork (leaf 0x1422744d895) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1c237c6e8a1)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12e82c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1aa34c62895)) (.fork (leaf 0xfe1e43b867) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x5b036)) (.fork (leaf 0x1d62b45588b) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1da3ac5686d)) (.fork (leaf 0x1a626c4a893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x10215d) (leaf 0xb7567236)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 96 [80, 128, 32] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(prev h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 62] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 112 [111, 110, 80] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 2 1 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822e4588a1)) (.fork (leaf 0xee1a433863) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1e23b4748d1)) (.fork (leaf 0x13a25442815) (leaf 0x11862926c)))) (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c236464899)) (.fork (leaf 0x1f21e43b859) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x107145) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1ba3346288d)) (.fork (leaf 0xfe1c437867) (leaf 0xd7da834e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xea15429815) (leaf 0x1f23d45c8b5)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1ae32463887)) (.fork (leaf 0xda1ac3184b) (leaf 0xcd593242))) (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x1b62744d81b) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xa213424845)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1b634c49853)) (.fork (leaf 0xf21d42a835) (leaf 0xe05b9370))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19a2b446885) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xb45612c0)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [92, 88, 80] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [90, 92, 122, 124] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 90] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 1 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x1aa334648c5)) (.fork (leaf 0xf21c434865) (leaf 0xc6585308))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13225c4a819) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1f636c6989b)) (.fork (leaf 0xfa1ec3585b) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x19e23c2780f)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1e2384688cf)) (.fork (leaf 0x1e21c437851) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1c62cc538a3) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19222442809) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xb215424819) (leaf 0x2023e4788e9)) (leaf 0x1f22e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x19e3346584b)) (.fork (leaf 0xe21b43282d) (leaf 0x123816))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1f23d46c879)) (.fork (leaf 0x1422744a81d) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1c2364688a1)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x13a25446885)) (.fork (leaf 0x1ea2d44a835) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc33857) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xca13424845) (leaf 0x73)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x1a62cc49883) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x11c808)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 56 [55, 40, 120] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 112 [108, 104, 80] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 90 [74, 122, 26] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x118a2f)) (.fork (leaf 0xda1a432863) (leaf 0xbc571238))) (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x114a27)) (.fork (leaf 0x16a2744a893) (leaf 0x114621440)))) (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c23646b8c9)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x129822))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1da2b45582d) (leaf 0x14d69328a))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1b43284d) (leaf 0xd4da2342))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1f23645c879)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x400708de1b836068060)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x1422744c895)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1ca32462885)) (.fork (leaf 0xf21c434849) (leaf 0x120890))) (.fork (.fork (leaf 0x101133) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1b226444819) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23746a89d)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xba1442684b) (leaf 0x13225c0c817)) (.fork (leaf 0x1762d459833) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12681c))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15a29451885) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x1f23c4748c9)) (.fork (leaf 0x13a23445885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(conC h 11 (by decide))⟩,⟨(up h 50 [49, 52, 54] (by decide)),(inc h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 86] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(bitC h 24 0 0 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1822c450841)) (.fork (leaf 0xee19c31847) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x760dc1a833) (leaf 0x2023c474871)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1f236464859)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1de1fc3786b) (leaf 0xd95ab354))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0x2023fc7d87f)) (.fork (leaf 0x1c23045089d) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12e23c43883) (leaf 0x104e02262))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x2023fc608bf)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1d232462849)) (.fork (leaf 0xd618c2582b) (leaf 0x122894))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3343684f09c1362484501a) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ea2d459835) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ba35469895)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x10b13f) (leaf 0x5602c)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x11b806)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 120 [116, 128, 56] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 100 [98, 116, 36] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 77 [78, 79, 73, 69, 109, 13] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1822fc50841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xbed7623a))) (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23bc58871)) (.fork (leaf 0x16a2744a885) (leaf 0x11762726c)))) (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1f21e43b875) (leaf 0x12a824))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x3205404805)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1a23344684d)) (.fork (leaf 0xe21bc3582f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3105209411822042804) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2dc59837) (leaf 0x15787e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce33c648c7)) (.fork (leaf 0xde1b435863) (leaf 0x121892))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c237c6b89f)) (.fork (leaf 0xfa1ec3685d) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1722d4598a5) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1b635c69853)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023fc788c1)) (.fork (leaf 0x16e29c51827) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1da3ac718ab)) (.fork (leaf 0x19a27446885) (leaf 0x10c611420))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xb3d60234)) (leaf 0x1f62ec5583b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 80, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 4 2 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21a433829) (leaf 0xc4d82302))) (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422644b895) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0xfe1f43d83b) (leaf 0xf15db256))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1c2344678cd)) (.fork (leaf 0xe21bc34851) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1c62cc528a3) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19226444885) (leaf 0x1328b4))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1c237c6e8db)) (leaf 0x1822e45a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1b633c668cb)) (.fork (leaf 0xfa1c436865) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1f23d4748b9)) (.fork (leaf 0x1ba2744d81d) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x2023846e8d1)) (.fork (leaf 0x1fe1fc3b86f) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xe214424811) (leaf 0xf21d434865)) (.fork (leaf 0x16a2944a835) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21dc2b837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x6604c)) (.fork (leaf 0x1622b4558a5) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1da3945686d)) (.fork (leaf 0x1a626c49883) (leaf 0x13583a))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb9d6c2d6)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 54 [56, 50, 62] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 63 [59, 55, 127] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 90 [82, 74, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 2 6 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1822fc5c841)) (.fork (leaf 0xea1b432863) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1aa2744c895) (leaf 0x115623444)))) (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1f23646b899)) (.fork (leaf 0x108177) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1da2c45688d) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1ba3346588d)) (.fork (leaf 0x1da1f43684d) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1ca38c51863)) (.fork (leaf 0x14624c42883) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x1c236450899)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1ca33462885)) (.fork (leaf 0x1d21c434849) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13a26c4988b) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1fe3846f8db)) (.fork (leaf 0x104a07) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1c628c31823)) (.fork (leaf 0x1762dc59833) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1e238468851)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdedb636a))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x16a2b452825) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1181e9)) (.fork (leaf 0x19a2b44688b) (leaf 0x133836))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xb2d5e2ba)) (leaf 0x1f62ec5989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 96 [95, 92, 32] (by decide))⟩,⟨(up h 50 [49, 54, 58] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(up h 54 [62, 38, 118] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(bitC h 51 1 5 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x400608be1702c050040)) (.fork (leaf 0xf21c434867) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x760d419823) (leaf 0x2023c458871)) (.fork (leaf 0x16e27c4b817) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1ba36c6989b)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x19216428849) (leaf 0x11e22c0780b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1de33c6588f)) (.fork (leaf 0x10a16f) (leaf 0x12589a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1c230450891) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19222443885) (leaf 0x106605262))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1c2374688cd)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0xe21b43582d) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1f23dc6c879)) (.fork (leaf 0x13a26c4a88d) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1c237c6c8a1)) (.fork (leaf 0xfe1ec3785f) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xe214427849) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1ea2e45a895) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xfe1e43b837) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x60040)) (.fork (leaf 0x1762ac5182b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1a62cc4a893) (leaf 0x110619268))) (.fork (.fork (leaf 0x10c15d) (leaf 0xb8569236)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(bitC h 54 0 4 (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [72, 96, 112] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 112 [111, 108, 80] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x1822e458841)) (.fork (leaf 0xd219c31827) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1e23b474871)) (.fork (leaf 0x1aa2d44a885) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1f23846c899)) (.fork (leaf 0x1f21e43a869) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1de1c437867) (leaf 0xd85a9350))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x1822844f89d) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1da394718a5)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x1ce32463887)) (.fork (leaf 0xf61bc35863) (leaf 0xce595242))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x2023e47b8f5)) (.fork (leaf 0x17626c4981b) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fe3846f85f)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xe21a428849)) (.fork (leaf 0x16a2cc52895) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3646a8d3)) (.fork (leaf 0xfa1d432835) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b4558a3) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x19a2b44e88d) (leaf 0x10d613424))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb55632c4)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 96 [92, 88, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(prev h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 99 [100, 115, 67] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x19a32462885)) (.fork (leaf 0xe21a432829) (leaf 0xc758730c))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1422644a819) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1c23746d8cd)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2d459893) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e21c436869) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe37c5f87f)) (.fork (leaf 0x1c62cc558a3) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13623c4688b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xf216424819) (leaf 0x2023fc7c8f7)) (leaf 0x17e2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1b63346588b)) (.fork (leaf 0xfa1c43682d) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ba2744a88d) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x400708de1b034050060)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x107151) (leaf 0x19a31446885)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe75c7250))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x7c078)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x13a2644a893) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xbad6e238)) (leaf 0x1fe2fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 56 [54, 52, 120] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 127 [111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 54 [56, 62, 22] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 3 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1171bf)) (.fork (leaf 0x1c61ac31823) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xda0b41280d) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a25449885) (leaf 0x11462126a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xee19c2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2702e03c04005006)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14ce9228a))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1d63346584b)) (.fork (leaf 0x1da1c43682d) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x2023e45c879)) (.fork (leaf 0x1ba2744681d) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12f82e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1da3345688d)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1aa32462885)) (.fork (leaf 0xd219424829) (leaf 0x120810))) (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1b22844c819) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1f61fc3d83b) (leaf 0xf3de03be))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13a2540e815)) (.fork (leaf 0x1762d459893) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x16a2b4528a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1962ac4788b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0xb0559232)) (leaf 0x17e2ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 30 1 5 (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 22 [18, 6, 54] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 54 [56, 22, 118] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 124 [128, 92, 60] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 69 [71, 85, 101] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 0 1 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x202304588a1)) (.fork (leaf 0xde19c31827) (leaf 0x11e88c))) (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1e23b458871)) (.fork (leaf 0x16e2644b887) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1f236464899)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x6a0940a805)) (.fork (leaf 0x17e2c45788f) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1de1fc3886f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x1c22844e899) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x18e23c44887) (leaf 0x1318b2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2344648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x122814))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x2023e47b879)) (.fork (leaf 0x3343685d09e1362484501a) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x116a2b)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe21b42884d)) (.fork (leaf 0x16a2cc4a835) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0xea1942a835) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x4e01c)) (.fork (leaf 0x1762b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12223c46889) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(up h 96 [88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 100 [98, 104, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 124 [123, 128, 60] (by decide))⟩,⟨(low h 77 [79, 73, 69, 93, 109, 13] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(up h 90 [89, 74, 26] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1822fc58841)) (.fork (leaf 0xca18c22825) (leaf 0xbe57523a))) (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e23bc68871)) (.fork (leaf 0x1aa2d44c895) (leaf 0x116e2626c)))) (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1c23646a899)) (.fork (leaf 0xf21dc3a859) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1da374688cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x14227c4d88f) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1d638c51863)) (.fork (leaf 0x18a2944a885) (leaf 0x130830))) (.fork (.fork (leaf 0xba15429845) (leaf 0x2023c4608b1)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x188f0a612)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21e434829) (leaf 0x121812))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1762744d88b) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1fe3846f8d7)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1161b3) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1aa34c49853)) (.fork (leaf 0xfa1e43a835) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc788e1)) (.fork (leaf 0x1ca2d452885) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac718cb)) (.fork (leaf 0x15a27446885) (leaf 0x10c611266))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x11a884)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 32] (by decide))⟩,⟨(up h 50 [49, 34, 18] (by decide)),(inc h 4 1 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(prev h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(bitC h 24 1 4 (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x400608be1782e058040)) (.fork (leaf 0xf21a433849) (leaf 0xc4581300))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1f43d85b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12223c0880f)) (.fork (leaf 0x1e2304588ad) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1e21c43786d) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x1c62ac528a3) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x19224444885) (leaf 0x132834))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x2023e4708d9)) (leaf 0x1f22e45b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xda1ac2682d) (leaf 0xd259d338))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x2023e47a879)) (.fork (leaf 0x1ba2744d88d) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1c23746c8a1)) (.fork (leaf 0xfe1dc3783f) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x1d638c35863)) (.fork (leaf 0x1ea2d452895) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1ee3646b8d3)) (.fork (leaf 0xf21dc33837) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x64048)) (.fork (leaf 0x1131ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1da394668ad)) (.fork (leaf 0x1a62cc4b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xb956b2d4)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 56 [55, 54, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 112 [110, 108, 80] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 90 [82, 74, 122] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(filled h 35 (by decide))⟩,⟨(bitC h 20 1 3 (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 2 5 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x2023045f8b9)) (.fork (leaf 0xd219431825) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1e23bc76871)) (.fork (leaf 0x16a2744c895) (leaf 0x11562326a)))) (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23646b8c9)) (.fork (leaf 0x104177) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xca13422805) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1622b45282d) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x1da374668cb)) (.fork (leaf 0xfa1b42682d) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1d639471863)) (.fork (leaf 0x11621441803) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1822e450899)) (.fork (leaf 0x1722dc59837) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1aa33462885)) (.fork (leaf 0xe21a424829) (leaf 0xca58d240))) (.fork (.fork (leaf 0x10b133) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17627c4e89b) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ba3344e85d)) (.fork (leaf 0x10317b) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1422741081d)) (.fork (leaf 0x1762dc59893) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e238468891)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x3d03e0780e91cc39054068)) (.fork (leaf 0x15a2744688b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xb255d2b8)) (leaf 0x1f62ec598ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 96 [95, 92, 128] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 91 [92, 89, 27] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(bitC h 24 0 5 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(low h 116 [115, 114, 120, 124, 84, 52] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x400608bc1702c050040)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1e23a458871)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xefdd8256))) (.fork (.fork (leaf 0xd216424845) (leaf 0xd212414809)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1be33c6588f)) (.fork (leaf 0x108a0f) (leaf 0x12581a))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1c230450899) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1d239c718a7)) (.fork (leaf 0x13222443885) (leaf 0x105e04262))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21b43584d) (leaf 0xd159b244))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1422744d88d) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1b634c2d853)) (.fork (leaf 0x1722d452835) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x1ea35469895)) (.fork (leaf 0xfe1e43b857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x5d03a)) (.fork (leaf 0x1d62b45582b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1a625449883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x10815d) (leaf 0xb7d68236)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 90 [92, 82, 26] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x2023045c8b1)) (.fork (leaf 0xd219c31847) (leaf 0xc057923a))) (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1aa2d44e895) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c236464859)) (.fork (leaf 0xf21d434859) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x109145) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da3746688d)) (.fork (leaf 0xe21bc3384f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1da394718c5)) (.fork (leaf 0x3105208c11021441004) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1822fc5c8b7)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1ae32463847)) (.fork (leaf 0xda1ac3182b) (leaf 0xcdd94242))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1181f7)) (.fork (leaf 0x17627c4d81b) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3846f89f)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x19231c24847)) (.fork (leaf 0x1722d459835) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1ba3646a8d3)) (.fork (leaf 0xfa1d432855) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x2023e4788c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x15a2344280d) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xb4d622c2)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 90 [89, 92, 26] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 1 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ca334648c5)) (.fork (leaf 0xe21a432849) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1b22844c895) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xfa1ec3583b) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x3205c0a813)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1c2344668c9)) (.fork (leaf 0xe21b434851) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1c629c51883) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1e23a4738c9)) (.fork (leaf 0x11e23445883) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2023fc788ef)) (leaf 0x1f23045c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfa1c43684d) (leaf 0x123896))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1f23d45c879)) (.fork (leaf 0x1422744681d) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x104151) (leaf 0x15a29446885)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf3)) (.fork (leaf 0x1622b45582d) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x11c888)) (leaf 0x17e2ec5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1822fc5c8b1)) (.fork (leaf 0xea1a432863) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1e23bc768e9)) (.fork (leaf 0x16a25449885) (leaf 0x114e2226a)))) (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x2ec3d83c0770e41982b036) (leaf 0x1298a2))) (.fork (.fork (leaf 0xca15426845) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1622b45288d) (leaf 0x14685c))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1a23346588d)) (.fork (leaf 0xfa1b43282d) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x12621c42883) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1722d44c895)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x19231442845)) (.fork (leaf 0xf21c434829) (leaf 0xc958b240))) (.fork (.fork (leaf 0x103133) (leaf 0x1fe3e47b877)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1c23746689d)) (.fork (leaf 0x10117b) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xa21342580d) (leaf 0x14226410819)) (.fork (leaf 0x16a2cc51893) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1c234464891)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12689c))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x16a29451885) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23c474869)) (.fork (leaf 0x15a23445885) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x104159) (leaf 0xb155b2b4)) (leaf 0x17e2ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 96 [95, 92, 88] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(low h 59 [60, 57, 51, 43, 27, 123] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(bitC h 24 0 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(bitC h 60 0 0 (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x20230458841)) (.fork (leaf 0xee19c31827) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1e23a4688b1)) (.fork (leaf 0x16e2644b817) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1b23244c859)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12b826))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xb21240c809)) (.fork (leaf 0x17e2bc5588f) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x1de1fc37867) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822844e821) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x18e23c43883) (leaf 0x105603262))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1a2334648c5)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d232444849)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0xd0599244))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1f23dc748b9)) (.fork (leaf 0x11519b) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x1c237c6e8d1)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1722d452895) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1ea354698c5)) (.fork (leaf 0x108175) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x10ca17) (leaf 0x5a034)) (.fork (leaf 0x1762b45582b) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1a625c4a893) (leaf 0x134838))) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x11b886)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 100 [116, 68, 36] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 124 [123, 116, 92] (by decide))⟩,⟨(bitC h 12 1 4 (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xde1a433863) (leaf 0xbf57723a))) (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2744a885) (leaf 0x117e2826c)))) (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1f23846c8c9)) (.fork (leaf 0xf21dc34859) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x102145) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1da374668c5)) (.fork (leaf 0x1de1c43786b) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x3105209411821441004) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xba15429815) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2cc53897) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x19e32463847)) (.fork (leaf 0xf61b435863) (leaf 0xccd92242))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1762744d81b) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1c237c6b85f)) (.fork (leaf 0xfa1d43685d) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1722d459895) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1ae34c49853)) (.fork (leaf 0xf21d432835) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023fc708c1)) (.fork (leaf 0x16e29c43827) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13a2344280d) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb4561234)) (leaf 0x1f62ec4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 114 [113, 116, 122] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xd219c24829) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x760dc19813) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b22644b895) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x15e23c1780f)) (.fork (leaf 0x1171b1) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1c2344678c9)) (.fork (leaf 0x1e21c437869) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13222442809) (leaf 0x108609264))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2023fc708df)) (leaf 0x1f23045c8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21b43284d) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1f23d474879)) (.fork (leaf 0x1ba2844e895) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x19231444885)) (.fork (leaf 0x1ea2d452835) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1be35c698c7)) (.fork (leaf 0x1ee1e43b837) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x70060)) (.fork (leaf 0x1622b45588d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1a62cc4d893) (leaf 0x1358ba))) (.fork (.fork (leaf 0x10aa13) (leaf 0xba56d2d8)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 23 1 5 (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 7 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1822fc588a1)) (.fork (leaf 0xda19431825) (leaf 0x11d80a))) (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1e23bc748b1)) (.fork (leaf 0x16a2644a885) (leaf 0x13683c)))) (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10c177) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x18a19422805) (leaf 0x1201c02803)) (.fork (leaf 0x1622b44682d) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3346588d)) (.fork (leaf 0x1da1f43682d) (leaf 0xd65a5246))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d639c71863)) (.fork (leaf 0x12621441803) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x202384608a1)) (.fork (leaf 0x1722dc53897) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19a31442845)) (.fork (leaf 0x1d21c434829) (leaf 0xcb58f240))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1762744d893) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1c237c6d85f)) (.fork (leaf 0x10c17b) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x15a2ac1682b)) (.fork (leaf 0x3643c85d0b616628849032) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ae35469853)) (.fork (leaf 0xfa1e43a865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1ca2b452885) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1de3b4758e3)) (.fork (leaf 0x15a24446885) (leaf 0x1338b6))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xb355f2bc)) (leaf 0x1762cc4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 96 [95, 88, 80] (by decide))⟩,⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 34 [50, 2, 98] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 102 [101, 118, 70] (by decide))⟩,⟨(up h 54 [62, 22, 118] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(low h 89 [91, 93, 81, 73, 121, 25] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x400608be1782c050040)) (.fork (leaf 0xe21a433849) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x760d419813) (leaf 0x1e234458871)) (.fork (leaf 0x1ae2dc4b887) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be36c698cb)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0xd216424809) (leaf 0xba1340e80d)) (.fork (leaf 0x1e2304588af) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1be33c6388f)) (.fork (leaf 0xe21bc36869) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec778df)) (.fork (leaf 0x1c230450821) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1de39c718c7)) (.fork (leaf 0x19226444887) (leaf 0x106e06262))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1822e45b899) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x3a0680c918c31044048)) (.fork (leaf 0xfa1b43584d) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ba2744d895) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1c237c688a1)) (.fork (leaf 0xfe1ec3783f) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1ca38c32863)) (.fork (leaf 0x1722d44a835) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x128820))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x43)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a626c4b893) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb85692d0)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 75 [67, 91, 107] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 56 [55, 54, 52] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(up h 80 [96, 112, 16] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 112 [111, 104, 80] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 90 [92, 74, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 2 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1822e450841)) (.fork (leaf 0xee1bc33863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x2023c476871)) (.fork (leaf 0x16e2644b893) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1f23846c859)) (.fork (leaf 0x1f21e43a859) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfe1c43784f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x3f43f87e0fb1e43a86d07a)) (.fork (leaf 0x1c23045089f) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ea394718c5)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x103e00260))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xced96242))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x17626c4581b) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x3bc3f86f8da1ac3384f05e)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xf21a42c849)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1b235469895)) (.fork (leaf 0xfa1d42a835) (leaf 0x12781e))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x2023c4708c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x15a2744680d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb5d642c6)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 96 [92, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩,⟨(up h 80 [79, 96, 112] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 106 [105, 108, 74] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x19a32462845)) (.fork (leaf 0xf21a432849) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x760cc11813) (leaf 0x1161f5)) (.fork (leaf 0x1b22644a819) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61f43d83b) (leaf 0xf35df258))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x420740c815)) (.fork (leaf 0x16e2d459833) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1a233464851)) (.fork (leaf 0x1e21c434851) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1c62ac51883) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19623c45883) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x119802)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1b63346584b)) (.fork (leaf 0x1da1f43886d) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x2023e474879)) (.fork (leaf 0x13a2544681d) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x10c151) (leaf 0x16a2944a885)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1ae34c63897)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x7e07c)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x1fe3c47786f)) (.fork (leaf 0x13225449885) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xbb56f238)) (leaf 0x1fe2fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 54 [56, 62, 118] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 5 (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c1c2c367070b31c41c2cc01070b322c1c2cc17070b32941c2cc2b070b321c1c2cc3d070b31b41c2cc4d18b900ce019838586fe317a019c033070b0c946274033870600ce0198c3e87070e041c1c383185d0e061c08385863a30621c0c37d07030e04603437d86360df61be8bec86372f9418dc31b17cd0d9e1b38c92803f007c1c2c37f070b0c941c2c033070b0e0c1c2c31d070b0e041c2cca7070b32a41c2cc93070b008c1c2cc8b070b068c1c2cc71070b317c1c2cc4f070b30fc1c2cc2f070b30641c2cc0506cf2fe41b3cb2917f5068e64981a398c6068e5a08c648047324c011cc7900472d1463d401f803e008e1c180238066008e1bf8023864a008e18e802386fa008e64780239922008e63c802398f6008e0d180239832008e6178023987e008e627802398be008e638802398e6008e631802398ba008e6268023987a008e6158023982e008e011836797da0d9e600836781c22fe2011cbe50047008c5f341a38702068e1be81a3980a068e60381a397f6068e5f681a383462f9a00fc367003f0dfc00fc325003f00cc00fc383003f0c7400fc381003f0df400fc365003f31d400fcc77003f318c00fcc5f003f313c00fcc3f003f30b400fcc2f003f308400fcc19003f301400fcc07003f2fe400fcbef003f007c1c2cbd117ad0e0e18e8383870a306a18ecc0f063b0c74608436786fe0d9e1b38c6086ff314c1bfc00318a90d9e192836786ce3142192cc43064b0c94622436780660d9e1b38c4080670e24019c385006730c4019cc3300673084019cc1b0067303c019c03318210d9e1b3837f871230d21b3c37f06cf0d9c60f437f87060dfe1bf8c0c87070e1c1c1c38317ed0e1e1c58387870e2f8a1c5cfad07173eac5e7438986ce0e261c28c1c86cf0dfc1b3c36718150dfe1c1837f86fe2fd21c1c38707070e0c5f043879f560e1e7d48bcc870b0d9c1c2c38118110d9e1bf836786ce2fca1bfc38306ff0dfc5ef43839f520e0e7d38bca87030d9c1c0c37d17e10d9e1bf836786ce2f721bfcfa706ff3e945e4437d86ce0df61b28bda86cf3e941b3cfa3178d0d967d183659f422f121b0c3611ed50d8e7b4836195f23d9a005c00b1ca50d7e0058e5086bb002c7274359801639321abc00b1c950d46724800b95de391a004c00900172dcc005434f80120d3e5b8800a800f0024003cb6f00150016002800796d6001a1a3c005068f2da40034345800a0d165b38006866f002419bcb4d0015000e0028003967a001a000c00100072ce4001432980020ca659b8002864f0004193cb3500050c9600083259666000a18ec001063b2cb4001431b80020c6e592800286332bec18ccaf116190c5e57c831795de2c2a18acaf1062b2bec584431395de0c4e57c8b0686232784005430f93ba002a185c9d900150c264eb800a860f2754005430393a6002a180c9d100150bfe4e7800a85ef26dc00542ef936a002a176c9af00150ba64d5800a85bf26a400542d5934e002a169c9a500150b3e4cd800a855b265400542a980160aa64c98008854f002c153c99100110a6600582999312002214bc939000d0a5649b8006852724d400342919266001a140c931000d09de497800684e324b4003426d9252001a135c901000d09a647f800684cf23ec003426591f2001a131c8f7000d0986479800684bf23bc003425d91d2001a12bc8e5000d094e470800684a3237c003424f91ba001a126c8db000d092e003824b91b20012124c0070493235c0024247800e091e46a8004848b001c122c8d10009090e0038243919e001211fc8ad000508ee4558002846722a4001422f8d7e002a116c6bd0015089e35c800a844717e400342218bee001a10fc5f5000d08762f98006843717bc00342198bda001a0fec5e9000d07de2f3800683eb000c0fac5e10001071e2e08002838316fc00141bf8b4e000a0ddc5a30005068e2d08002833f118c004419d88c200220cbc45f0011065622e80088313116c004418588ae00220c0c455001105f6214800882f7109c0044179884600220bbc41f001105d620e800882e7105c0044171882600220b7c411001105b6207800882d71034004415b881600220acc4070011055e202800882ab00240aac4030015054e00481538802002a0a8c00902a30ffc005414f8012053e1fe800a829300240a4c3fb001504f6004813d87f2002a09ac3d7000904ce1ea800482270f440024111879e001207fc3c9000903f61d7800481f70eb400240f787520012079c3a7000903c61d2800481df0e8c00240d387420012064c39d000903161cb800481870e5400240c1871e001205fc38d000902e600280b98716001a057c005015f0e1c00340ad800a02b61c2800681570014055c383000d028e00280a38702001a050c3650001027e1b08000813b0d7c000409b8442000204cc21f0001025e10e8000812b086c000409384320002048c17b0011023e0bc8008811b05dc004408b82ea0022044c1730011021e0b88008810b05bc004408382da0022040c16b001101fe0aa800080fb0544000405f829e000202dc0a300090166050800480af027c0024055813a0012029c0990009014604a80048077024c00240398116000201bc059000100d602b800080670154000403180a60002015c0510001008e01d8000804300dc000401d806a000200ac0330001) (ReplayFast.packedGroup 6 0x1c74283c3070949141657384d28a07111c0e744b5960212d62bd84b5896a140e24c83168a032bfc27ec47b0ab9048e32b812382462baa27cc5350ab9139e57684e78d4a139e56e882a89cb2bdc272c6a509cb2b74272c94709cb22ec4bd43b995ca0ee638983b98e3a0ee618383b993e60c6219ac33515e50ece1dc83b387660c4a271c7e51065138629a8afe89bf2bb426fcad109bf1fbc41944dd9602137606484dd81a615fa26ccefd09b3001477f440d8dda103226bc2c905e912fe57284bf830212fe0ce821289772b9425dc1850977067c10944b58af612d60ca857e895f1054257c25b0ef512b64ab831489572504255c949062912a60c184a983520752253cac51601129636e8318892b1ce43c1448f816e123e307848f8c1612360a0848980d62b82242c7390f05120e032848380ba2c0a230c00708c327ac2304477960211de560847785022b1a232c1cb08cb0734232c08108c705e418b4461909a268a22fc45108bf01340e5445d831211760ce84c888b727e422dca0308b7111c22cc4c908b32d8c261445784ce11560fb831488a72ba4229c7a508a71e7c229c73d08a7099c18a444f929a0c52226cae9089b1cec226c6d50f4910fe05b843f882a10fe12c877a88770c5421dc73d0877187c3d1442f88fa1302214caf708532534214c93f1301109e4648af6884b0f94212c3e1084b25ec211c8bb15e910862ee8af4883f1b2c20fc6c306310f0e1e1841d92fa2bda20dc53708372a64580441995ca1066109841783b6105e0f18316882b064420ac6cd15c9104e48f8413923a104e48b8413820210460268af2881f1604580440d8dde10360ef840d8632102e1a78316881315fc58044078c1e1dea202caed080b0594415440390562bb2200cad915ed0ce619c8af287ff0bcc57643fd9f3e3eba1bec37d1d910fee1be8ec687f30df476243f786fa3b0a0d1c1a31b210fd60d18d8e87db068c6c643eb8346362a1f4c1a31b110f9e0d18d86803f007c69240df81be34421eec0df1a1d0f5e06f8d0c87ab037c68543d381be34221c1c38319d50f461c18ce8879f0e0c67343cd870633921e5c38319c500ce0198cd8879300cc66b4127824e32ea1e3c127197104960928c84878b049464140bd817a31a21dbc0bd18cd0dfe1bf8c5887630dfc62b4325864a31221d7c325188d01de03b8c3880e701cc61343ad80e6309218ec31d18290eae18e8c1286370c6c5f543a986362fa21b2c36517b10e9e1b28bd6874b3e845e143a395f61d3a1d0caf90a890e7e12b839f927a0c521cecaf7073b25ec1cec97d073b095c1cecbb506290e6e4198aec805f00bc57043998e720e661ca839789da2ba2120caeb048314d4120c1db0483090415a43958e720e563a28393851a2ba21c8cae707230b241c8c2c107232ba41c8caeb07231ce43c0438f918a2bda1c6caf3071b23041c6c8cd071b2bd41c5c2fb06610e0624b8381893a0c5a1becebf06fb000476041a39b06068e1948d848067049c019ccbf006700cc0d1412b81ae04ae06c812b95d204ae189812b8c6604ae1a28314824f0494093c12b024d00ce095803380663232092c0bd024b0494635412b824a04ae1c08c6e817b318c05ecc65016f02dc05ecae3017b186405ec0bd15c1049e6448127993e049e65081278046320a092c125024f0dfc62d4125824a049e1928c4a824b01dc092c37d187501de0398077825630a2039cc2100e7308c037c06f00e72b8c039c5d700e7177c039cae100e701cc572406f80de01de03b812595c204962ed8ae4803f037c00fc01f1a25037e68280df866e341a00fc01f01bf00cc06fc38101bf340406fccef01bf0e2406fc12501bf328c06fcc8b01bf323406fcc7901bf31b406fc0df18c504961c18125803e0496095812586fa04961928125870204961bf81259a0204961c481259a0604966758125870e049666b8125997a049609381259852049661d8125824a0e2e625838b98b631ba1c4ccf1071333bc1c4cb4719250e1e678838799de0e1e66283879696331a092c12b024b0df4092c325024b0dfc092ccf1024b33bc092ccbd024b32fc092ccab024b32b4092cc9f024b3224092c127024b30a4092cc3b024b312c092cc5b024b31ac092cc63024b3194092c125070f19a45714127995a049e655812799e2049e67781279842049e6118127824e0e1e3358ae2803f0e0c00fc01f19d90e0e66f8383864e338200fc01f07070e041c1c0330707336c1c1ccdd070733141c1ccc707070e0c1c3cc6d070f32341c3c1a3070f32f41c2ccab070b2d2465641a38346328a1c1ccc7070733141c1cc6307072d0c6324033870200ce0198c7287030e041c1c37f18b90e061c08383864a31321c0c37d07030e0c61e401f8256007a1bec12b06fb0e04615412b82560df618e8c1682570df4095c31b02570d94095cc010257300c095cbf902572fec095cbeb02572f5c095cbd102572c6c5e9401f803e04ae1c0812b870604ae019812b86fe04ae192812b998604ae0d1812b994604ae660812b995a04ae655812b985604ae61e812b989a04ae62e812b98e604ae646812b98da04ae637812b98c604ae632812b98b604ae625812b987604ae614812b984204ae611812b82560e163368ae2834700cc0d1c37d03470c740d1c38103470e0c0d1c32503470dfc0d1c0230347)) (q (ReplayFast.packedGroup 6 0x1bb63768afe8e033dd4380cf770e031c043a7c4f716011d2e18b874b8a1e1d2e21884c28e93143c20746e980ea1ba23a3c1b90e8f06c458147379caa1cde41f8e568e6b399c39ace690e6b218439ac85716090046016801180221cd60068b028e5f0754397c1cb087b10f430447298086072a393c0cf0e4f034458147258c120732391c7a315d11c8657a8721907a1c862ec88a28e332b8c38cc06f0e33176438cc5d70e1f02c457046ef95d61bbe3f286ee8e0b001418a47038e7e1c0e11c8ae88e033dd4380c4ef1eed1bfe0c386ff8342143a37dc78515cd1be67cb8f988def216437bc8530b4d1bbe39c850a8b1b062c2c6c58d15cd1bb626a8f6e8ceb1ce433a42b5856a2baa35cc0b30d71069e0d581a7834e2c0a374c48b041d1b7e30481d28b271e042c9c5930f051b0e3c086c38f061b0e05b86c396fe12320d6c1ad0d8706f418b46c1890e0c5a35fcae50d7f11f4109462798f2189e3138c7a82e713140b9c17309811af610a86bd9662084a357c0750d5d1aee57a86bb91421aee5d3889e8d73013408045958b2a2b8235bcb010d6f13dc35946b5863a01ca359cac716011ac672a86b1909e395a357caf50d5f01bc357c06b0d5f228c34ec83d15c11a6634c86968c3f187c34ec62506291a6657a869996fa229a34bc8a115e91a56160869585861a4e5618b008cbb045c0a342d985b21972348caf70d232b7c1adc8c512f50d5657a835586aa0d6e590835a8d1f1fac347c7ef0d1f2bac347c22515d11a3623e868d88f61a3623f868d88421c4a33fc73305e502ee05d867f81aa040a33bc1150cef046c189467595d219d63f286758f521e92339caeb0ce70ac4339c059056918260da860983520c5a2aec55d15fd02ee30480bb820202ee59d80ba8cd713b429242d985b219ae3f68aea84db2bd4136c26d0cd709dc453466995ee19a649e8669929e25fa332caed0ccb1ed4332c6a110610b863558af685a30b44170c2e10ccb2bb432ec7f115d1050603a81408153032c054c0a902150486090865d82460c4a329caf70ca725fc329c25f12f519363fb864d8fde1936574864d8352193611a828e8c9706bc325c1b3160519263f588308c8f181c323c7430ef9191657186458286191659f81448b2f2b842cbc59f0b2f2ddc2cb4639808618e6054810489ef13dc31cca5515d118c6571863180da050a146cae9051b08e4146462f93ca0c62316c68f15c518ae1dd83128c33035430cc0cb0c330c4c268456380de158e035856380e2158e2b18af48b1f163c5744611815202ee05d83128a8714fc2a1c543160114fe54c853f95fe14fe29f8aea8297052c57140c5818a1846088861180a20c4a306cae90c1b0a2c306c7450c1b08e457546098206182658a810685170a2c57445ff8fde17fe3f585ff95d217fe57585ff84720a2a2fec7390bfb1cfc2fcc2b315d517de2688afe8beb2b942fac18d041517ce39985f395ca17c60c6820a8bdf01bc2f7c06d0bdf160457a45ed87ca17b61f085ed95ee17b64bd85eb91822bd22f4cb010bd32b442f4ca450bd31fbc56345e78702179e26485e78b86179e50884608bcb2b942f2c18d0adb01ac2b6435385f60d4a2f1cb010bc70b242f1c4ed0811178648785e1920a0c522efcae30bbf1a2c2efcb790d11176e57285db8416176e10a85db8112176e0c483168baf050457145cf95ca173e240820a8b9b072c2e6c18f08c9172605a85c9814e0c4a251c6c709471d043c34299854e0a6614c84a3894617262de8b0086630cc457945c595c6171634585c597021a3a2e1c9f90b8727dc18c45c195ee17064bd85c192fa17064a285c192a60c522dfc4d30b7f13543bd428985122ba22deca010b7b280c18c45bb95fe16ee1ec85bb8a7a14022dbc5cb0b6f174458245b595fe134a2d9c8c50b67232426045b195da16c656f85b18e6620aa2d7caf70b5f25ec2d7cbb71305140e36685028b572bfc26945a9888e07322d3c72d0b4f1cc458245a595c216962ea85a5907a165212cc0b704b309642d2c6cd0f09168e1b784c08b43271c0e6459d95d2167617082868b1b062c2c6459185a2164616085918a16163e39c8aea8b1b06342c6c1910b1b2b842c6c6150ef5162e28784c88b032b942c0c9ef0b031ccc389457f830615fe0cc850e8aef2b942bbc9e70aef1b9438a4575839a15d60ad857588620c5a12dc25b0aeb28e43bd457395fe15ce1ec85208adb11f41054565924a0f061e08af2850f0a1c574402980522b822b1cae30ac7251c2b1c6a50d0915562aa8eec8a97152c79c45618aaa3bba2afc5551de1156e2a58f3a8ab32b8c2acc93f0ab3195434445559dd215561a38eea8a973cd42a5c34f1e6d1526574854985920a1a2a3c5090a8f0c542a3c73d0f091516572854588ea151623f8545862e151638a8545869e129637284a48a6f2bb429bcacf0a6f2c0429bc2c905e514be164852f95d214be164852f858214be168852f95d614be39c87a289b31364780452d89b23c0a295c4d91e0914a67aa852989463d5a293c7e50a4f1fac293c7ed0a4f2ba4293cb010a4f13b414345238982148e262852382b2143a290c5330ab9145e35485178d46042a287c4990a1f124418b450d8fd620ca285c7dd15d5142630285098c360c52147c28f15d10f8e4a583e395fe0f8e1f18af48a0f2b94283c7130a0f) (q (ReplayFast.packedGroup 6 0x20021f4c81310050f9e428884887a7214c3b243cb90820f2e6fc884e876f374442b41a383461fb21d8c3f510650ebe1f6883e875b0fac43143ab87d221921d4c867075335b41f3437f99e60f4a05eccc9079501de03b80bc864b0c941db407780ee0dfa192c3a9076101de03b832487530ebc1d4cc3707530eb41d4cbfd07550e961d483a5874a2f52456c78515e522ae26a8afe906b3e6c41acf9d07f91b0e3618ae68ed71dac571454588d215122a3c54715cd1ee636787b88b8310a42e045758aea075238cc5dd0e311e4e305879285870b0416146478c8e2b9a2f7c06b0bdd19263248aec8b27164c57345ff85b217fa418c2eb15d914de56e85368a7f138c5764485890a2b9a1c6c8c5071901e6037807889ef14fc27b4215842a2b92052c0030149119e0048466856f0adc57542b185622baa2bdc57b16011f863f08aea8e5720c4576432986521caa38dc71b15c91c5638a8ae48e2f1c5c572482f906a2bb2416c82f15d91a6e4168aec864f0c9c34d47d98fb22baa3edc7db15d508361068ae486670ccc57948a995822c02453cabf16011a2e3458ae2804f009c570479f8f3e2ba23efc7df15d51dfe3bf8ae68f3b1e7457447a78f4e2ba23d2c7a515d11e863d08ae88f071e0c57347818f022b9a343c68715c522964c18af6914725fc57b48a1930a2bda44fc98115ed227600088b29137229457a4899800a24ea44bc89f15e917ee00185fa82570334095486d90da2bca2bec57d16010abe1578aea8b07160c580487390e62bca44ac0071345084e1098ae4842308445724893842a2b92105c20b15c90bce1798aec911b0bac57642f185e22bb238ec71d15c91a263448ae28d0b1a14571459f8b3e2b822cdc59b15c105160a28ae28efb1df4573477b8ef62b9a0a3c14715c5050e0a18ae2910f25ec57b402d805a2b82012c02515c121c64388af290d721ac579486f90de2bca434c86915e51d364e08af2881b07a4206422b84561d363a68ae882b72b940adc20f02b7082c0adc1e302b7076c0adc15b062d2216576888595ba1dc2441cae311070f84322477195da1dc635288308e9f227457a4543918a28c220dc5430837106c575438b81960e2e06a8312868b0d14476435595e60d561de835586de0d56022838a822703fc089c11306a913be277874e849b1a14126c62d049b09343b8c2710ee1220622381ca88570d3c2154879869e21e6218887989f610aa43bc7390c190c6e18d8bfe90cf364c6ca48659b26365a431cd931b3121866f38dea90b3379c6f648579bce37a2429ce0f1c2521467078e14909f383c70847658eca388a424c7651c4921063b28e208ec71d8c77147618ec23c2a3afc75f1e611d763ae8f408eb71d6c7a446ed8dda3dc2380c7011ef11d663ac8f88907f364c6cd48339b263672415cde71bdd205e6f38df0902b379c6f948139c1e385a404ce0f1c3120167078e1a90071d9471348018eca38a23ffc7631dc91ff63b18ee68ff71d8478647f78ec23c3a3fac75f1e651fce3ae8f428fe31d6c7a547ed9b26367a3f4c7651c551f763ac8f8a806700cc69147d78dda3dca3e9c7011ef5007e00f8d3a8dd71ccc26046e18dd61b8637083188f9710d43e5c1b503a51f1657387c58eee1f163bd87c58c3a0c523e1c4c10f8713243e1c36b0f87026c58140d381fa034e06981068f7321143dcc9ed13451ece02687b3809e21a23d1cae50f4701d43d1c48b04150ace33b82b284e7042c139c27303a91e6e571879b87b61e6e08d81468f33231457b4793816e1e4e30a879382021e2e0218ae08f132c043c4c25f0f13098456247878da61e1e36383188f0b246c57b4779816204023bbcae70eef1e0c3bbc2190ef51dd63db82ea8ee701bc3b9c0750d09083e1078ae48ee3088418a476b95ee1dae4bf87698d0a1da6344876985221422389c2bb05e50b0e15d82c385861c4e580871395d21c4e5228ac48b332c042b5c53515d513de27b856b8ad62b2210ec2190a15086e10d821d843a142a2b4c0b302010f260378366874f1ce43c243898ad20e26580838989ee0e261658ac4870f193c1c3c65506290e0e2cc8ae085970b2c1c1c7ff15d10d9e3898ae486cb2b941b2c6dd0e350c76352831d8d520baa06fc11f062501ce1b28c9a803f007c019c0df00670d9c019c125006702f4019c37f00670c94019c077006701cc019c31d00670c6c019cbff00672fe4019c033070733f41c1ccef07070f141c1c0e518f10d9e1b38383824e0e0e019838399fa0e0e1c48c9a86cf00cc1b3ccff06cf0f441b3ccfd06cf0e1c669436586ca0d9e0118367878a32721b2c36706cb0c6c1b2cbff06cb0c741b2c07306cb01dc1b2c32506cb0dfc1b2c0bd06cb008c63f431b86360d961b28383874a0e0e5e08383977e0e0e1d3838397a20e0e5898bd280670e0c019c03307930f1c1e4ccad079332ac1e4c3c90ed333143b4cb49198d1d963b2876995d61da63b4876b95da1dae70f876b858638723b2c7650ed72c043b5ce1f0ed71ff470e47699c3e1da616c8e1c8ecb387c3b2c2d11c391d8e76f8763868a3b823b0caff0ec31d843b1cae30ec73c1c3b1c3e51e111d86784876187c63c1a3afcf2d0ebf001c797475d9e7e1d762248f3c8eb73d143adc0091e8d1d663ac875b95d61d6e57f875b9f0e1d6e20d8f848eb33e1c3acc5431f09) (ReplayFast.packedGroup 6 0x23f65fc88fd809e2fea47dcda111f71c0c6d148f99eae23e61c08f5491eb23d457b444f9a52113e0db8d2681bb254c22740db81ba036e06d831291ef0cdc2de48d582ee0c5a1a9caf506a701c41a943658e360d961b288d4823b32b408ec11d19550c8e73483238646399a47ac89f11eb2eb420e435386a62bd2479c6ab15ed23c636288f18d9e170a477c609051123b6304828691d72b84475c38311d72df42cf48e98116118a388c06f0e21239e41e886891cb26f4472c9c30631238e51a88e39386238e41d889491c310b4470c439062d237e279852491bb278c18c48db8632236e3a088db8dba1f7a221c5d90b0110de2218437886e0c5a46ccf5711b327fc7aa48d7946a235e4df84608e8f084c3a3c8c703a5159e2b387478ade0a2a0d8c1a703631d1c18b406580ca06c60d381b1862e06c60dc81b18362120a46ac6e50631232657588c9883623262cc88c891a7065426448d19d2e234643f8e9490cb39e4432ce7510cb218c432440d881a2322432ce8d10cb3a24432cea310cb3a7c432c82b10cb205c432ced310cb3b44432c86511a32144468cf231081233e27a85248b331f942ccc7ef0b31233629888cd8a76232e58088cb8fd62baa388c7110415232639c87de918f0224463c317118f10c4463c1790991230e30481d29173088c18a48b5809a22ce22581ca91632bcc458c5ad116321c4458c1bf070522be0df88af8382169a181c89b06070c0c3a74813883a204e132839c832f065c23247f18b660dde1bb8af28fa72b943e9c45d0fa711b4109476b9d063a723aece831d311d6e72d8e6a817b02f473843cb9cb639c21a8c3cb06a11c066dc87f0876f36e41db43ab8756369a1d4c3a91b4d1bce6a08d568ddb35046ae43d39a3634b21bfcd1b1a650c96192837e86af1f4c05ec0bd06af0d5c1e9c3d30d871d74361c75b0d871c041d5c3ab0ccf1bcc333c3cd0dd9157e3618ae2879b0f3433345458ca61daa1eac47d0a890f362af83cd879a0f523dcc9c10f711c4e48e8af6879b04941e6431b8e262bb203bc31b00ed1fa618d88ae80e70c6c03947d7863622c23e9c31b102502f618d80bc86af0c6c1ab43d386360f4a3aec31b0fd11d6e18d87d68e030c6c3e943ab86360eaa379c31b0eb91bb618d875a8ccf0c6c380455f86361bb21eac31b07a90f3618d83cc8ab70c6c2af4125863604922a7c31b0ab50f1618d83c48a9b258c33342e7940a1bca093c2e70a9d01ee2a6807a80e701cc09348b180e632d22adc0730ab50f161e288b0915f0f14457455f8abe32c203bc0771961156e2ad8cb69163157c65b48af80ee32da092c07702491f763ee8f9086c33d741b048679eb60d82424cf5d1091214e7ad88488a97152c7a9484190823d4a295c52b10a520fe41f885290cb14ac78d437d9d520df2419cea91065218e753883290c339f474848599cf63a423ffce7d1d25002e0058e6487db1ffc1f648098ffe20223fec7fd10111d966d88dc88d6b36c46e541a39ace068a1e8cd670ec9007e00f8d4e878f0f1c1e84127824e1ad22adc55b192d01de03b8c968abf01dc2af48579f2a3e621d2cbd10749213e5e983a48aab2f4c2aa452d8a5a3d4226cc4d9109d214e26c8f1c90a3136478b43f587ea3c52427c3f51e3101de03b8c7e80e701dc039455b80ee156a3eecf830fb91d667c0875886c33d941b048499ec60d821b1cf6106c5152e793854a90833c942a5452b9dae14aa41fced50a550df675e837c90673aec1be43fb9d720fea415ceb707f50fe675a83f8902f3acc1fc43f79d620fda40aceaf07ed204e4098e6c817b02f472e4813817a3962005ce4300150d7e71f835e86bb38ec1ae43599c6e0d621abc81306ad0d467198356817b02f41a84813817a38d21f6ce0d07d9202670583ec87d738241f548059c0e0faa1f4ce0507d1200e70183e887cf38041f348019bfe0f9a1e9c80107a50f2e6fd83d2817b02f41e54801817a37f23ffcde510291ff66f188148ff7378440b47f79bbe205a3facddd10551fce6ed882a8fe3376442c47ed9bae21623f4c7e910c10ede6e98860817b02f41db47e99baa02f605e8db68faf36ec05ec0bd1b491f4e05e8da8834735fc0d147659b02068a1d8cd7d07611d8e6bd83b0875f35e41d747619aee0eba1d6cd7507591d7e6b983ac87571d7c1d543a99ade0eaa05ec0bd07511d7e6b880bd817a35523aecd59017b02f469f475b9a8602f605e8d2a8e0334bc05ec0bd1a311bb605e8d1c87bb33ec1ee43d799f20f5a1eac6ed07a90dfe67a83d4817b02f41bf46ed817a33da1e8ccd507a11ad666983d0879f33441e74561999e0f3a1e6c56107990c9666583cc817b0c9405e4561999a0c961928cae824b0c946594073824a01ca1e2c3c500e50c961928c948abf3264192c32518f9156e1928c8086370c6c35a43fd9f3a0ff21d2cbbf074915565e083a486c30d843e9436386c61c021b0c3610fad0d8e1b186ec8a97152c3f8452d8a5a1d6a2a5c54b0fe514b6296875c8a9715542ad452d8a5a152a2aacf2b0fe914b6794875e8a5714ac3fb44d989b21fea1fac3f50ec114ae2af852a89b3155429643f587ea13622afc55f1df515562aa8ef887eb0fd477b455f8eca157a2aac7630ac10fd61fa85548ecb3b743fe47639db61ffa1faced90ec50d46718835087db20143f443eb9012)))) (q (q (ReplayFast.packedGroup 6 0x1d763bd875d8e721d76388875d95d61d76342875d8a6a1d761f1855c884726743ae43c788f60e1622384c086a70f841a9c42315ed08c64968352845708c4115c22b15d5007e019801f9a7a007a039c8fd00e701cc1c2ccc7070b33141c2c385078d2676755899d933a3ab251bcef3146f28dc51dcaf314773bd41df4a379de628de3c28ef4908f3d3c423c47f1e9900ce019819b908e066e570819b9a2e066e0cd8d14908f211c51bcae5146f345c51bc6d11a29211e68a88478322345a1e3c7d7078d0bf617e8847908e2bca129c25704a7094c2ca468380de1a0a519c3bd0a4928660e98a1996560752114c229143128a657f8a29883628a61f0855c81b731e406dc0db18f511fe23f8afe944f3954513c3051cad0ace1598aea944b05bc18b402b8bae00ae01581469433032c1454a1783de2baa509c6770561283e3f28836941b0404506c10b141b03bc3a4c0550625153e3a48b00878b1bcc1d44023878a008e011854e940f014c1454a0585f60092447c3df0625222644788899112166a4fecaf713fb1aac44349fb802a2c0a262c4c513f72d742644481888a12023f8c7f1098127d63ed89f584421f7a10fc21f13eb088c28549f195fe134a4f4c0d313d30ed429249e5876a0c4a4f0c09f1605277e00189dd929a17824edc3e115e90b2e16882ca91e327e4478c8f10a0d27661ed89d987be0e2a4ebc279039927562128af293a70db4020414187c205024e8c4f307251fc657b87f18fe2221a4e7c7430f01273657b89cd916e27364ac88a09397174c4e5c6c906cd264e132852e888311044c9447395ca11ce23989c983c6083a4e3cae7138f06444e3c9910b1926de57b89b7914626de5d4889e936b1a144dac1fd0d11262657189898ba626262ef89898d0a2626148860282e705cc4c4c4c5131310e44c449b395c626ce2e989b38c2a1a124d8c7cd0ef910ce21989af89d21492497caeb125f08d4497448186de120624084c092d725ac4d7c8a9135f13bc4d7ca6d0a49151e57385478a12151e2a389af849e1dea2d1c4450b4526b67ab89ad91ee3d524d0caf713433c7c4d049ab9d9a26ae2138eca86ab2bcc1aac44506a923de47b83809353078c15a49a79cd2269e5ad8e66861b3954186c30d1cad19661db835082471f5c091ccad024732ac091c6590245195e65686578cae32aa495c8011257356c495c7ed125724ac6de49a5867a119a4d1cf1113473c4c1f9c3f313470fbc18949a192ba219206bcc7901af035c63d499f90761d3a091cc9302471fa4091c12318f1267674b899d96c23a52095c0dd1145048e64981238fd2048e3eb812398f6048e6558123824604aa4cdcaf5133717644ab48479caa211e4238e569333270419ac845112903ee57980fb88a203ee02680fb820603ee07d833386660cd65ac8334932f2bdc4cbc5e1132f0d144cbcaf7132f03744cbc5e11141265674b89959d2a26561a1899586762c0a4c9c435062d05c6026817093232e543be48db91b62baa4c7c4f505150c7e734831f863e399a4c6c73b0631262e4938aea8c5339bc742412b8c5204aa341c6830bad1b8620586e09313067418b49878296261e597814687930f242eb49858cee0aba4c1c061130704640a544c792b60c9a19cc347124d05c61de810080970b04580404180960102050caf301430db4050c4c70143124c050c0a102e305c419c43419d2e0d061a08e9493030e2c083497f98f225fe3148c7a8187030c33b45498716152227fcae909ff0e2c27fc28b09ff13fc18946518cb219424bec111062525ee579895795ea255e45d895692f31b245704651824219463288979868e0c523dcc0070f7125d622585a292e7064c3944971809a25c61d9810080d3018c034c06916052576788895d92ba3c4a35cc3b30d7125b606c831292d30374253495f824217e2165c2cb16011c1631987058e0a0c4a36ac6d90da9185e3eb86178ac2185e1eb86179a3e257a19fce97067f0cfc74a46038c06185e30b831492c7292418c494b92960c524b0cd2912c306b46934437809a10de21b81ca92bf34c44afc37f12bf34a44afc32512bf1e3c4afcc7b00ed1b5636a831892af20f43a749518bbe2546344895195c2254603785f4929703744a5ca43094d252630a8ae092772b8c49dc31512770e1c49dc6030c5924e61608aea89372bdc24dc91706b5124e24d849389260c5a49bc107126f2c9c085493595ce24d65718935922224d64838935862a24d628489358f0224ce110868a92631964498c651062901060208b02891b181c246492f83b60ad2496c48115e924ae3af8daa85fb395417ec2fd1cad07966a981e583ca35421cac219072924a61488314872b07dc391428d872a0a361468aea924f2b8c493c677028d123e24789278c162b8a492c18f124b05fc492c609124b10dc0e6437386e617021a9caf506a70dbc1a9484b946e212e4a1884b90960d12491caf71247037447a491f95ee247e06e889e8d770a5435d491b9602246e168857a84cf099c1ce45ff8c1a17fe2ff891b85a22c0248ac177122b13dc48ac8f7062d0cc6579833186de0cc2392cb170e4b0664392443d83aa10f621e81ca921b1544264403b8076243607e83129217112c579490395c6240e1c3862c92032b8c480c3870b8923fe57b88ff9182204a244c60b0913183c244c48915c5) (ReplayFast.packedGroup 6 0x122c57a46a782161a9e0778aa08a5b2b8c296c3e314b90f964bb896a86c314b41b042398a5a2122019c0331a9901ce0398a66844b08e4112c2250ef9069636881a595c206960d283e58d9a2b9a0b4c3e515fd05960b2816995c605a6353816982d22bb2008c371002123c64788ae480cb2984580405d80ba019243ec87d15c5271e0c589c6922b065448a48b191622b821b2c36515c909361268ae295e3010c57e4ab7956e2c02556caf115c525e6059897890c71ccc4ba46a98d52218a4edc7331559272e4ed8ae2915f272c572484b9222212a119c233115d110e2218ae490f3126443c4a7b94f62bb24c3c98715c51c460c8871091af1b4c46b4b0f8e060ad2586caeb161b0b04586c53505692c2e279831691bb27ac46e4b098b522c262238b09850a1492503ce85140f3a1c503ca071d012c1e3f58aba95fb013c57ec04d15fb16945794af995d22be63f28af8956f0b5c55b44678a62119a57dc57d15f72d542c14af98e7209aa256c94f09592bc630a8af18baa1a12577c18d15c11cde17e87378e6e2bd256dc9470a892b3657b8acd95ea2b263528ac9928e221a563c0e905112b165768ac58d562b0e5768ac38fca1caa560caed15831aac560c7bb08052afe3d7883695772c0455dc2d108112ae65768ab98f5e2ae63f7872a91db2bfc269422b9b4208ae1158da281df0404077c0ef02151e9e4768ae888ab09ac22ac4550f4d25e65738979816e25e6058897992f21dea55bc4ed081d17fe2ff8780940f39fc503c9a70eb526ae75089ab87f626ae55789aa90db21b4503cba710d5016602c8a06956b01bc55ac07506cd26ae53789ab935608767688a8e83fb07f410e4117822e037a558c3fb15632a3c558ced1155f205c557c3f9155f267474d4aad8896130a555cae915571f94555c61f0f4d2a8e1b38aa3969e1c7a2c4c0030625161e2c485878b0e169a203c6c9080d2a8602983128f4b2b943d2ca8b0e2909ae3d2826b84d61e9a127c90f049f093c550caf31543163422f486387c6194a0ddc869037706ec439417982f605e60bc840e87670e2c1d9c3b30205152e571854b8bae152e0a5854b87be19da295c8630a573a8c295c82b0a573b4c295ce9f0a57205c295ced10a5714ac2a5ce9b0a9720542a5cecf0a9713642a5c54b15433c7c7914a9f995a2a7e6558a9f8cae2a7e0908aea878b20041e2c3e7078b37dc1e2c3b7078b2a641e2436386c62a767908a9b8a5a3d6200bcae1002f213c00bc0170aa929ae63c8a6b819a31ea1ebc3d714d526be21689ae946711145194a999aa62a663738d50951f3b4c547c52b151f2144547485f9cd2217e42f8e669523241c548c91106290c36573830d8d920c3630a830d950e0c365ca877a85fb0c3417ec2fd15c12a3e7918840951b2204546c16f08c92a2e3668a8b8d922a2e3c581ca8ef3010c3bc4a8995ce2a2636487c48e5315fc3944a8795ce2a1e3648a878c2a1df2540c7851503245c2924a7f808625e214cc29911b529f606e8b0094f70b2417948fb9b4223ee6d188fb91f629ee3a28aea94ef1cec3c14a759aa629d66a881f38dce07ce0f98aea934322ec4d04a7180aa0e4a537cf5f14df14a4429485b9cd2216e42d8e66947b2ba451ec7390f4d28de15d82f48d771aec34449b58836142a4d0c47b15e924ee580893b8fde2ba247ec7e511fb1fac47ecae911fb13b458046c188e21b022e7c5dd15c905ce2e78173841e05ce041817290cb11fc260426789561a220fbc1f704cf099c20e44638112118a301c5590c072b8c301c60310cb24ec432c9450d090d3657b834d8d120d364da834c908f28f4450465d8cba2b8a3f4c2d10fd30b24395412391fa048a361ca370d87211c4d04617908e185e51b88648337066c30bc8fd0c2d136651b84d886af066c1abc8fd06ad199e0cd866791fa1b0a1e6c8fd079b066c33341a38336068e47e83cc803f007c0d143d1803e0f4203bc8fd00ed156e47e87e887bb23f42ad412591fa0492011c8fd00450dfe0cd837e80e701cc1ee47d791fa1f5a41fca37107d02f60cd80bd91fa02f2295ca370a55152e423854a87a7066c1e94841908e2102296c8470a59214651b885087eb28dc1fa43ab91fa0eae0cd83aa94d7066c68f4a6783363482019c0331a7105ce0b984c08b7316e44404a6595ea29962ea895694c7010c44048d5920a235622f8af2869b221c1a6c653069b228c1a6c91112510d2e0ca88d480232b84008c36b00230d2c008c34d0021298606e8a61862a298654b84a694bf082c52fc21314bf00c452fc095160529765718a5d870e1a2a45fc8bd117f22fc2604a5b95ee296e45d88a49167011c4594a5995ca296603885f4948f134c57f4a3f8dc628fe36d8b0493b701b44edc3e10bad21f6037887d8bb221f64ed85d690eb21f443ac875160914de5808537948a22a2231c19d08c50e4656e839185e60e4652383918a6e0e465748391947e0e46571839195ba0e465768391959e0e46580839194b20e4657383918f5a0e461c88a5b8b1a296e30a8a5b95c2296e021888094b32bfc2694a5580de29562ee820a949f02742c14a4993362b82218c499086310c42644a4795fe135251fcadd147f223451fcadd147f058c5764a3d84ee226a51dc48515d124b60bf892d831e0c5a41cc83906891d76573875d95c61d7657f875d8f02)) (q (ReplayFast.packedGroup 6 0x2a3e3be8a8f970e1e0a367cb010d9f1fe4367ca5316411b1636786c58d8a0c6230bcb750c2f39e430bce750c2f3a3c30bcea30c2f20ac30bc37d0c2f2a3c30bc61716c73b445b1cafd16c52eae22384c8974f05945d3c6ab174f1a9c4c344f989f22bfa2d0cb690b412e8e23b83148c5f27b43174b6d95ee2db678f8b6d92ba1ac2558ce6f11f73a14358cb750d612176572885d80ea083a42cc49515cd1cde352873795be20da358cea1156104565758115822a17e210ec627043b036c574412580e6049600f812580660496115812585fa04965ba81259ac604963b181259b5e04966e281258d6a049640481258016049669e81259a6e04966a481259abe04963b081259b5a04966e081258ff60496402812586be0496731812590c204961bf81259a8a04966ad81258ebe04966d581259b7a04963fa8125900604961ae81259cc2049673c81259d1a0496092821d900208761ac821d9cbe087673a821d9d120876752821d86fa087639b821d9cde08764ce821d9d0a0872092c22b0d61037e5b6858480af049402bc07700af0e9402bccad00af32ac02bca9f00af015c06fc0df15c51cde039873780661cde00f873796ea1cde17e873784561cde3b287379ac61cde3b187379b5e1cde6e2873790121cde005873790b21cde69e87379a6e1cde6a487379abe1cde3b087379b5a1cde6e087378ff61cde402873786be1cde73187379cee1cde746873790661cde1bf87379a8a1cde6ad87378ebe1cde6d587379b7a1cde3fa873790061cde1ae87379cc21cde73987379d121cde752873790561cde54787379da21cde40b87379d421cde74287379cde1cde72f873786b21cde40086b18fda1ac638086b19b9a1ac61d486b1889e1ac61e986f286670ccc57943d1894a0f4642e8a3e803f00cc00fc3d1003f1ac400fcaeb003f007c39bca991ad51ac601986b187a21ac600f86b183ca35a2019c073006734f4019422b91f608ae1158ae685fb1cdc17ecaf305fb0bf4358c6b115e90f466b183d09743072c5d0c4a908812e7e57b8b9f92a60e72039c073144f33c4513c16519dd1ac63588a27944e2b824d5ce89135739bc4d5cea513573a144d5c37d13552e7653787dc86170c3c185c30b0d6500664278019803215525cccf11173312b47894b978cc22baa5c8c76117230ebc5c4cd69171307946ad49a79cf2269e74689a79d1e269e73f89a7934e39ca54ec851153b0fd454ecf2315392e1627584088237046c5754b8195ca2e0623f8b8188de2e061b38b818bb22bd210ece9f043b3a6c10ec3fb043b0fe410e4b7d88d22df623a831696f305545bcc14916f3215c5bcc7dd16f323e44294b759d9a2dd61bb8eca96e713bc5b9ca450a492dc645d8af296df0ddc1c24b6b8baa2dae3668ae4891b2b8c246c0b70919069657481a587161e9a0c8c191034b0694572486d809a21b6027886c82af05d40abc20b02af055c2ed47a595ca1e9638387a58dea1e9638487a496d327145b4c04d15e52d9e399888c96c739bc5b1c81716c73a2c74f4b6195c62d8605885d68f0b124426441ed899207b626081ed813e07b60bb81ed960607b60f6831687831e141e04a7f8e6620da20ac447082b105426744958f52125201dc101007700ec08148d395fe234e23488d391a6157220ac41514ff072c53fca7f0e8d2d761de8b2a93af03a44eb492b95d624ae6fa892b953224aa524cae31493251c524458f858e163e15f858e8adb15b45724b0d95d62c365808b0d961a2d7629a8b5d88c6103a5adc53d0ab92d6620d8b598a6a142a5aac50916ab24fc57b440195ee10060b2840188022d56460888696a311c45a8c53b0ab92d3e57b8b4f959e248a5a6c91715e52d2e2488608969312ac41c4b4795d22d1e1478b4796aa0a225a2c1df062d2d0e2988b4388d215725a0c0530bf114b6164882e84632404118c52d04612c665808b1982aa2c66298854e91c727cc47145cf8b9e2bd2013c02f004f2c64013430786ce0c1e183871c8fa70db4581474795ca1d1e3e9874788fa1d1a59ec47d09892cee0b4855c954304cc550c0f7154116ce4d085b29673182450c4b378d4a051a59ac16502952cce0ff82ae841b04bc1064b3188c60ad2203c40715cd0cbe02181008657058c2024025865e009619580248dab1b540d64b2f8c2a2cbe0218ae0965b1924575486d90da2bca213c043084f01342134a498bba1a12213ca4915e50dde2138376965711442924b29809a0412079c50f01e7153c079c0f30af92c9e4908af6964b16c45724b2395ca2c8e4f6871a96432c04590c4a716432eec45343e38b7e2bfa0b4c3e302d305a457146d580121b521adc35b15ed2c7622381ca827f01bc09f4b1b95ca2c6e2ee8580962b166415a4b1395ee2c4e4438b1393421fc209fc3e3027f04fc3424b11856e2c460cf85f895fb3a0457ec9a71cfd25ee03a897b92f62ad20ddcaf3037706ec57ec87315fb215451f497b8e662b9205fc111017f010c05fc97b017f02fc0804a67888e25ca530c3bb1419278e2ec869c92f7010c353469d809a1a7634e8af2919714cc465c53d11951a76027869d80861a7634e859492ef0c24253487d808621f24b5caf512d700244b5c9e312d710dc4bd487d8d3a1eca424c5d310f9159648b85658aca21265798849809a040a368c4a50e2919ee33d85d68d9b) (q (ReplayFast.packedGroup 6 0xbbe57582ef95d20bbe3f282ef8e720bbe37a82ef8fbe0bbe18782ef85260bbe177841e95632bb4558c2d9156311d4558c4691563289c558cae915631f94558cab9156318d4558c1831563075452bc08914af022c15a45f18be22b92513c7251185281e30f8a07969613224d5c815179124ae5ce86f892130d745dc473595e61cd673f87358e6a242242dcaf310b739fc42dc85b135524866568921822e32aa484ce89156114be1ae852f9b7a14be5dc852f8fda14be73c852f900214be3ff81f186b214ba01ecd53007b354401ec1f10079007600e8ae0907f1d7c5e6440d95d610363f2840c85df0c54177cae905df1f9417746618266198609a8aba8c7713b429246358a9e18d627483168c4b0d645e541eb96ae160a01ec1eb1605007601e801c80372b8400dc3dd0037213c00dc0430037006c0e5401d83aa007600e802e8c3f074c30fcb170b5114be5e586168967043c0a5448f96c632aa244c6f30751009e0138ae085df2ba4177c61f05df295c39142e187960b8674582e185fa0b8674f82e1955e0b8674d82e1958a0b8640a82e190a20b865e482e19e460b861fa82e19e420b861b082e18a522a6a135caf704d70b84135cadf04d709ac177c165111909ae57b826b85c209ae56f826b95da09ae244826b95a609ae580826b859209ae574826b858209ae575826b8e7209ae165826b95fe09ae56c826b918209ae5c3826b8c1609ae309826b8c0209ae05b826b8c6a09ae259826b82d209ae1cf826b868e09ae312826b84d60bbe29782ef85de123e247863b95ca18ee268863b8af618ee365863b894a18ee3f0863b822e18ee0b18146891f058c24744b3896618ee4528637859218de5748637852224aa259caf709670c54259c4b30c6f24244524635970e18d648c8635924218d631b863595e618d6595863589de14ba259c2c909672ba4259c3150967187c4c942e195ee0b8624482e185c212ce59284b3896618d641f863582ca18d6355888c8afb2bdc2bec93d0afb22842bec2770d2d12ce30984b38c0212ce58084b38c7a15f2170caf705c32304170c48905c32e1c170c60b05c3184c170c60105c302dc170c4b305c32c04170c2d105c30b8431ac2c10c6b0b2431acaeb0c6b2ba431ac7390c6b20fc31ac1650c6b18ec31ac6350cc3175c330c14b0cc31c8c330c1690cc32284330c2650cc30c54330c66112570a042c8483f858220fe575883f859220fe574883f8e7220fe168883f95ee20fe460883f970e20fe309883f8c0220fe495883f873e20fe484883f8c4a20fa495c2c912572ba4495cbbf1257228c495c653125724a42c842e195da0b86170872a907f23fc391422b845624aa17ec2fd140d0f5e51383d68a572dd429543c584560f12361cb750d85066e513819a86af08ac1abca2706af0bf41ab46678456199e5138666879b289c1e641a3944e068a192ca2706491d6e17e875a8ecb2dd441f40bd845602f651380bc87970bf41e5400b85fa002a1d5ca27075708ac1d543a984560ea200fc01f0ecb08ac3b246b584561ad600f86b4979b08ac6d54bcb85fa397a5e4cb751d9d00ce0198d6280e701cc69b4bc7806635925e2c22b1b592f0e1158dae97730bf47304b9785fa398a562cb751da129c65ba8ed28cff01cc69a457b915615ee269878289672bdc259c8c1096702dc259cbb9096715f4259c169096705942eb448995ee12265628489964a122624484b3896615ee2bd867f8cfe29c656f82f28cff2b9433fcb870cff184c33fc6010cff2bfc33fc67f14e32f0c538cb9714e32c04538c53514e32bac538ca0f07fd15ee57b857b958a15ee259857b95d215ee2bd8a7195be0bca47dce8911f739bc47dcea511f519a65748669899e19a626886698f4e19a6304866994e20c4a2bdcaf70af72c942bdc4890af72b942bdc9ef0af701bc2bdc8c10af7184c2bdc6010af72bfc2bdc67f0af72f0c2bdcb970af719a42bdcb010af714c42bdc4ed0af715ec5e2c367178b12dc5e2c191178b230c2674bc382ca2f0e47982f0964b2c945764b9795ee2e5e569857c958b02dc562c60b158b2e5c562c5d7158b2bdc562cac517872b7c5e1c16315d92eee0c18bbb83320c5a562c0b7158b182c562cb97158b175c562c165158b2bdc562c4b3158b2e1c562c613158b1804562c57d158b2c04562caff158b14d4562caeb158b2eec562c16315892eee2598bbb8c022eee3098bbb816e2eee3058bbb972e2eee2eb8bbb82ca2eee2be8bbb96022eee3078bbb95c22eee5c38bbb95d22eee0b18bbb82ca2eee57b8bbb8b622eee57f8bbb95ca2eee2988bbb831a2eee0218ba08c53216c3144b9789662e5e57f855296c732b45b1c11d172d19a657b86698cd22d8e2568b63862a2d8e484841c8afb2bdc2bec8c10afb15f454748f592120e7a2bec39f0afb242449144b395ee12ce30084b3977612ce1cf84b3921212ce0b484b385e612ce56f84b38d5612ce30984b396c612ce47a84b3895a12ce2ae84b3896615f25e0c18d03952efe4518bbf8ca62efe1408314977b23f45dec41715d52eee1798bbb95be2eee4608bbb8c7e27f2592c6ab164b2e1c592c48916492ee606e8bb9951e2ee631d88a0976b134c2424bb382d61572547ca8f15ed2ebe0418baf810a0ad25b1caf716c72b4c4914a8f95a604aa318c3e10c61064e0c881938326) (ReplayFast.packedGroup 6 0x6e248801b8a1e006e6e6801b92c2006e00c801b8ffa006e698801b87ba006e005801b9a8a006e192801b9ac2006e5c8801b87a6006e1d8801b978a006e376801b9786006e6e3801b9b82006e3fb801b8fe6006e402801b9006006e1af801b86ba006e5cb801b9772006e430801b861e006e5e5801b86b2006e400801b8fda006e6de801b979a006e3af801b875a006e6b4801b83ca1bca007c26b001f2bb4007caf7001f2b5c007cb01001f3e34007c3fd001f1be4007cadd001f3dfc007c7dd001f184c007c601001f2e64007cf1f001f2bfc007c60b001f331c007c60f001f2b84007cb87001f11d4007c469001f006c007c00f0047008c0a1ca2702872ba40a1c73902872b840a1c8ab0287064c0de40239cfe008e716802388fa008e6b480239a7a008e234802388ea008e4b080238cfe008e6a48023978e008e3b180239786008e57280239532008e6af80238ec2008e5e280239b8e008e35a80239bea008e40480238016008e23d80239d56008e576802395c2008e513802395d2008e6e680238e72008e3fb80238046050e40281438ac2050e1af814387ae050e5cb81439a62050e43081439a8a050e6ad81438ebe050e5e681439b86050e3f981439006050e1ae81439772050e18781439796050e1ac81438456050e6d984d2801f006c007c26b001f2bfc007c469001f11d4007c60f001f2b84007c60b001f184c007c601001f02dc007c00f0287289c0a1cae902871ce40a1c8ab0287064c0de402995d200a639c80298c1e00a65708029808e00a65c380298c2600a63008029816e00a62bf80298a1e00a60e88029835a00a6046802995f200a651e802988aa00a601380298052050e1cf81438c42050e311814380de050e182814390ea225a007caf7001f2bb4007cad7001f2c04007c535001f0474007c47d001f2b94007ca99001f11ec007ceab001f11a4007c475001f2584007cd69001f3e34007c3fd001f1be4007cadd001f3dfc007c7dd001f34f4007ccc7001f2b84007ca27001f2ba4007cdcd001f189c007c125001f1554007c84f001f0064007c00f02872df40a1c50f028718d40a1c74b028713a40a1c2dd02870b6c0a1c2a10287155c0a1c5830287050c190c09d0905049671681258cfe04966a48125978e04963b18125978604966af81258ec204965e281259b8e049635a81258fae04962b0812587ae049669881259a8a04966ad81258ebe04965e681259b8604963fd812587da049600581259cfe04963f9812587d604961af8125972e0496430812595ee04965cc81259e3e04961ee8125864a04961e981258de604961d481259b7e04963f6812587d204961ae8125977204961878125979604961ac8125878a04965338db2803709ac00dcaff003711a400dc47500372bb400dcaf700372b5c00dcb01003738b400dc60f00372b8400dc60b0037184c00dc601003702dc00dcaeb003714d400dc12500370b6400dc6350037060c00dc01b0643011c190ca5703a906ae57581ab8cee2caa092c60b024b331c092caeb024b0474092c7d7024b1584092c3d7024b2bfc092caed024b2bdc092cad7024b2c04092c535024b37dc092c26b024b11f4092cd69024b2b94092c469024b11d4092cf8d024b0ff4092c6f9024b2b74092cf7f024b1f74092ca6f024b1aac092c613024b1804092cb99024b3c7c092ce2d024b183c092cae1024b2e1c092c0b7024b20bc092ca27024b2ba4092c627024b006c092c1ab024b276c092c375024b0db4092c4d3024b36cc092c32d024b3a04092c8b3024b060c092cbbb024b18d4092c4e9024b0c8c092c2dd024b0b6c092c013024b0f74092c325024b0494190c03d06430c84215c1b908550cb6580832d95c20cb61968433837a10ce2198bba837b22cc57041ab95c206ae02381ab95d606ae25881ab893e06ae25081ab8afe06ae28781ab91c606ae0e881ab85ba06ae0d581bd811a06f62418026803737dc00dc47d003735a400dcd3d003711a400dc4750037258400dc67f0037352400dcbc700371d8c00dcbc300372bac00dccc70037047400dc7d70037158400dc3d7003734c400dcd450037358400dcb9100372f1400dcdc700372b8400dcaf700372b7400dca270037373400dc7f70037201400dc35f00372e5c00dcae90037189c00dc6b50037202400dc00b00372b5c00dcb01003714d400dc47b00373aac00dcf8d00370ff400dc6f900373dfc00dc7dd00372e6400dcf1f003739fc00dc8610037134c00dc557003736cc00dcdc100371fcc00dc80300370d7400dcbb900370c3c00dcbcb00370d6400dc80100371fb400dcdbd00372f3400dc75f0037356c00dc6ed0037354c00dcd5100370f4c00dc1ef00370c9400dc6350037006c0dec29b0285008e570802388d2008e23a8023944e008e3eb8023804606f665581bd96c606f600c81bd955606f65be81bd837a187a2f8cae50be301ac2f848e38e96238e5d788e394ae074242dc6cb11c513ee23a84fb960213ee5be84fb89f6153a009cae100271554009c84f0027003c009c01316051ac61e586b19d161ac617e86b19d4a1ac200cc01915c10c3e579830f934e0c3e7af830f8a520c3e429830f9cea0c3e30b830f90b60c3a358c37d0d612d5e5d2882e96570acc595c08f05610d8e7918362964b2e0c38e4b17940e133a187c8d10629))))) (q (q (q (ReplayFast.packedGroup 6 0x27a411ecad7047b2c0411ecb8f047b08f4196c8ab065b134c196c4cf065b154c196c57b065b2164196c73f065b2bac196c677065b0abc196c45d065b10c4196c8c7065b0c5c041c08303a508f6223823d816e08f64f4823d862608f6001823d82d208f60b8823d95e608f6580823d95d208f64c0823d89da08f61c5823d878208f652d823d8aae08f6267823d8aa608f62bd823d865a08f611e836d895a0db21f2c6710cb90c3e663830f8fae0c3e2b0830f87ae0c3e039830f9a920c3e5e3830f8ec60c3e5e1830f8d6a0c3e3fe830f80160c3e73f830f9abe0c3e3b0830f978a0c3e6e3830f8fee0c3e402830f86be0c3e5cb830f90c20c3e6d9830f8f060c3e6e0830f8fe60c3e401830f86ba0c3e5dc830f861e0f965e583e586b20f9640083e58fda0f966de83e5979a0f963af83e59ab60f966a283e59a620f961bf83e59a520f9619283e58f2e0f9663d8076860b0c141a843dd87520eda1e7c60903a90e7e5be858a86e306a42a7436d95f60db65a58288865b2c04196c447065b1874196ca0715c10c8e5cc830e86430d44190c3d3060b12241db42ef87ae0bbe2b082ef879e0bbe66382ef8cae01da150c817158909ae19283d2835b28d42424193808e0e3202fc16500bf1aac446401d961e2baa007c01d001f183c007cae1001f003c02fcaf500bf01b402fc60b00bf02dc02fcaff00bf0f8402fc1630bad00d658080358a6a2e12017c0c10a490076007801d95ea007657f801d8c1e0076570801d803a00be572802f891617c200ec193003b2bfc00ec0b7003b183c00ecb87003b003c00ecaf5003b2bdc00ec1bd003b2c0400ecae1003b06b400ec47b003b111c00ec06d003b182c00ec4c1003b132400ec36b003b0dc400ec9cb003b18c400ec57f003b017c00ec01d005f00d4017c043005d06f657681bd8d5606f656b8ab8803b007457041ad837a2bb20c9c00f03272bd40c9caff0327183c0c9cae103272e1c0c9c613032718040c9cae903272bb40c9caf703271aac0c9c1ad032716c40c9c447032711ec0c9c4c1032708740c9cb0103272b5c0c9c0dd03250876223821d940e133a0e2c28d0af506f635585b0835b2b940d6c18d0f45064e57b819386ee064e1b781938326107200ec4a1003b15fc00ec01d1605064e48c8af2824b2bac092c1250565050e2548143887a050e2ba8143838a1c92014c4cf0815006e23f855c801f003c00dc16300372bfc00dc26b0037003c00dc02900370bd400dc2cb00372bdc00dc88d00371aac00d402995fe00a600780298052050e135814389ae050e57481438e72050e5c38143882a15ea014c63d00532bfc014c00f00532bac014c26b0053050c014c2f500530b2c00dcb0100372bdc00dc60f00372b8400dc6130037180400dc88d0037111c00dc01b005300a40c9c37703272c9c0c9ca630327130c0c9c3e50327133c0c9c1830701050e16082f4824b08dc18940ed960203b623a80ed88d218d2014c02915ed0236158808d811e17e2014cad71245006e57b801b8d56006e56b801a801f003c223402789d2009e2758027882e284a011cb250e350066572801988fa17c2007caed001f2bdc007c6ab001f09ac007c60f001f2b84007c613001f1804007c00f0033010c00cc01900471304011c4c900470ddc011c01b00472c04011c57f0395006e57b801b81ba006e491801b91ea228a00cc60f00332b8400ccaed0033003c00cc04300332e1c00ccaf700331aac00cc72b00332bfc00cc469003311d400ccaed0033289c00ccae900332ae400cc59900332ac4580400f95ee003e576800f95fe003e135800f8c16003e663800f8c1e003e570800f970e003e309800f8c02003e56b800f9602003e00780198be2006600d80198032008e01180278fca009e58b8ae88047183c011cae100472bb4011cad700472c04011c6ab00472e1c011c82f00471cb4011c7310047218c011c4c900472c5c011c49100472ba4011c4cf00471ce4011c02900471c242bd401995da006657b801995ba006656b80199602006626780198032008e16c80238fca008e47e802395d2008e58c80238c76008e07687a680332b8400cc5f100332bdc00cc4cf00332a6400ccf8d00330ff400ccaed00332b5c00cc6f900332b7400ccf7f00331f7400ccb01003334f400cc6ab003320bc00cc4c900332c5c00cc4910033143c00ccae90033258400cc01900471ce4011c57b00471bd4011c023004f1574013c4f91191008e38580239ad2008e38380238e12008e57480238c4e008e6e6802395ee008e57980239176008e576802382d2008e1f080238d2e008e755802385de008e08e81248037183c00dc26b0037003c00dcf8d00370ff400dcaed00372bdc00dcad700371be400dcadd00373dfc00dc7dd00372c0400dcaff0037182c00dccc70037184c00dc601003702dc00dcaeb003713e400dc53500370f6c00dc3df00370f8400dc21d00373aac00dc4d30037133c00dcdb30037006c011cae10047011c011c4c900471244011c57f0047143c011c1d10047231c011c08d0047022c011c2af004704bc013401b95da006e57b801b899e006e56b801b9602006e575801b823a006e6fb801b9732006e78f801b9c5a006e73f801b9a7a006e3eb801b8ac2006e1eb801b80e6006e6a4801b978e006e00f801b95c2006e264801b962e) (ReplayFast.packedGroup 6 0x2bd40dfc38b037f1ab40dfc83d037f042c0dfc89b037f013c0dfc889037f07040dfc23b037f21c40dfc1bf16090be60b488a08287010c0a1423d89a219da0e2c0dd136d034601f80d181a2042a0b0c68f02c31c0c3c14021807e008608280218042073205ccaf3017302e40b0c04d02c30be42324139876a04e61dd8676823b0cbc08ec043023b0eec35340b995e602e60268330813b1c2c3d24091973e1072041cc79010731ec041c97f010729ac382405d934601760018b98806f017401bcaed006f2bdc01bcad7006f2c0401bcadd006f2bfc01bc447006f04e401bcb43006f00dc041c7a901072ba4041c63b010703e4041c4cf010718242d4403d864a0c8201bc447006f00dc01ec191007b2dfc01ecae1007b010c0e5403795da00de57b803795ba00de56b8037960200de57f803780ba00de09c8037968600de0e28037806e00f627c803d948e00f6575803d9156216201bc00f006f2bb401bcaf7006f2e3c01bcadd006f2b5c01bcb01006f2bfc01bc05d006f04e401bcb43006f071401bcf8d006f3dfc01bc3fd006f1be401bc7dd006f324c01bc4d3006f15ec01bc73f006f134401bc8ab006f2bb401bc859006f2bac01bc11d006f37dc01bc777006f154401bc47d006f35a401bc47b006f3aac01bcaf5006f11d401bc447006f34f401bcf1f006f057401bc161006f2c0401bce2d006f02dc01bc083006f0f0401bc3b5006f0ef401bc513006f03e401bc037007b19dc01ec2b3007b2bcc01ec0b9007b0abc01ec2d7007b22ec01ec9a3007b119401ec4c3007b073401ecdcd007b160c01ec089007b0fcc01ec09d007b2df401ec8a5007b06e401ec257007b1a0401ec03d061d020e5758083888e020e4d780838a4a020e5be808389d6020e33b8083855e020e0448082806f2bac01bc447006f057401bc161006f2c0401bc3b5006f144c01bc0f9006f039c01bc313006f19dc01bc0a5006f0abc01bc091006f00dc11ec74b047b073411ec465047b293c0d841c5888e071657481c5838a08f631d823d832208f607c832c82732bb409ccaf702732b7409cc4470273017409ccf8d02733dfc09ccad702730ff409cc6f902731f7409ccaff02732c0409cc129027304e411ec23d06470644191cb7f06472b84191c043039508760a48b188273003c09cc3e102730f6c09cc3df027304dc09cc44702730f2409cc557027304a409cccab027304e410eccc7043b38b410ecaed043b324c10ec7a9043b1dbc10ecae9043b36cc10ec0d7043b13b410ec63b043b28cc10ec3b5043b03e410ec313043b0874191cd6906471e14191c5cd0991087669e821d8fae08762b0821d87ae0876039821d9a9208765e3821d95d20876227821d9a6208766a2821d9ac208761d8821d978608766e2821d803e08766e7821d8fee08761f6821d8016087673f821d80ee0876192821d87a60876376821d875e08765e2821d9b8208763f9821d87d608761af821d972e0876430821d80060876755821d95ea087678f821d8ebe08765e6821d9b7a08763f6821d878a08761f4821d86b208761ae821d979608765dc821d8646087630e821d843a2b821b6caeb06db0b5c092423d960208f657f823d86da08f21e4cae5079311f41e4c785079310c41e4c92d04150db6223836d95fe0db62ab836d91560db6269836d899e0db62a9836d8af60db6242836d8e7e0db6157836d89920db6287836d88c6020a11ec447047b2c0411ec1c5047b11a411ec491099108be09782ae80bb2bb402ecaf700bb2bfc02ec22f00bb11f402ecadd00bb2b5c02ecb0100bb111c02ec78500bb10c402ec4c900bb24b402ec5cd00bb010c02ecae100bb2dfc02ec2df00bb2ba402ec7a900bb08f402e42df899e230a117caed045f2bdc117cadd045f2b5c117c447045f08bc16fc2df06db06441b6cb7f06db2b841b6c04303950cb626783ce85bf003c16fc44705bf02dc16fc9e905bf2bfc16fcb0105bf017416fc7a905bf206c16fc75705bf202c16fcae905bf13b416fc02f05bf0b7c196c55d065b14cc196cb59065b0f9418942df95ca0b7e23f82df8d1a0f2202ecaff00bb2c0402ecb4300bb003c02ec44700bb02dc02ec9e900bb071402ec8ab00bb134c02ec4cf00bb134402ec57b00bb216402ec73f00bb2bac02ec53500bb249c02ec67700bb0acc02ec61500bb2cbc02ec79300bb053402ec2dd00bb2b8402ec46500bb144c02ec5a900bb017416fca4f0985071657481c589da071631d81c5899e07162bd81c58c1207160e282df85ae0b7e4eb82df95d60b7e3a28b46845f2bb4117caf7045f2b74117c00f045f111c117c0b7045f27a4117caff045f2e3c117c3db045f0f7c117c313045f08bc16fc76705bf2dfc16fc7a505bf2b8416fc82f05bf010c16fc2d905bf283416fc0a905bf2ba416fc7e505bf1664159422f95da08be57b822f801e08be05b822f95fe08be1ed822f87be08be1f0822f95ea08be0b8822f95e608be1a9822f82d208be572822f8aae08be11e822f8f5208be40d822f95d208be4c0822f871608be1e0822f821608be027822f808608be213822f95c208be4f9822f93ce08be5c1822f907a08be38e822f8b3608be434822f90e208be11782df85be0c6211ecaed047b2bdc11ecaff047b0f8411ecaf5047b0f7c11ec3db047b2b7411ec00f047b111c11ec0b7047b)) (q (ReplayFast.packedGroup 6 0x220e0378366825304a4441c5530bf121e663c887998f621e6535896c90eb2bb443ac6a50e5503de07b887581fa2aea439caf510e70ddc439cbad10e7130c439c42708c920d62ab883490d7100c435c83710d70b2c25a486395ca218e1b388638656212242ac6090ae9213e1c5884f93b22d6a41ac169106b109441a484b826a1572290c3db0a41210629888418a660692300c0430c0120d6579883588961fc23f3c3770b5d0bf61e582fc87a31aac1e8c7bb0e550ca63f3832886cb0f441b2c85509490ca636d832885db2b94176caf305db0bb41b2c7b906c90bb657982ed93760bb2419c6ab157d047e4958b0081b71f5c06dc55b01b732b406dccab01b7047c06d452f9b8214be6ad852f900a14be3f9852f907e14be1af852f900614ba415cd5b10571bb4415ca7510572584135481786de133225ac16305e9009e0138aea830b06540c2c185099111ae0c0846483d72c040f5c50f03d707ac25a40b988b202e657980b9877a02e62d180b988d602e23b1c03f0201189e576862782ca189e313832a88470fe4211c76308473c8c211c4d907ef26ac1fbc42307ed03ce07982b2902b0ddc44343bf877e22b21f9c3f3102b000c25640c38296030e06185d68ecb2b943b2c417042904ce0998ae08193032408347638eca21021fbc3f717910ec65e383b0806700cc3b147af978e1d8a039c0731a9519fe0398d4886ff19fc6a44325864a0dfa1fdc3fb14e10fe61fc8ac487630ec45e147638ec62f0a1d7c3af17891d863b08bc48f2f2b8c3cbc117028d07b622e81ec8ebf0d6c58944b389662baa0abc15715c91d661218b4881e703cc5804565923a15923a5cac915ed10ae56b842a8b0f174c2c3460f8c1e2bb20aec15d15c5037e06f840e8e9311c45c043e387c62b9a246c60509191cd65a88afe84b7064412d437986ee0de2257c8ab095d0f261e48ae8856f0adc57545438a862bb2392cafb160105060a08ae28e2f1874425470f836a21e2385cd530e1707a46a8431f95e60c7e740831f863e23ea384c22311d51c1e7468707934e3a021d6c3ad17991c160b2870582c61a6a294c12f05610d8e74f8363902e0d8e56283639d460d8e415836394e20d8e29483639ebe0d8a374cb010dd32914374c9770a6d1a3e4158a7086bf0d7c5cb46838682185a254c4a90d072e84341c4410e4910ae355842b8f5e10aa32fcae90cbf182432fc9d1062d10ae3f78836876719dc15c40d581aa263a1aecd3d06bb324c1aecd6906bb2b941aecae906bb373c1aec0d706bb113c1ae40ab81560ece02683b388560ece05383b28cb702d41c5437d90660df61be865b933a3a8a295caf50a573ab4295463d8e862baa319caf70c672564319c8b70839161e03785878bb2161e4418af4815b1c34056c709015b2b84056c5870b2d02ae05580ad815a18ce05a8970865b31e4196c63318f506c60d8832c8c630f2c318c2fd0c633a2c318cea10c633a6c318caaf0c632054318cac50c632f2454e43018d921c3a17fc2ff06030c042f4462995ca18a638b862996f61c6a313cb9b1059188e49e862392860c521b2c6c506c90bb61768af28ac305a4341403d80ee00f2051c0a30ac10ade08c82b783c20ada2a0c0dd15ed0f763c4831487a72bdc1e9c3c107a70ef41e9cb7111410d66192835986b20f4e1e983dd97960f7637983dd9cea0f72259c4170967150418b415d82ba12ca2a0c541056904ce0228a0481ff03fc099c133028d08a61148ae88ac30ed44c0434386862bda2a1c39b0a872e2c416434392320d6a19dcaf506773ab419dc9950c2d06c674b81b19d2a06c61a081b1868606c619d81b087af15841eb42ed918a0bb62a182ed85da1886439862196ee21aa295c33f0c2d0cd64e1833486c714ac1b1ce9b06c729bc1b1c81506c71f741b1cbc906c720d41b1c6f906c713641b1cf8f06c725741b143dd87ba1ac2309c1c305110d76579835d9bea0d7633f835d9a920d765e3835d95d60d7654c835d9abe0d761d8835d97860d766e2835d8fee0d76402835d86be0d765cb835d8ab60d762b0835d87ae0d76698835d9a8a0d766ad835d875e0d765e2835d9b820d763f9835d90060d761ae86139772184e4d38613803e184e3fe86138016184e73f861390c2184e115861386b2184e5e586139cea184e35886139d12184e1a886139d4a184e1db861386fa184e1d486138de6184e1e98613864a184e03b8613995a184e65586138cbe184e32d873483fb2c040fec1fd12d106fe1a981be86c70fd41b1c3630eb118063008ae08c1f1ec45614601809a1806027860196d218064738af28be72b7c57b45cd8e66173657285cd80d617ca182c30505c10f761ee83508b6318a418a40d995da03663db839a810731e4041cc7b01070364041457d8afa2bd22c1c7490565055e03581568aff14ec4d4415795ca055e0c681578086055e2aa815782ae07522aac043178112c60b284b182c61caa241c4ef00c911564828064887b1ba45724433839a10ce0e58433831e1822218c263083910ae49b842b819625c220ac16315d9102e576840b8fde102e3d4872a87cb07bc18b43c9850e0f265a98288865b16a4196c0e5051d0c8e02183238c3e0c861428104861f00fc187c1b3039907061a982f8837f2b840dfc169037f0f840dfc3db037f0f7c0dfc425037f0be40dfc99b037f) (q (ReplayFast.packedGroup 6 0x16e6b4805b95ca016e54c805b8066016e6e2805b9b9e016e3fb805b900a016e1af805b95d2016e227805b86fe016e6af805b8ec2016e6e0805b8fe6016e401805b9212016e73c805b9cea016e747805b9cfe016e744805b9d4a016e06b805b80ee016e135805b8de6016e1d4805b876e016e1a8805b85fa016e750805b87f6016e4ae805b9e3e016e00f805b9012016e005805b8ffe016e358805b90ce016e1df805b95e6016e2ad805b85de016e698805b9a8a016e6ad805b8086016e074805b95c2016e0dd805b95ea016e756805b8a56016e150805b8c62016e189805b90a2016e1a0805b9e46016e304805b9536016e144805b9e42016e02d82d387ea0b4e1d282d393560b4e1ab876a83772bcc0ddcae50377008c0ddc83d037717640ddc6dd03770d9c0ddc3b9037727cc0ddc1bb05a70d94169c2d30b5b21c42d6c5ad111728fc445c9cd11172564445c88b113909ce5748273843a09ce2a782738c1209ce3d38273872609ce071827381d209ce04282728a7f14fc5b3c7e516cf2e3c417450d95ae143232dc1010cb7196c08146f58b92051a155c64505570aac10746df8dea2162103c2070dbf11c436f4641809e1906320810085332c0414cc6b70533280414c4a6b8f4a2c6249dcaff12771cac49dc2d91277233449dc599034919ee037867a865f22ac197caff065f2224197cb13065f0cbc24a467189e629aa013c2d9004f23f4013c671004f009c49d4b638b92249a5afc9470e9d2d6e097820e96af22ac5abc4d30f0120d657f8835906a15720b6c1cb02db07340b6c16d0c112d4e0b4855c89bb13743bf4b5195ae2d465758b518fd62d4610d8064969711d45a5c6090b512d262678b4989a62d264558b498a622d2629a8b498c122d265758b4987321e0226ec73d01b90ece20783b38a9e0ece26e83b388c60ece04583b2842b2bac10ac54f042b22dc10ac1db042b2ebc10ac12f04292cce2488b3389322c92338caeb0ce313d4338c6770ce12cae0b48b2b87c22cae2f588a2964f2c04593c73b164f1cf4593c5c317452c965728b25925a106258cc8ab1633134c3bd4b1796ae100a589c8ab1627134c4954b0f8f4e2c3e3268b0a8a5b0b642964b0789a61e0257dc4f31779008e0118ae495f3106457cc1a115c12b2616c8ac9858220ba562cb3302892afe06e8abf8bc21072191c44706452af67af8abd91f22af64298abd8fba2af642b8abd8a1e2af655e8abf89962afe1bb83c287cb07cc1f247d3888e1f4e57487d389921f4e24887d38a1e1f4e46187d388ca1f4e30487d3810a1f4e0748b4686eb0dd43e94a71832229c60c5877a939327245384ab9816e2ae6059877a9563239443e4aaf8e7a2abe30386fa8c57010c315c0a90c5718ac3bc41b5888e06d630f81b5836a2abe0d48aaf96fa2bfa555c61d01b92a765d781d294e32b94538c92d08f117fe05b85ff81c217fa537c4c914df05dc5334a6b925a230a533cae514cf082c533c20f14cf11744964a5b892a2baa114cae904530e2c114c31304531834114c2290f0526a623e8afe84ab183412ac25505150cc6045828a85f72c0417dc3fd0b15011e5798047808e0bee17d833088d71304235c4c308d705b4235467195d619c627986718ce226a620b89a886e32c041b8c4ed06e31e541b8c3710519232629a88c893c7278c5704a4f9612040a51ec191147b1b2451ec78b1101284e07483c893cb0efc34846618c120f222edc7cb0bb7176c0e9405985b2016647e80598fd601662928059805e016602c86618cc22792503c8fd10ed28160b88a05887e117a23ccae508f3082c23cc4790ec906860c381a183420c5a4fdc19113f7062c37d49db8322276e0c583a68bb72b942edc20b0bb7121c2ed49d58b922602197c889065f02dc197c00f065f2dfc197c32f15c122e62cf88b984a622e2104c06f041308241b349d1825e274610082b084ab09543c1498f8f6a263e026898f931e2ca21d3c7a9074d26a65a982b0840b08140e940d581aa2ba24d2c5ef134b02c44d2c14b134b175c4d2c111023919d633a8ae88cb31b24221452b95ea14ae19f852b9d5a14ae41f852b9b8614ae3f9852b87d614ae1af852b90c214ae6de852b8fda14ae401852b878a14ae484852b8c4a14ae4d3852b8a56196673a86599d46196643386598d1e19661d48658933b22ac3be443b88762ba24c7c7a9131f07344c7c28515d126160c881ca8c431884579497f95d625de47e8b0692e31c0c57540f781ee160a4a7c94f12e325344b8c40912e30b5c580496d919625b609a896d8ee2051a246c48d139d21d63f288758e7221d643a855e92571ce43c04883910624ae2e98366830b061446148f58976230a392cae50e4b054447a44bf897e1c92338caeb0ce313cc338c4f50ce3105c4c244fb8ce21e5a0d5cb0103572bac0d5c3fd03570b5c0d543fd96020ff629a83fd85ae13ea08fc11f07f90d8e1b183fc91f72de41fe46f98df20ff242bc85707f923d623684188707088c1c148eb866e2392473c1d311cf072c473c09913f5196632c863088471a3c211cea1084503fe6af83b0819303fc064caa10193032418944238ed6108a471c9a515e922de046854e91670efc40a48ad90ba2bd244bc3bf112f2d7c4ea488995ce222657f84d2882b2d9c20ac7330829220e09a8883910605121cfc4e9073d) (ReplayFast.packedGroup 6 0x134410acae5042b055c10acae1042b08541a5c0b706971d5c1a5c607069718741a5c141069705c41a5caf506972bcc1a5c8c1069720f41a5c26d069705a41a5c3db069727641a5c9d50697042c1a5c3bf06970f4c1a5c04f069721c41a5c26306970c541a5c28106970a44285426d816e09b657f826d8aba09b627d89b4842b222410ac035042b0e6c10ac7a9042b2bfc10acae9042b2bdc10ac82d042b1a9410ac4d1042b150c10ac157042b04c410acae1042b2b9410ac165042b133c10ac8ab042b022c10ac169042b0f6c10ac3e1042b276410ac0ab042b172410ac313042b275410acaf5042b2bcc10ac10b042b000c10ac3bf042b0f4c10ac8c1042b20f410ac04f042b21f410ac839042b21c410ac263042b0c5410aca1d04d9022e444808b8f52022e574808b8262022e0b2808b95fe022e2ae808b8836022e04582158a72085609a82158ce208562198215828e085607a852482630ed4467412b911204ae3d4812b95d204ae57f812b8a4204ae298812b89da04ae30c88ee82532bdc094c8c502532224094c7a902532ba4094c3bb02530f0c094c9e5025303e4094c3130253254c094c4330253000c094c6230253067c4564125870e049610f80f38e8617ea045c88901170594045caff01170e2c045c5c90117042c045c141011719ec045c79701172bd4045c69d01171d54285403595fe00d6444803585b200d610a8035811600d62238035900e00d604e8035915600d62688035963200d62bd803592f200d6007803581e600d63f280358b3200d63f780358e7e00d62fe803595d600d62ae8035856600d608a8035825200d6098803481e7022c079c80701e70854079c88901e7111c079c09d01e72bfc079caf701e71ccc079c81101e7203c079c4d301e722ac079c77701e715ec079cb1901e71bac079c37701e70b64079cae901e703cc092c55d024b20d4092c371024b05a4092c251025503ce57480f395fe03ce04580f3842a03ce39980f3888e03ce40880f3901e03ce40380f389a203ce26780f3899203ce46580f3927603ce1c580f3874a03ce47e80f3869603ce58080f38c9a2baa045c21501170b64045caf701172bfc045c8890117133c045c4d10117022c079cadf01e72b5c079c80b01e700dc079cb1901e72d5c079c19101e71b24079cae101e7111c079c04301e7073c079c12501e72ba4079c7e501e71664079c73f01e7295c07941259602049616c812596920dc2045caff01171344045c8ab01170854045c2d901172bdc045c8890117022c092c7a9024b1f94092c599024b1fbc092c627024b100c092c979024b1574092c6ab024b1a94092c3db024b0494293c57b0a4f1b24293cae10a4f010c293c11d0a4f28342fc412595d6049626881259112049639f81258bfa04961598125822a00d6064803481172bfc045c4d10117133c045c2d901172ba4045c5ad01171574045c3db01172764045c08b024b0494293c3b50a4f13d4293c4470a49022e16c808b8fd6022e47e808b8a4e022e145808b8116153a2d6cae90b5b2bfc2d6c4d10b5b133c2d6c2d90b5b232c2d6c8cd0b5b0e2c2d6c5ad0b8f2bac2e3c5350b8f2c3c58045ad95fe16b646585ad919a16b616c85ad91fa06922bbc1390aef0ed437a452982d214a61df8529912e1fc210acae5042b0b6410acaff042b14a410ac7e5042b166410ac7ef042b157410ac3df042b133c10ac027042914a657f852995d214a62bb852995d614a6267852989a214a6427852995d614a6574852995ca14a616c852995fe14a62d68529961e14a60a885298a7614a639a852983c614a629489c88b5b2c042d6c4ed0b5b14d42d6cb33081d16261df8589876a16261dd85898b1217022bbcae90aef0b642bbcaff0aef1fac2bbc8fd0aef2c042bbc5210aef18642bbc59d0aef133c2bbc21d0c1113fe0b7860886e3133c1b8436595ca0d9623d836595ea0d96234836588fe0d96398836582860d9657083658d920d962ec83658e2a0d962bb836589fe0d96579836590b60d9227fc04d09ff112c0b6436595e60d9648b8365934202d636e80b595e602d61b280b591ca1882053c0a7016b02d427f45a786ee169e46284c08a572cfc594445595e6115658084558fd6115656b84558086115657084558c8e11562958455921e1152295cad70a571074295c52b110d0d7673f835d9b9e0d766b4835d95ca0d766d9835d9a7a0d76574835d889e0d76575835d81ae0d763da835d99260d762ad835d85de0d76698835d9a8a0d76115835d8c4a0d76455835d96020d764ae835d95ae0d766fa835d95320d76019835d9b8a0d763fb835d900a0d761af835d803e0d76404835d80160d761bf835d9abe0d763b0835d9b820d763f9835d90060d76484835d9cf20d763ff835d86ee0d76223835d813a0d76399835d9ebe0d76396835d8e620d767bf835d877e0d76459835d87860d7678f835d8a560d76546835d832e0d7647d835d9d2a0d761ae85a78d86169e66385a78e963ab2295c95b0a572b5c295caf30a5718cc295c04f0a57010c295cae10a57191c295c0910a570374295c2530a57210c295c5c70a5722c42d343b996020ee657483b99efe0ee628983b996da0ee647d83b9951a0ee63048ac6874b2ba41d2caff074b19ac1d2c4cf0fa50b4e42282d3855a1eca0ddcaff037718640ddc5c90215)))) (q (q (ReplayFast.packedGroup 6 0x4a62e48129825204ae0958215842a0bbe0b282ef905a0bbe29482ef8a4a0bbe31d82ef96520bbe08282d389de115210ac5c9042b18ac10ac9e3021504ae574812b95ca04ae533812b82a2022a094c06f025304dc094c69d0215036e57f80db9112036e0c880db947a1d1a02bcaff00af016c02bc4c100af0ddc02bc4c900af2bac02bc4cf00af222402bc4d300af22ac02bcaf700af38b402bcf8d00af157402bc8d300af04a402bc7b500af1ea402bc46500af0e9402bcae900af013402bc18500af064402bc77d00af1d1402bc08b00af2b9402bc05701b7206406dc35d01b7149406dc4ef08a9015e71680579bea015e6e780579112015e57f805789a6015e6d980579a7a015e02d805791a6015e267805792c2015e1bf805795d6015e649805789a2015e574805781b6015e06b805785de015e69880579a8a015e6b080578762015e6e280578fee015e402805786be015e264805788ca015e026805795e6015e04580579ad2015e3b080579b82015e3f980579006015e4848057934e015e73f805795ca015e11580578c4a015e73a80579d12015e7528057803e015e3fe80578016015e430805786fa015e54c80579156015e021805795c2015e2ae8057830a015e0c880578c8e015e098805780ae04ae1d2812b883604ae260812b86ee04ae7af812b806a04ae57b812b9f1a04ae416812b82ca04ae352812b998e04ae135812b8de604ae1d4812b876e04ae1a8812b85fa04ae1dc812b8a4a04ae4ea812b853204ae002812b910604ae2f082d282532bfc094c4cf02532224094cb1902532c4c094c19102530614574411792da157202dc44700b72bac02dc88900b72bfc02dc4d300b722ac02dc05b022f173408bcae1022f045c094cae902531ea4094c85902532dfc589411780b6045e2e6811795c2045e399811795d6045e57f811789a2045e26781179112045e26981179156045e01a811795ee045e0948117816e045e007811796fe045e30381178c3a045e42c8117822e04ae0b4812b87b604ae2a9812b87c204ae4ec812b95ea04ae460812b8256085640c82158eae08565958215977e085632982159252142a095c13102572b94095c8ab02572224095c4b102571e0c095c9d50257042c095c7450257144c095c3d30257022c095c28902570374095c4ad0257070c25f41179156045e444811795fe045e269811795d6045e02d81178b9a045e57081178252045e5bf811790b2045e30e81178c0e045e30a8117801e045e05b81178262045e399811795ca045e2688117899e045e01a811795ee045e2ae81178836045e47a81178256045e40c81178eae045e13681178a16045e08b82158c8a085603a821595ea085610a83718c760d2e292834b89de07f210ac41b042b0efc10ac0f9042b23fc10ac433042b14c40fe412b95fe04ae268812b911204ae269812b915604ae57b812b896204ae2af812b92da04ae4ea812b828e04ae3a2812b871604ae289812b8c261a9a094caff025304c4094c5cd02532b84094c4d1025300d4094caf702532224094c12902571574095c3db02570f84095c5c902570c4c095caf50257000c095c12b042b206410acb2b042b17b410ac3bf042b18ec10ac525042b263c10acb01042b2774579412b95ee04ae460812b95fe04ae268812b899e04ae455812b911204ae258812b8e5604ae257812b894604ae58c812b8d5604ae22f812b839604ae461812b8da604ae4ea812b95e604ae004812b863204ae1df812b937621f2094caff025304c4094c73302532b94094c4d10253133c094c8890253134c094c8ab025323d4094c191025329c4094c9db02531df4094c7b502532064094c745025304ac094cb010253022c094c5390253067c094c38b02531724094c85d0253083c094caf5025301bc094c69d0253042c094c10502530ef4094c12915e5022e304808b8ce2022e219808b958e149202dcaff00b7134402dc03500b72bdc02dc88900b70e6c02dc82d00b7150c02dc7a900b7059402dcae900b704c402dc21500b7022c02dc05b06971d5c136408b95fe022e0b4808b87b6022e1f0808b93b2022e2e4808b95ea022e085808b93de109a02dcaeb00b7222402dc8ab00b700d402dc39b00b7085402dca8b00b72bfc02dc4d300b71df402dc74500b738b402dcdf500b71ea402dcdcf00b736cc02dcd3d00b72ba402dc44f00b72bdc02dc82d00b71a9402dccc700b7134402dc54300b7324c02dc0db00b70f5c02dcd3100b7351402dc0d700b704c402dc92100b701dc02dc4cf00b720ac02dc26b00b72a6402dc6f300b70eb402dcdbd00b71fb402dc80100b7189402dc16500b7269402dcae100b73dfc02dcf8d00b7157402dc08b00b7106c02dc12b00b7196402dcb0100b7215c02dcaf500b71f7402dc05b069714e41a5c1350697220c1a5c6090697051c1a5c587069727b41a5c1cd069703841a5c8f106971adc144405b91b2016e57f805b89a2016e490805b95ee016e352805b998e016e444805b8f52016e574805b9a7a016e649805b8d5a016e34f805b82ca016e6fa805b95d6016e269805b9b66016e267805b9c5a016e055805b8b92016e4ea805b974e016e579805b8a26016e462805a842b2bfc10ac889042b00d410ac39b042b1ea410acae9042b04c410acaf7042b20b410ac6a5042b059410ac543042b) (ReplayFast.packedGroup 6 0x1e602d807995ca01e65458079934a01e638d807995c201e637282ec80b711c402dc43300b7230c02dc0f500b7080c2eb4059890e01662388670807700d401dcaf700772bfc01dc2d900771f9401dc7eb007723f401dc05900772c0401dc5250077155c01dc551007705ac01dc3bd007725dc01dc40f00772bcc01dc1810077268401dc66900771e9c01dc3ef0077039c01dc0e300772cdc1e1403595ee00d657f8035911200d62678035806a00ee56f803b95ae00ee01b803b888e00ee01d805b80b601e657480798f5201e606d8b1880b72c0402dcaff00b714d402dc52100b7134402dc4cf00b7222402dc84f00b704c402dc66b00b70db402dc2d700b713b402dc05700b70ecc143403b911200ee57f803b806a00ee57b803b95be00ee01b803b95d600ee02b803b80762ba202bc7a9162500ee57b803b806a00ee56f803b95fe00ee56b803b960200ee267803b89a600ee455803b8cd600ee06d803b90b21f4a01ac447006b222401acaf7006b00d401dc0870077015c01dcaff0077134401dc4cf0077134c01dc8ab0077016c01dc16900770f6c01dc55300770f8401dc09900772ba401dc7a900770e6c01dc4b100771dc401dca0500772bcc01dc353007701e401dc52500770cbc01dc779007700ec03dcae100f7012403dc03f00f701ec04ac0d3012b13c404ac979012b10fc20c407b95ea01ee579807b907a01ee01d807b809e01ee277807b8cee01ee2e4807b862601ee061807b820e01ee037807b818e01ee066807b80aa01ee2c1807b92ae01ee3cf807b8e4601ee157807b812a01ee113807b83da01ee46e807b943601ee17b886e80f3222403cc7a900f32bd403ccaff00f3134403cc4cf00f3134c03cc8ab00f30efc03cc3b500f304e403cc3d300f3172403cc31300f3030c03cc00300f301bc03cc0a500f3132403cc4c100f3036c03cc09f00f300e403cc77b00f3216403cc78300f30de403cc12900f31cfc03cc37b00f30abc03cc07b00f300c403cc20100f3117403cc8c700f3187c03c40a595e6029657a80a595ee02962e680a595c2029641e80a592ae029642380a59436029643e80a58c4202964c280a584c61f1204ccaff0133016c04cc3db013305a404cc88901332bdc04cc0350133021c04cc0570133134404cc84f013304c404cc5c901330c4c04cc00301330264052c165014b0294086c63b021b2ca4086cb01021b2bcc086c9b7021b277421240a5877e02962f6852881332bfc04cc3e101332bd404cc55301330f6c04cc1690133222404ccaf70133021c04cc4d1013322ac04cc981013324dc04cc10b01330efc04cc51301330f4c04ccaf30133013c04cc0430133109404cc96f0133253c04ccae1013320f404cc8710133098c04cc315013318741a240878f6a021e355872a80b7015c02dcaff00b7157402dc53500b72c0402dc53b00b714f402dc4d100b7133c02dc8ab00b700d402dcaf700b7222402dc05b010f2ba4043c7a9010f06f4043c4b1010f1dc4043c577010f2d8c043c525010f034c043c4f1010f25e4592405b80ae016e57f805b8aba016e29a805b9602016e29d805b8a7a016e268805b899e016e01a805b95ee016e444805b909e016e098805b8cee016e2e4805b8626016e11b805b814a016e02d808782ca021e20580879186021e3048087810e026658583c880b7249c02dc6a500b7199402dc40b00b7041c02dc5130cc1015e223805780b6015e575805795fe015e2688057899e015e444805789a6015e4558057806a015e57b80578982015e1bb805781b6015e42c805795d2015e098805780ae02660078099813204360b4810d87b604362a9810d87c20436189810d95ea0436001810d821a049e093812b82ca04ae41a812b8a5204ae329812b84a204ae292812b8c76120a093c313024f000c093c889024f003c093c0b7024f2ba4093c62b024f2604093cae1024f1f4c093412995ee04a657f8129911204a6572812982ae04a63a3812982fe04a657081298a1e049e30e8a7c821b0f4c086c8a3021b05944ea40999112026604c810d80ae04363ab810d95fe0436455810d89a60436575810d899e043602d810d81b6043642c810d95d20436098810d89920436268810d806a043657b810d8aba0436469810d874a0436136810d88360436513810d88ca0436570810d81f2043630e834a8133222404cc0570133003c04cc0b701332bfc04cc8ab0133134c04ccaeb0133133c04cc05b0133036c04cc85901332ba404cc1310133132404cc4d1013300d404ccaf701330e6c04cc4b101331cac04cc78301331a7c04cc74501330264086c169021b0f6c086c3e1021b2764086c981021b24dc086c10b021b0efc086c513021b2bcc086c289021b118c086c10d024f1cb4093c427024f18ac093c70d037d04360e1821281332bac04cc88901331d1404ccaf701331dc404ccae901332bfc04cc4c90133134404cc55d0133234c04cc96d0133051c04cc41b01330e2c04cc3130133260404cc10d0133159c04cc51301330e8404cc289013321dc04cc12701330264094c2e505c5015e57f80579156015e444805789a6015e5758057899e015e02d805781b6015e42c805795d2015e09880578982015e1bb8057806a015e57b805780ae04a61ed812987c204a657a81298ef604a63be81298f6a04a63a2812993b2)) (q (ReplayFast.packedGroup 6 0x2560f986e0810f097c043c261159501e63738a16807739e438340378e7200de574803785920e6201acaf7006b009c01acadd006b222401ac7b7006b2bfc01ac8ab006b147c01ac4cf006b134401ac035006f0f4401bc4b1006f00dc01dc0b7007725e401dc25b0077176c01dc8f5007704ec2ae403795ee00de56e8037911200de3db803795fe00de0838037930200de4ec8116806b009c01ac515006b2bfc01ac4d1006b133c01ac035006f2bdc01bcadd006f222401bc7b7006f0b6401bc80f006f00dc01dc03b00f3064403cc0db00f32a2c03cc8f500f3082c03cc55d00f304dc03cc5650bd900ee455803b8af600ee3ca8254806f2bfc01bc9d9006f0e2c01bc8cb0ab900d657b8035804e00d656e8035911200d63db8035958200d606c8035865600d644480358f6e00d657f8035915600d626980358a3e00d626880358a2a00d601a803795d600de4278037820600de0838037816e00de2ff80378f2a1e0201acaff006b222401ac7e5006b1fac01acb01006b148401ac65b006b17fc4c04027888e009e01a802795ee009e57f80279112009e03c8027804e00de56f803795ae00de5c78037806e00ee23e803b88ea00ee234803b95ca00ee01d8087810e025657480958f520256535882e810f2224043caff010f1344043cb01010f14d4043c131010f06ac043c3fd010f0b5c043c4ed010f06a4043c235010f015c1c9403b95fe00ee580803b8a6a00ee444803b85b200ee405803b8c6a00ee58c803b96ae00ee3e0803b94ae021a013c079004f00d4013caf7004f2bfc013c889004f00ec013cae9004f1ea4013c8ab004f134c013c557004f1544013c4d1004f009c04ac099012b2b9404ac7a5012b25e404ac859012b15ec04acb19012b003c04ac0a5012b12c404ac7710129029616c80a58fde029600e80a581da02960448a9c813300d404cc47d15fd009e01a80278076009e57480279156009e444802795fe009e26980278aae009e2a8802789a2009e0b580278f52009e03c802795ee009e1cd80278c4e009e20180278d56009e3528027804e0266572809992f202564f48926804f0b64013c889004f1ea4013c027012b157c04ac525012b04e42fe403b80f200ee01a803b88fe00ee57b803b95fe00ee444803b826200ee11e803b8aae00ee0b5803b89a200ee01d8095812a02665728099813202963d280a58e6602960da80a591a6029657080a588f602960b680a590e602962c380a595ea029602780a5809a029621380a58d3a029657980a5928e029612b80a5927a029605b80a58c0e029641e80a5862a02962f080a5924e029643880a582ca10c204cc47f01332bdc04cc889013320b404cc16501331a9404cc6450133051c04cc3010411025623880958c1202560e68095812a026639580998f52026602c80999426149204ac165012b1a9404ac147012b03d404ac0590a4900ee57f803b806a00ee0b5803b8aa200ee2ab803b80f200ee098803b847a00ee444803b85b200ee01d80958bf2025615880958e06025604a80998132029640380a58f4a15ea04ccae50133062404cc609013311fc04cc0870133082404cc68d0c890256103809583fe02560fd85da80f32bdc03ccaff00f3222403ccaeb00f301e404acadf012b00dc04ac09501332ba402b409595fe025601a809595ee025603c809595be025623e809595ca0256234809588ea025656b8095960202564448095806e0256575809589da0256335809591da02560178095915602562ab809580ae02563048095810e025658c80958efa025640580958e8a025604a809981ce0a2203ccaeb00f300d403ccaf700f32bfc03cc88900f301e404ccae901331ea404cc7e5013312c404cc7e501331ea404cc39b01331ce404cc8ab0133134c04cc557013315ec04cc8750f4901e65758079806a01e623f807995ee01e657f8079911201e60988079807601e6455807989a601e62ab807982d601e6268807980f2026623e809988f60266234809995ca02663048099810e026604a809982ca026641680998b520266439809981f2026602680998a4a026633582d2812b222404acaff012b00d404ac47d012b2b9404ac469012b182404ac087012b11ec04acaf5012b04c404ac47f012b2bdc04ac719012b0d9c04ac715012b16a404ac6e3012b050c04ac873012b013c04ac04d012b109c04ac69d012b2b8404acaf3012b095c04ac93d012b02dc04ac4fb012b181c04ac5e1012b20f404ac315012b21c404ac263012b1bdc04ac269012b1a7c19340878d92021e3c5850280f32bfc03cc03500f32bac03cc13100f300ec03cc079010f0594043c82d010f1ccc043cae5010f11c4043c433010f016403dc0f90a4901e601a807982d601e657f80798aae01e657b807980f201ee399807b95ca01ee245807b80b201ee57a807b8a4a01ee460807b877e01ee3a5805a80f32bac03ccaff00f3134403cc03500f305ac03cc55700f3222403cc4d300f322ac03cc13100f300ec03ccaf700f3021c03cc47f00f301e403dc51300f7016403dc9d500f71de403dcae500f7001403dcae100f72a2c03dc74900f718a403dc64700f705b403dc6e500f7013403dc2ed00f71784579407995ee01e60988079807601e641680798d4a01e6444807995fe01e601a8079810e01e623f80798a4a01e65ae8079877e) (q (ReplayFast.packedGroup 6 0x3d20f6c3bd03db2bcc0f6caf703db0f040f6c88703db16cc57f40e395fe038e57980e3877a038e22880e3903e038e40680e3903a038e41080e39156038e07c80e389a2038e26780e38aa6038e57380e38f6e038e3d480e38f6a038e5ae80e395d2038e27a80e3818a038e07181e782c6079e1ed89d481c72b9c071caf701c72bcc071c3bd01c71144071c04d01c705a4071cae301c7079c071c38d01c72b84071c61501c7177c071c0e30d09079e57181e789da079e58081e795ce079e57b81e782d2079e45181e78ca6079e2a281e7929a079e28481e78d16038e03780e389ea038e57180e389da038e58080e395ce038e57980e3877a038e22880e3809a038e22f80e3839a038e0c880e383da038e30480e3850a038e13d80e384ea038e3be80e395ea038e08180e381c6079e3a081e78f9a079e1ec81e782be079e0b381e78f92079e35b81e78626079e4ff81e78b86079e31c81e79646079e57081e78ba6079e10781e783ce088e325822386d21332062c4ed018b2c04062c513018b04c4062cae7018b1344062c8ab018b2dbc062cbab018b06ec062caf3018b02e4062c04d018b22d4062caf5018b0734062cb09018b2a34062ca4f018b0414062c191018b09ec062c275018b125c062c163018b02dc062c0c504472c44111c6b7044726c42e241bb82d206ee57b81bb8b5e06ee45181bb921e06ee06e81bb800606ee18981bb87b606ee1ec81bb95c606ee2a281bb95ea06ee0f68a5481eb207c07ac82101eb03e407acae701eb1edc07acb5d01eb149407acaf301eb0f0407ac0f5037715740ddc169037727940ddc815070903d607c80f595ce03d63da80f58f6e03d657b80f596ba03d657980f58a4a03d609880f5903e03d640680f5904203d63d480f5899e03d626880f5883603d62a980f5843e03d60fa80f5960203d657180f582c603d607a81bb8c1206ee29d81bb832a06ee29c81bb975606ee18981bb8c5606ee2e481bb8376088e4f28223918a088e00182238cba088e2b08223809e088e1e1822381ba088e28582238eaa094a07ac0f901eb2b9c07ac4d101eb1ea407ac55301eb106c07ac7b701eb149407ac13101eb203407acae301eb058c07ac1cd01eb28dc07ac0e901eb03d4111caeb04470a24111c79704471d14285421f8592210210dc2d904371fac10dc8cb0437233410dcaeb04370e2c587421589da085658082158aba0856573821591560856264821591a608565138215947a0856546821595c208560278215965e085654382158ba608562cf82158b2a0856111821590860856422821581ba2452103c4cf040f234c33841f5840e07d62ae81f581f207d657381f58f5207d63db81f596ba07d629281f595e607d657b81f583ea08561d28215960208562d9821483eb03e40facae703eb1edc0facaf703eb1a940facb5d03eb2bcc0fac52503eb1ea40fac4cf03eb13440fac9e503eb23140fac21503eb2c040fac53503eb14c40fac53303eb21040facaeb03eb18240fac38b03eb0b640fac2c903eb2d1c0fac82d03eb1d140fac73303eb2d640fac8c303eb2b940fac66f03eb06440fa421595ee085635282158782085620d82158b8208562c482158c0a085629e82159196085657580f3843e03ce10d80f38c9e03ca04cc751013302643a9420781f2081e5738207840e08563d482158f6e08561d282159602085656b8af6840f2b7c57b4203804e080e28e803483ff08bc10741fb808607ee0c681d683eb22ac0fac49503eb1df40fac7450115023e304808f95c6023e09a808f828a023e0a3808f80de023e03a808f816e023e57a808f811e07d60c881f5925a07d634e81f5886a0732047cae3011f2224047c53d011f2bac047c135011f051c047c0b7011f0514047c609011f07ec047c1f5011f0754047c1d3011f015c047c0e1011f1104047c08f051107ee57181fb804e07ee17a81fb850607ee13781fb8a22022a0fac07503eb2bd40fac06b03eb2b840fac0b703eb01bc0fac88903eb07540fac69d03eb1b240fac5510425062657581898cae062654c818883e711f40f9c47b0b9d07b62ee81ed8baa07b65778ae4837b2aa40decaa50a1506d657181b5862a06d649f8a5c83571b140d5c367035727cc28341899bea06263eb818987ae062633f818981fe06266af81898ec206266e381899a6206266a281899ab6062641f81899b8606263fd8189900a06261af81898d6a06264048189801606266de81898fea062640181899212062673c81898ffe062601d818995d206266e7818981ae0626115818980ee0d62066c0cd0f3d06061db818187ce18920b5caf702d723043a5412b9e4204ae11c812b86c204ae7af812b91b22a6a04ac079012904a6248812988d2132208bc11715c5049e2bf8aea807b156c01ec3d7007b19fc01ecd5f007b1d8401ecdc1007b1fcc01ec803007b242401ecd31007b351401ecd5b007b20fc01ecdbd007b1fb401ec801007b189401ece75007b00cc01ecdc5007b1fdc01ec805007b0d7c01ec01f007b202401ec00b007b39e401ec7ff007b00ec01ec37d007b0c7c01ec6b1007b2a7c01e4117870e099a086c651195503e62698afe81db01bc076c5dd0ec9038e4af8aea81b7182406dc46301b7067c20740d98d7a2b92069c46d0f09031e22384c081330b9c04cc54d01331bc404cc1f50cc5) (ReplayFast.packedGroup 6 0x324c028cae300a32bdc028c4ed00a32c04028c95d00a31444028c51300a3201c028c81b00a31a94028cf1f00a3133c028c8ab00a33dfc028c1cb00a30734028c19100a306a4028c27500a30a14028c60900a30414028c0b700a31df4028c051038f2bac0e3c743038f071c0f7c05903df06ac0f7c38103df285426441ab960206ae27781ab915206ae35b81ab92a606ae3e681aa838f2b940e3cd69038f06240e3c733038f3d7c0e3cf8d11f50146276805189e6014627a80518a22014657180518d4a01462688051899e014629d805180a2071e57281c788d2071e39981c78992071e22e81c78702071e35b81c78fa20ad2028c0b700a314ec028c41700a30164028c12700a30ae4028c7d100a31f3c028c051038f1adc0e3c5c5038f0c4c0e3c38111c50486090862c81332b9404ccae901332b9c04ccae301330c5c04cc1e701330cdc04cc23501332b8404cc6150133174c04cc9b301332a1c04cc62d01330c1c04cc71d013309c404cc22101330e8c04cc1c70133048404cc1ef013107b658081ed90ae07b64d681ed8fba07b654d886683cf010c0f3cbbb079d032e065863883572b8c0d5c68b035725140da4145952e142a09ac4d50ef9049657b8125921e0d6a07ac90f01eb117c57940f38e661302071cadf01c72b5c08f40c5804e016e02d80c595ce03e202dc44700b5023e20e808f95ee023e4a9808f95d6023e2e0808f8a1203ca02dc7b500b71ea402dcae900b71edc02dc81f00b7203402dc81d00b7208402dc05b011f04c4047c525011f18ec047c8ab011f03e4047c4ef011f13cc047cb01011f2bfc047c4d1011f133c047c08f018b0314071c0f501c7106c071c55101c71adc071c4a701c7038c092caf5024b04d4092caf3024b04940a2c207028b0e140a2cbab028b2b940a2c7e7028b06540a2ca03028b28040a2caf7028b06140a2c41f028b243c0a2cbbb028b08540a2c0dd028b2b840a2cae3028b191c0a2c163028b28dc575412595d204964fc812593ee04963cc8125824a051630481458a7205161898145800604fe57b813f8d2204fe4878a8e824b106c092cae9024b0734092c043024b2b84092c13f024b2b94092c671024b067c092c85d024b083c092cae3024b04943b9413f8f7204fe4d9813f91b604fe0b18a36826b013409ac1cd026b0a1409ac609026b2ca409ac539026b067c09ac0b7026b172409ac313026b1a1409acaf7026b18e409ac06f026b254c09acae1026b262410740e38f6e038e02d80e38a4a038e40680e39042038e3d480e395d2038e31d80e3903a038e40f80e38f6a038e58080e395fe038e09880e39156038e26880e3899e038e04780e3818a038e07a80e38836038e35b80e389e6038e07181358a7204d63048135862e04d619b8135827e04d609a814595e6051602681cc827f208409fc81d027f203409fc81f027f1ed409fc7b7027f1ea409fcae9027f016c09fc131027f149409fc63b027f2c0409fcaff027f134409fc4cf027f023c09fc0c5027f03d409fc0e3027f14f409fcaeb027f14e409fc609027f106c09fc6b7027f154409fc207027f2eac09fc61f027f2b9409fca03027f280409fcae1027f17640d5413593f204d62e1813591ba04d64e08135907604d644a81358322074a071c38b01c70c4c071c63901c72b84071caad01c7058c4ea40c59042031640e80c5901a03163db80c58f5203163da80c580b6031640f80c595d2031629280c58c76031658080c595fe031604780c589a2031607c80c5826203162ab80c581c603160628135827e04d657a813583ce04d209fc3d9027f2bdc09fc9b7027f1a4409fc9df062504d65718135955a04d645e813595c204d609281358d0a04d609f81358bba17d2092c605024b186c54740f58aba03d623f80f580b203d657280f5824a03d657180f581ea04d657a81358bba04d634281358ece0d9a092cae5024b1574092c47f024b058c092c779024b2b84092c6c9024b0d9c092c5d9024b140457a408f899e023e268808f95d2023e31d808f8a4a023e098808f82d2023e092808f95c6023e0b1808f8ef2023e570808f811e04d62ae813588fe04d602c813595ca04d6364813586ce04d62ec81358a022bd2047c131011f1344047cae3011f03e4047c163011f1de4047cae1011f2754047c005011f05a4047c4cf011f18ec047cb01011f1494047c4ef011f22ac047c41b011f04d4047c539011f129c047caf7011f051c047c145011f1824047c08f03db254c0f6c0b703db01bc0f6cae503db1b240f6c77d03db22e40f6c04f039904960b4812596020496277812595d2049657b8125928a049649f8125928e049657a812581ea04962ae812588360496253812592a6049606e81258a12049600181258626049629e812595d604965a8812481eb13cc07ac47f01eb016407ac46f01eb22bc07ac60901eb0c5c07acae101eb060c07ac043039d016e1de805b95e6016e57b805b8782016e410805b95fe016e07a805b9342016e02d81ed8e9607b623d8af480b7208402dc81f00b71ea402dcae900b707b402dcaff00b703d402dc47f00b705a402dc81d00b72b8c02dc16300b7088c02dcaf500b7016c113cae5044f1c64113ca8b06cd016e571805b82c6016e243805a81eb1ea407acae901eb2bfc07a42238f52088e574822395fe088e23d80f58a26)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bdc0c9cae3032726cc0c9cae103270d540c9c193042b085457a4207824e081e13a81cc807b2b9401ecd69007b29d401e41cf95e6073e02681cf95d2073e30481cf862e073e5d781ce83df2ba40f7cad703df2c040f7c4ed03df21040f7c44703df08740f7c52503df1e9c0f7c0e704e50266062809995c6026657b80998d4a026604c81ef928a07be48781ef910e07be22385b28133014404cc05b0133031404ccae301332bdc04cc6a5013303e404ccae7013320b404cc4d10133133c04cc8ab01331ea404ccae9013307bc04cc20701330264112c9b7044b089c112cb01044b13b4112c841044b0694112c3ef1575026607c809995ce02663d4809995d202662678099840e0266304809980b60266062809995c60266223809980a2026657b80998d4a026641680998132089627682258cd608962ce822581d2073204cc0c501332b8c04ccaf70133251c04ccead01332bd404ccf8d013324fc04cc1690133081c04cc05b013338b404cc0f901332b9c04cc7a90133373c04ccdb3013334f404ccae90133113c04cc37f0133331404cc7b50133324c04cc0d70133156c04cc3d7013334c404ccd450133358404cc3b10133371404cc7f70133134404cc1ef0133111c04cc13101332a7c04cc077013309ac04cc6ed01330ebc04ccdc101331fcc04cc3eb01330d7c04cc05101331a9404cc82d0133133c04cc8ab0133007c04cc3ed0133002c04ccb0101331fac04cc21b01332bac04ccdf701332c3c04cc80301330e2c04cc90901330cfc04cce7901331ffc04cc099044b122c2ae40999bee0266575809995ee0266580809992ba026657480998262026678f80999b9e02666d9809995ce026657180999efe026657280999ad2026641f80999b7a02663f680999002026631280998c2e02663468099813208960a9822589e6089632f82258a4a0896112822f957a08be302822f918a2afa103c05b040f03e4103cae7040f1ea4103cae9040f0314103cae3040f07bc103c051040f2bdc103c6a5040f20b4103c8ab040f2334103c207045f13b4117cb01045f11a4117c227045f05a42ae422795ee089e573822795c6089e4db8227929a089e06e822792a6089e284822792661df2111caf704472b8c111c947044722ec10ac5dd0a89081e223820795ee081e0aa820782a2081e5be8207840e08561bb8215918a031a103caf7040f03e4103cae7040f2a04103c7a9040f2ba4103c0c5040f2b8c103c6a5040f221c103c16903e907be22381ef81f207be57381ef951607be02881ef80b607be06281ef95c607be57b81ef8d4a07be41681ef81f207be57381ef8f5207be57481ef818a07be57181ef95ca07be3b381ef832207be57b81ef8d4a07be26781ef918607be23881ef83de081e3af82078d0a081e540820780de081e57d821083df23340f7c47103df05a42ae412595d60496572812595c604964818125870e049603781258fc20496108812583d22d12079c65314b9022e57b808b928a0492028c44700a303e4028cae700a30144045cb5d01172bcc045c81b01170314045cae301172bdc045c6a501171ea4045cae901172a04045c75f011705a4045c94701172bd4045c47b03e90166062805995c6016657b80598d4a0166267805981f2016657380598f52016602d80599c5a016657280598e66016607980598fa601661ae84c880a3201c028c81b00a30314028cae300a32bdc028c6a500a3133c028c8ab00a303e4028cae700a31ea4028cae900a31444028c4ed00a32c04028c05100b3013c02cc04d00b3010c02ccb2f00b32bcc02ccae100b3071c02cc05901170894045caf101171df4045c1ab01172bd4045c47b0117022c0f7cae503db03cc0f6c5d303db26cc0f6c37703db18b40f6c27103db094c0f6c221157d022e574808b824e022a02cc4f300b3064402cc6c900b31e9402cc41700b3016410941c780b6071e71681c781f2071e57381c78f52071e6e781c79b66071e69e81c795d2071e22781c786fe071e06281c7998a071e3da81c79926071e06b81c78ab6071e1eb81c79a62071e6a281c79ac2071e1d881c79b8a071e3fb81c795c6071e26881c789ea071e54f81c780ee071e13581c78dda071e1d781c79b82071e3f981c787d6071e1af81c7803e071e1f681c78016071e02681c79cfe071e43081c78086071e57081c795e6071e57b81c789da071e58081c792ba071e28881c7900e071e40d81c79e3e071e26781c79156071e7bf81c795d6071e6fa81c79006071e48481c78076071e0d581c78322071e36481c78da6071e36381c78f4a071e46181c79ad6071e38581c78012071e41f81c78de6071e18c81c79b7a071e1d481c790be071e3f681c7876e071e73981c79002071e1a881c79d12071e31281c785fa071e35881c78eb6071e75281c79d42071e3b581c787ee071e1fd81c787f2071e26c81c787ea071e79181c79e42071e7c681ec8357010c0d5cae1035701340d5caf303572b9c0d5cae303572cbc0d5c4ed03572c040d5c4ef03572bdc0d5c6a503572bc40d5c77d0357191c0d5caf503571d040d5c1ab038f11ec0e3c1c703df13240f7c5b303df125c0f7c45503df19c457241c78b86071e504899880a3016c028ce2d00a303e4028cae700a31ea4028cdb300a334f4028cae900a3113c028c0c500a33314028c7b500a3) (ReplayFast.packedGroup 6 0x2c6403fc61d00ff2c0403fc4d300ff1ddc03fc0dd00ff070403fc02b00ff051c03fc44700ff1ccc03fc5b300ff212403fc69f00ff1aac03fc4ef00ff290c03fca4500ff0c5403fcae900ff001403fc30f00ff02ac03fc0cf00ff030403fc6a700ff0e2c03fc04f00ff012403fc25500ff07d403fc07f040d033e41280cf95ee033e35280cf95c6033e01380cf9602033e52280cf95d2033e35580cf82ca033e44480cf95c2033e40c80cf95fe033e36480cf9632033e30e80cf89a6033e45580cf8eee033e52180cf862a033e00280cf8156033e22380cf861e033e27780cf92f2033e41180cf8366033e48b80cf81ba033e0e080cf8056033e39980cf91a6033e2d980cf9092033e3c180cf8d3e033e08080cf820e033e32080cf8092033e06782158716085626d82158c120856146821583ea081e23d87c283eb2b840facaf503eb20f40fac62303eb166c0fac87103eb08cc44d41ef915607be54981ef948607be52281ef8a3e07be26881ef862a07be57481ef800a26020f6ca4103db26f4549410d821a32b20f1c7930ef506ce57981b3809a06ce0b281b38366078e57b81e38d4a078e35581e395c6078e2b483bc836720640d9caff03672bdc0d9caf30365073e5578ae6838f2b9c0e3cb01038f28e40e3c55d038f1ddc0e3c41b12d106a622581a9809a06a605581a9839a06a61ed81a98352071e46981c790aa05ba0d9c6ab03672b9c0d9c1650367135450241ab83062c720c9caed0327009c0c9cadd15ed05563db803c824b0554092418992962c020aac5d316d5049603781258ba6082a090ca7502431c2c572411f8da22b92062caf5018b3ab434140bd995a02f64988caa807b00f457f4099807e02660d981cc80bb111c31d40599d160166744805995fa39ba01ec447007901460b48051928e0146366855c807b014401ece7f007b2bcc01ec03d00b30b6402cc0c500b32b8c02ccaf700b31a9402ccf1f00b3134402cc4cf00b322ac02cc0f900b32b9c02cc7a900b32ba402cc44f00b334f402cc7b500b3324c02ccdb300b33dfc02cc05b00b338b402cc13100b32a7c02cc09900b313b402cc2d700b319ac02cca8100b3049402cc05900bb20b402ecadf00bb3e3402ec11f00bb048402ec05d017b11f43e9405d86fe0176662805d95d2017606b805d8ab601761eb805d9a6201766a2805d9ac201761d8805d9b8a017600f805d9b9e01763fb805d87da0176005805d80ee0176135805d8dda01761d7805d9b8201763f9805d87d601761af805d90c201766fa805d90060176484805d807601761be805d95d60176571805d95ca01766b4805d9366017654c805d845601760c4805d8c4a01764d1805d80ba02f673a80bd800602f600b80bd8c3602f674480bd8eb202f61ab80bd817a055675281559d5a055674384228243251c090caf5024311ec3e94059818a0166571805981f201665738059807a0166028805995e6016604c80598f520166574805985ae0166335805995ee016627680599502016616c80598d4a016626780599156016640d80598ebe01664a28059927e01664a380599f1a016657a805988f601663e9805980b204863998121918a04862aa81218786048657081218242055618a815584c60556515862082432b9c090cae302431854090caeb02430924090c64702431d0c090c1910241049616c812595ee0496352812595ae04962bc8125885204963af8125928e049657a812588b20496462812587860496559808e8133014404ccaf30133031404ccae301332bdc04cc6a5013303e404ccae701331ea404ccae901332c0404ccad701330264092ca81024b1d7c092c169024b251c092caf5024b11ec0fa41218f96049204cc03d01330b6404cc05b0133031404ccae301332bdc04cc6a5013303e404ccae701332b5c04cc82d01331ea404ccae9013304c404cc05101332bcc04cc4d10133133c04cc8ab013313cc04cc26f013309ec04cc1cd0133074c04cc04f0133010c04ccb2f0133071c04cc19101331df404cc5a5013306ac04ccaf5013311ec04cc09902432b94090cb250243078c090c53b024311cc090c2af024301bc090409995c2026657b809995ae026657180998d4a07b2028c03d00a303e4028cae700a31ea4028cae900a32d74028c45100a30134028c27b039900f6062803d95c600f657b803d8d4a00f678f803d89a200f6267803d81f200f6573803d8f5200f66e7803d9b6600f669e803d95d200f6227803d86fe00f6662803d8f6a00f6649803d81ae00f62ad803d87ae00f6698803d9a8a00f66b0803d876200f66e2803d8fee00f67bf803d80b600f6716803d80a200f60f7803d905a00f604c803d95e600f65ae803d88a200f6026803d89da00f627a803d89e600f647e803d960200f642b803d953e00f66fb803d92ba00f610d803d80ee00f6402803d84d600f61af803d8dda00f61d7803d9b8200f63f9803d900600f6484803d807600f60e7803d82aa00f6103803d95ca00f66b4803d807a064e53a8193907e064e37981939b7a064e1d481938fda064e1db8193878a064e1a881938c4a064e17e81938796064e73a81939d16064e47c81939d4a064e750819387f6064e7c681938fba064e47d819390ce064e7af8193832608564a3821595ea08567568215868218c20c9caf303270ef40c9c4510327)) (q (ReplayFast.packedGroup 6 0x11fc0f7c1f303df11ec0f7caf503df250435d41c795c6071e57381c78d92071e2e981c7849a1bea0d9cae7036728f43bd40cf819e2bda08dc0f902370f8c08dca3d15cd033e31f80cf9232033e57980cf88be033e44484ae819b1eec01e409d88d6072a036c06d15ed01fe57a807f86062ac2036caff00db134c036c6a500db2b8c036c81900db01b403fc979115501b6352806d95c601b657f806d80da01fe1ed807f87be01fe1f0807f95ea01fe0b4807f813a01fe03f80cd8e66033641280cd804e033644480cd8d56033640c80cd901e03360b280cd819e033608d80cd888e03360b880cd95e6033645d80cd90b603360a180cd819a06ce21381b390fa06ce23f81b393ce06ce475858a819b2ba4066c5a9019b03bc066c10b019b1b54066c0cd0625050e57f84ce8237209408dc6a502372b8c08dc0270237059420940cf8d4a033e57180cf95fe033e1ed80cf904a033e01380cf9112033e34f80cf8d56033e41180cf82ca033e39680cf8286033e05580cf8826033e57080cf95e6033e36480cf909206fa056c6d9015b0bdc056c2e9015b21b40e6406d80fe01b6352806d95c601b657f806d911201b640c806d82ca01b6455806d92f201b62eb806d828e01b6067806d95d201b6056806d80da046e23d811b95c2046e27c811b8d92296a067c6a5019f2b8c067caff019f2094067c027019f2224067c69f019f1aac067c165019f147c067c4d1019f080c067c981019f11f4067c365023502b645580ad815a033e57a80cf8d4a033e57180cf904a033e0b280cf9032033e45580cf92f2033e33d80cf95fe033e01380cf9112033e34f80cf8d56033e57980cf922e033e45d80cf819e06ce57081b38a3e06ce51e81b389a206ce19781b3839e06ce32081b395d606ce19c81f4815b0594056c819015b2224056c6ab1409027603f809d8e660276352809d95c6027657f809d904a0276013809d9112027640c809d82ca027604e80ad95c202b636480ad815a06ce5a181b38366071e0e381ef809a07be22581ef842a07be45581ef92f207be3c181ef8bae07be01581ef83de081e23f820788f6081e0b6820795d2081e52682079496081a10acaff09a5081e57a82078bb2081e38b82078d92081e0e782078c46081e18a82078d32081e3a782079156081e43d8207909a081e4c68592838f06cc0e3c825038f1a940e3cae3038f2bfc0e3c733038f01fc0e3c0ad038f22240e3c09d038f2b840e3c6c9038f009c0e3c819038f05940e3caf3038f111c0e3c8ab038f134c0e3c979038f1ddc0e3c783038f21240e3c5d7038f00ac0e3c1ef038f11fc0e3c47b038f11f40e3c721038f1c540e3c311038f0cd40e341ef898207be26481ef89f207be2ae81ef807207be24f81ef894207be57581ef890a07be3a281ef95d207be3938566838f11fc0e3c47b038f11f40e3c99b038f1c540e3caf5038f188c0e3c22d12c506ce35281b395c606ce57f81b3904a06ce01381b38366071e57981c78b6614720d9c37703672bfc0d9c733036701fc0d9c0ad03672d0c0d9c44b03671bac0d9c865036711ec0d9c47510e502b635280ad95c602b604e80ad80fe02b639980ad95fe02b641280ad804e02b634f80ad904602b61f080ad836602b609480ad815a071e1bb81c78dd6071e43281c788ea21ca056c6a5015b2b8c056c825015b009c056c823015b02b40e3c907038f099417c40ad8d4a02b657180ad904a02b601380ad94da02b604e80ad95c202b635280ad95c602b657f80ad87c202b657a80ad8bb202b644480ad904a02b601380ad8e2e02b61ed80ad82d202b636480ad8d3e02b635580ad903202b641180ad82ca02b617c80ad815a071e57981c78156071e57481c79496071e0e381ef862a07be2be81ef93ce07be4f981ef863207be45581ef89a629da0f5c1cd03d7072c0f5c08103d705bc0f541c78006071e35c81ce815b2b84056caf5015b1764056c83d015b266c056c89b015b211c056c23b015b0c54056c607015906ce57081b395fe06ce1f081b395ea06ce2ec81b3911206ce38b81b382d206ce36481b3889206ce22581b395e606ce48b81b3917606ce41e81b3838206ce31081b3913606ce42381b384ca06ce11981b3862a06ce3038596813b111c04e40c189c2030646480c195d6030624280c1946a129204ec6a5013b01fc04ec143013b2ba404ec165013b1aac04ec8ab013b25cc04ecae3013b02c404ec043013b1ccc04ecaff013b222404ec779013b03bc04ec729013b0274060c0c1036713240d9c4950367155c4c541438d4a050e571814380fe050e399814395fe050e4128143804e050e0a181b38a3a04a203fcaf700ff1a9403fcae300ff209403fc02700ff01fc0d9c16503671aac067c51f0ef101fe57b807f8d4a01fe571807f95fe01fe0d9807f904a01fe013807f922e01fe444807f8d5601fe580807f903201fe411807f901e01fe0b2807f95c201fe364807f915601fe269807f963201fe4bc807f8f0601fe3bb807f8c3a01fe424807f81ba01fe0e0807f83da01fe0f7807f938601fe03f80cf894e033e45480cf838e033e18480cf88fe033e23e80cf8632033e116871480ff206403fcaf700ff1a9403fcae300ff22ac03fc97900ff209403fc16500ff208c03fcaff00ff06cc03fc02700ff245c03fc88900ff2b8403fc6c900ff) (q (ReplayFast.packedGroup 6 0x14c03cc06d00f3107403ccae700f3046c03ccb0100f31ccc03cc44700f304a403cc15500f311f403cc47500f306a403cc39d00f3255403cc079014b2ba4052c365014b1fa4052c609014b2bac052c1d3014b1384052cbaf05f501e657b807980ba01e656e807980a601e60368079883a01e60d48079873a01e61318079868e01e6409807995ce01e60cc8079910e01e6340807982d201e60fb8079823601e658080798e6601e62238079825201e60aa8079816e01e603c80a59156029651e80a5818202963c180a5892a029605280ad95d602b626880ad8962249a03cc47d00f311fc03cc05d00f3014c03cc34f00f302b403ccb7d00f306ac03ccae100f31b2403cc5d900f31c5403cc079019f06ec067c16d019f0134067c0cf10d906ee0aa81bb8f4206ee33a81bb8f3e06ee39f81bb85b22c520d5c043035506a657381a988fa06a622381a9843206a60aa81a9915606a63d287828333046c0cccb010333111c0cccae3033318540cccae103332cbc0ccc73303332bdc0ccc05d03332b740ccc06d033306640d4c377035306ec0d4caf503531ca422c409d86ee027208dc15502372bdc08dc05d02372b7408dc053023701b408dc733023728f408dc0e90237024408dc2190af503a6223811a80bb2bdc02ec05300bb01b402ec73300bb00f402ec44700bb0174074cb0101d32b5c074c0e9035322ac0d4c0f903532b9c0d4ca3d03531ddc0d4caff0353024408dc377013b16cc04ec411013903a601e811a80bb00f402ec11b00bb0174074cae701f1017601e805d947a01760d4805d95d20176276805d80ba03a645580e981f203a63c180e9838e03a659780e981d207be57181ef8c1a07be1648026838f1ccc0e3c447038f2c740e3c5a9038f2bfc0e3c16f038f04a430441a98e6606a603681a980a606a657b81a9947a06a60e381a995c206a60d481ef935e07be1de81ef95e607be22381ef8e5207be22c81ef95ea07be57f81ef876a07be1dd81ef808607be04e81ef86ee07be30f81ef82f607be4b981ef807a07be45581ef921a07be2bd81ef8eee07be24a81ef8e7e07be57581ef83de07d657181f5844607d630d81f5928e07d656b81f5914a07d625681ea83df2bac0f7c02703df0b0415941c7807a071e30a81c795c6071e01381c795fe071e0b181c785ea071e16081c795d6071e39c857a83531ccc0d4c4470353010c0d4c61f03531ca40d4cb1d035302040d4c4c903532df457f41998e660272067c9bd15e5014e02980cf82aa2222029c06d00a71ccc029c0cf00a7014c0ccc04d0333112c0ccc0f903332b9c0cccaf7033306640d4c827035302740d4c8ab03530ddc0d4c36f035328140d4caf50353058c0d4cae30353177456d419980a606660d4819995ee066622f819981f2066657381998e6606662258199809a06660678199878206660cc81c795ea071e1b7846a8333009c0cccae30333117c0ccc733033301340ccc5a9033302040ccc44b033301b40ccca49033302dc0ccc61503332ca40cccae1033306640e3caff038f28cc0e3cb09038f0e7c0e3cae9038f081c58041a98e6606a602981a9889606a602681a9819e06a61e081a9838e06a657a81a9916a06a60f781a995d206a623581a98e6606a603681a986ee06a657b81a995ba06a60dd81a9809a06a622581a9839a06a645a81a995fe06a60d481f5967e07d659481f593b207d646984fe83df1ccc0f7c05303df22d40f7c44b03df01340f7c46b03df07d40f7cb0103df07bc10ac827042b014c10ac44b042b03e410acae7042b2a2c10ac8b5042b071c10acaf5042b01b410ac377042b2bdc10ac1bb042b241c10ac911042b058c10ac413042b02dc10ac259042b12d410ac3a7042b1cf410acaeb042b188c10ac0dd042b2efc16141f583de07d641381f58e6607d602981f5889607d607c81f595ce07d654581f5838e07d657a81f5809a07d603681f5813a07d61bb81f595ee07d60dd81f582c607d620981f5816e07d625a81f5874e24e20ddcae3037717740dd41ef95ee07be03681ef81f207be57381ef83ea07be58081ef80a607be02681ef8e6607be22581ef839a07be45a81ef95ba07be39581ef958607be57581ef89c207be16c81ef960207be04081ef95fe07be09481ef82f228920e3c053038f1ccc0e3c36f038f112c0e3c04d013906ee57b81bb95c606ee4a3834c80a703e4029c73300a72bcc029caf700a7245c029c44700a7243c029cba900a72414029c0cf00a70f04029c06d00a72b9c029ca3d00a70854029c82700a722ac029c3e300a71ddc029c5e100a7014c0ddcb01037701740ddcae9037721640ddcaeb03770b040ddc4b50377071c0ddcaff037707bc0ddcae103771ca45d54053800a014e05b805381ba014e57f805389a2014e10d805395c6014e0b1805393d2014e08380538626014e02981bb828e06ee2ab81ba843724fc4db421595e6085657b8215922e0856399821595ce085651e8215888e08564828215819e08561e0821580da08560138215838e0856570821594c608560cc82158306085610a821b95d2086e57f821b8a4a086e191821b816e16fa10ac917042b009c10acae3042b2b9c10ac447042b241410ac547042b081c10acb01042b162c10ac1ef15fd081e56b840a838f2b8c0e3cae7038f18540e341f595a2102a0f7cae303df) (ReplayFast.packedGroup 6 0x2ba4159c2c90567153c2a842ab96020aae0a982ab82a20aae47082ab827a162a145c15305170544145c8e1051704f4145c47d0b150a1e143828b91d20a2a0b6c60902db2ba40b6c2d902db16640b6c7ef02db295c0b6428595da0a1656b8648850722ac583427b81c212d2138c4ed04e3186443b426d84ae2bda130c0e105e1078e3a2897083a3110c0e8c58103a32c6c0e8cae103a301bc5b041cf95ce073e007877a82fb078c573405580aa0c4a0bcc0b702f3003c0b8416d8c1205b618b816d95d205b62cc8178823b0ef413040fb802e0c4a070c2c901c30b04016400995da002602984de800f0384003c1d1000f2bfc003c0f9000f2ba4003cb01000f2914003c889000f1eb4003c02d000f03ec003ca93000f1124003c00700132b94004c05300132a2c004c70500130e6c004c837001320cc004c78300132814004c31d00131cec004caf300131e6c004c8e500130bfc004c3070013218c004c14d00130474570400795d2001e5808007948a001e44480078f5a001e0e8800781c2001e07d80079526001e224800781f2001e2aa800795c2001e003800980a600260d98009951600263828009906600260e780098f06002650280098c3a002606e80098e76002657980098dd22392003cae9000f2c04003ca45000f2224003c7ad000f0744003c0e1000f03ec003ca93000f1124003c555000f2b84003c009000f2bfc003c47d000f1324003c0f9000f00b4003c00702db05b40bec61d02f9001e224800795d2001e52280078f5a001e003826d893a09b624b826d940209b6026826d925a09b6579826d83a609b622688e482fb2ba40becb0102fb29140bec88902fb1eb40bec53702fb05b40bec39501b903ee57480fb911203ee3d680fb8962104a03acae500eb2bfc03ac3e100eb01d407dc48b01f70aac2ae40e195fe038607c80e195d2038658080e1948a038644480e18f5a038605b80e1967e038605880e195c203864bc80e195ca03860be80e1952603861df80e1923a038648380e1922e038648880e18aca038657980e181c203ee22880fb88be03ee4c280fb82fe03ee0c780fb8efe03ee39e80fb952203ee00280fb88ee03ee2e480fb870203ee07d826d967a09b657a826d91ae2c9a0becae902fb22240bec7ad02fb07440bec97902fb2b940bec0b102fb2b840bec0b702fb2bfc0bec0f902fb00b40bec44902fb00240bec47d02fb13240bec16d02fb12740bec49702fb2c94267416d95fe05b6572816d88fa05b6580816d95d205b6444816d8f5a05b629b816d8bd205b60a1816d945205b63a3816d95ea05b60c8816d8e2e1372004c44900132ba4004cb0100132914004c7ad00131684004c9bf001326e4004cb6900132714004c44d0013072c004caf30013170c004c319001305fc004c18f00130ef4004c537001311dc004c00902db0c5c0b6c6d502db05f40b6c45302db0ccc0b641d195da07460b1888c800f1274003c497000f2c94003c92d000f001c0e8c1d104db11342de406b80d609b605885d684d3064408dc8ab023500b6016826982ca09a6574826995d609a60b18268805b2224016c02d04db0554446414d80de05360a6826d829609b61f08420805b2224016cae9005b2bac016c739005b09b4016caff0af50036006802c816702dc059c0b30df509b657f826d84da09c6138827b82c6223213ac62315e909c65748271911209c651e827195d609c6444827184ce015a137c88904df107c137c78704df1794570426d911209b6574826d95d609b6576826d8fca09b60fa826d832609b61cd826d95fe09b6029826d95ca09b623e826d8be209b6570826d96fe015a134c19304d3183c01340599cea0162133c88904cf2dfc133c15715c109960268265969a1802131c3e104c717ac57b4261871e2bca129c0f904a5097e4e48ae484b707d429f4237846e2bb211ac23515cd09664c18ae2844b07d411240bd848a02f212bcaed04af033412bc6ab08050956352825595c60956058825582ca09564e58afe811f10a4047421f843e2ba205ac6e50169094e0fa832e84a3123457340ad80d602b211ecabf15ed05860aa8160847711a45a5423985b2281a061c0c315c508de029850c846b0554495423382921c92117c52115fd08960298a0e8447055453f421b962e2bb2104c47f041102be0298328814702bc051421996862bfa10ac49515cd07de0c98404804f009c57640bd848e02f20fac7b1007907be4608af6838f2bb40e3c15509c506ee69e867e83570b2c0d5c7eb05e506a60c881ca833305940ccc3bf0333190c08040bd891e02f605e8ae2801f182c007c00f15c505b638b8af4819f2bdc067c0cf0b5d046e269877e819f244c54740c1888a205a056c06f015b01c4056c11715e9015602a8b40814b2b7457b409d8c2a2b9a03cc1910e5d01b6455806d81f206ca02ec0431101014e223805380ba014e57f805382aa014e029806d95162c6202ecae701f1014e57f805389a6014e57f805395ee014e3998053888e014e04e805380a6017623d805d80f22bd2029c06d00a72bdc029c05d00a72b74029c053014b221c052c169014b111c052cae7014b0664052c733014b046c052cb01014b1324052c835014b28e4052c4f9014b15bc052caeb014b0294056cae9015b1b7c46440a5896a00d203ccaf700f3017403ccadd00f3)))) (q (q (ReplayFast.packedGroup 6 0x11f4119c213046722ac119c58d046710fc0a340bf95ee02fe0b180bf855602fe0a680bf844602fe07080bf83a202fa014c2ab00530384014c02904672bdc119c3bf0467058c119c14d04670744119c0bf04472b94111c3e10447122c111c43d04470a742ae4029844600a60148233855608ce0708233960208ce0b18233829a08ce5728233906208ce56a8233857608ce574823383a208ce165823388fa08ce22382338bca08ce5b9823395c208ce119825595ea09560f7825584aa09760b4825d95ee09762d5825d91560976003825d8a4a097612e82698b8609a6454826988ee09a64a987c484bb2bd412ec9eb04bb213412ec99904bb1d3c12ecaf304bb01bc12ec04d04bb097c12ec17b0b510956223825595ca095623e82559602095639a82558aba09564558255899e09565928255883609560a982558bce1aca119c3e104671404119c29d087900a60c88029844600a61558029857600a65748029829a00a6572802981c200a65808029859600a60b18029911200a6418802995aa00a63d1802995ea00a60f7802984aa00a657080298da600a622f802995e600a60148233889208ce4e28233937608ce5b9823383a608ce2928233863208ce46e823382f608ce18582338d5e11e2014c14d00532b94014c19100532224014c2ab00530384014cb010053058c014c83100532b54014c7a300532bd4014c1ef00530954014cae100531b4c014c5c3005311f4014ca310053084c014c23300532374014c1db005109560c8856c84470534111c88904470a9c111c2a90447088c12ac78704ab055c57042239112088e15582238576088e57482238e76088e0b182238af6074602d888c8333098c0cccb2b03332e3417c414d85560536070814d96020536165814d82c60536444814d911a053651e814d80b6053656a814d844605360a6819988fe06664f781999416066657a819991560666269819980da066657b81999452066612a81998eee0666349819995562b820a6c163029b22340a6c05b029b06640a6c14d15ed066605b806c829b0aac0a6c2cb029b03840a6cb01029b058c0a6c88d029b2b540a6c889029b088c0a6c05f029b016c0a6c415029b1cdc0a6ca3d029b09740a6c14d033305a40ccc4270333042c0ccc19903a327640e8c269005905360b1814d85560536165814d882a0536446814d9112053651e814d80b6053612e814d95ea05360e8814d8bae05360a3814d88fa05362f7814d8aba0536570814d853e05360a68aea84bb0f8412ecaf704bb25ec12ec8ab04bb1cdc12ec9790bad05360b1814d911a053620a814d9112053651e814d8bb2053638f814d8dba05360f7814d85560536165814d81c20536580814d95aa0536111814d91e6053620d814d80b605360a6825d94220976359825d9156097616a825d940a09763a684a4829b28c40a6c5c3029b118426a413995ea04e61df8139877a04e61da813987a604e609c814d95e605362e4814d862605364a9814d929a05360a6825d8006097618a825d8e9e097612e883884d30aac134c0e1017f058c05fc88d017f0aac05fcb01017f2bd405fc269017f2bd405fc16b017f058c05fcad3017f230405fc889017f22ac05fc4cf017f134c05fc31f017f05a405fc2f9017f155c05fc953017f253405fc0bf04df0644137ca3d04df1064137cae504df15b4137c34f04df054c137c26f06471c44191c96b15c102fe55c80bf8f8a02fe57080bf8bde02fe05f814a863f05ac18fc163063f222418fc2b9063f157418fc47d063f12f418fcae5063f2a2c0e842b991560ae60b182b9853e0ae614e82b9828e0ae605b82b992f20ae635f82b983222c62134c2bb04d32ba4134cad304d32304134c88904d3003c134c2b904d3017c134c9fd04d32b94134c5ed04d3250c134c47d04d31574134c92304d30a74134c73d04d309a435f431185820c4629a85fc8613111c2d343078ec20c1e5c483ae8147028c183c981060f0c4c183c3bf060f0474183c003060f150445043018af60bfe5bf828285fb20b417ec05b106d0bee57682fb85820bca17bc76105ef0ebc17bcd6b05ef2a646ad42f1861a2b82177c9cf15cd05d60e5817582ea0752176ca6102010ba657682e982aa22120c0c7d703030f5c0c0c67f030301dc0c0c325030335140c0cd61030309ac0c0c6ed03030ebc0c0cdc103031fcc0c0c3cd03030eb40c0cdbd03031fb40c0c3e9030324240c0c3b1030337140c0c7f703030fac0c0c35f030304840c0c0c503030eac0c042e79a7a3512172c1690b5d0b8e43b82e38e720e5a169caf705a722ec169c9470b5d0ae6029842a8567152457442ab82c60bd2145caf705171074145c08b095906b657f81ad960206b627481ac82d717cc0b5411f95fe047e155811f89a6047e573811f9602047e145811f95ca047e274811f835a047e0a9811f82a2047e470811f9516047a0d6cb01035b054c0d6c13d035b0b040d6c5350a9d047e159811f88f6047e57a811f88fe047e580811f8516047e0a9811f82a2047e470811f8932047e274811f869e047e575811f8572047e070811f95c6047e0f9811f823e06b626181ad86ee06b60d682d394660b4e57982d395ee0b4e41d8b5e835b2b9c0d6c7ad03590ae658082b982a60ae627482b9827a0ae62a7855085672c04159c153056713a4159c13d0567) (ReplayFast.packedGroup 6 0x2d6a078c1c301e32bfc078c92f01e30534078caf501e3052c078c55d01e30f7c078c22f01e30db4078c0c901e3053c078c88901e3134c078c8ab01e30554078c11501e31e0c078c1e301e317e4078c12f01e3082c078c16f01e3143c078c4b301e31614078c0f10e1d045657f8115911204560c8811596fe0456105811585060456097811583c617e2064c1c301932bfc064c14d01932bd4064c14b01931574064caf701932224064c4d3019322ac064c15501931b24064c05301931764064c97901931dec064c7770193073c064c78301931854064c61d0193078c064c1d101930cac064c0c9022b037408ac11502bb2bac0aec9d102bb00740aec24102bb0adc0aec15d04670764119caa3046727bc119c52304670ddc119c2f904670efc119c4b50467009c119c91704672bcc119c9d302010456444811582aa045625a823681932bfc064c14d01932bd4064c88901931b24064c14b0193134c064c8ab01930554064c78301931574064c77b01931854064c14f01931024064c0c9022b2ba408ac9d90c19032644480c982aa032602980c995fe03262ae80c983a2032619580c989a6032645580c98f0603260f180c9839e03264bc80c987be032624280c98bfa032608a80c88387070c0e8c4b50325070e57281c39112070e36481c395fe070e0a681c395ea070e2ec81c38296070e26981c39156070e0aa81c3845e070e2ae81c382d2070e0a781c395ee070e3bd81c38c3a070e57281c39112070e0aa81c380a6070e0a681c395ea070e57f81c389a6070e45581c38046070e1b381c393e6070e3bb81c383a2070e20481c3895a070a0e8c88903a305540e8caff03a3134c0e8c8ab03a31ddc0e8c0dd038722240e1c1550387014c0e1c32b03872bfc0e1c4d3038722ac0e1c7830387073c0e1c14d03872bd40e1c14303870f4c0e1c095038707440e1ca3b0039052e57f814b9112052e23f814b88fa052e572814b8d92052e029814a829f14540a7c2ab004d053657f814d87c213f20a5c5d906cd051e57f8147845e051e447855c810b02140ff413f95ee04fe48e89fc82372b8408dcaff0237222408dc60702371c2408d410785760bd2067c163146d028e21b80a3829e2ce202bc1ad082d00a6444802982c600a60a6802995ca00a60148057805a015e02b80a3819e028e05181078aba041e26781079062041e02d8107827e041e28d81078aaa041e47a810795c2041e08384ae827f00a409fc163027f053409fc831027f016c09fc0cf027f028c09fc55d027f133c09fc8ab027f291c09fc057027f00b409fc0bf027f064409fc44711e9041e05b81078c2a051a051c16301470534051c83101470aac051c0e101472c04051caf701472b4c051c3e101472bd4051c029014700b4051c9d90147098c051c3db014705a4051c5f70147015c051c8890147055c051cae10147041c051c3bf01470ef4051c3b5014705ac051c9fd01472bcc051c5c90147052c051c83d0147042c051c0a3027f01bc09fc303027f21f409fc61d027f1a7409fc9bb0f0d041e014810795d6041e0b18107829a041e418810780b6041e155810781c2041e580810795ee041e016810793b2041e131810787b6041e0b48107819e041e2fb81079112041e07a81079156041e2698107895e041e177810788be041e105810795e6041e09d8107827e041e02f8980819f0534067c47d15c9015e0a6805795ca015e23e8057819e015e0c880578052015e016805795d6015e0a680578556015e07080579602015e16580579112015e08380578bee015e1c580578386015e02d805795aa015e105805782ae015e1338057825e015e57080578aba015e36380578da6015e26780578602015e02b8233883608ce25d82338b8608ce0f182338d6e23ba0e1c1631119033e0b180cf819e070e44681c39112070e00781c380b62c62067c2ab019f0384067cb01019f033c0e1c029038705340e1cae50387058c0e1c157038720c40e1cae10387016c0e1c47d03872bac0e1caf703872b4c0e1c3b503870eec0e1c02d038722240e1c10703870c040e1c38b038717240e1c1e303871ce40e1c10b0387133c0e1c51b0387144c0e1cb1903870a240e1c61d0387070c119c0a3046723d45a940cf8052033e01680cf82c6033e44480cf819e08ce418823380b608ce0f78233801e2c620f7c10703a322ac0e8c4d103a32ae44c0410787b6212a07ac0b701eb003c08340cf829a033e23e8ae4817f2ae405fc17d028d00a60b18029855600a60a68029805202fe11180bf95ea02fe0f780bf82ae02fe57080bf911a02fe41280bf81c202fe58080bf95aa02fe15d80bf95d202fe0e880bf911202fe57b80bf817e033e06780f582d203d659580f58ca603d64a680f595ee03d62d580f5915603d618080f58f8a03d639e80f5832203d607a8a8e819f02fc067c3bf019f2bdc067c163019f0aac067c14d019f00a4067c223019f2bd4067c1ef019f055c067cae1019f2234067c825019f0384067cb01019f2b94067c2bb019f2ba4067c1d1019f2224067c233019f1574067c8ab019f1344067c253019f0c04067c1e3019f1cf4067c24f019f2b14067c677019f0d1c067c623019f04fc067c0cf04ab2814579424f95ee093e4a3824f849e2a3a119c2ab0467058c119cae504670744119c88904670a74119c29f0467)) (q (ReplayFast.packedGroup 6 0x1e6042807995ee01e60138079832601e60fb807984da01e603c80a781562d32042c0e1096901e657f8079803601e629a807995d601e6016807994f601e6444807982aa01e6020807980a601e60528079865601e604280798a6601e6298807990d601e626b807991e601e657b8079815601e635680798d3e01e6579807980f2029e05380b187c202c64ec80b186a602c657a80b181e202c642d80b1804602c605a8ae080f31b2403cc78b00f1029e57f80a78036029e29a80a7805a029e53d80a78082029e57580a79112029e0aa80a780a6029e05280a78656029e26b80a780d6029e16c80a7838e029e29980a78162029e05380b383c602ca058c05301632224058c15501632bdc058c4e701630cac058c5d70163082401a408595fe021600d80858a6a0216016808594f6021623e808584f600d2020caff0083006c020c535008300b4020ca7b00832b94020c47d008309ec01ac4470069006e00d804185a20106070804180d60106572804180320102035c88900d72bb4035c15500d7064c035404195fe010623e80419112010600d804181c20106576804182aa010657080418082021604680858e720216574820280832b84020caff008311f4020c55d008305a4020c22f00832224020c01b00830384020caed00830554020caf700830b44020c14d00832bd4020caeb00830b5c020c085008301ac020c0410163098c058c0b101bf050c06fc44701bf037c07bc06f01ef04dc07bc13b01ef05c407bcaf301ef20f407bc95701ef226c07bca1d01ef03dc084c91702130efc084caff021311f4084cb3302132bdc084c14d02132bd4084c9e90213051c084c00302131784084c9af021321fc084cb250213105c23340f7826e03de09d80f782e203de57980f7907a03de57f80f788fa03de43480f790fa03de2dc80f785da03de0fc81fe81bf2bfc06fc44701bf11f406fc01b01bf0b4406fc0e101bf222406fcaed01bf055406fc06b01bf050c06fcb3301bf133406fcaf701bf1dc406fc55d01bf05a406fc22f01bf097c06fc20f01bf0a6c06fc0df01ef26bc07bc3b501ef22cc07bc5c91669037e00d80df85a2037e07080df9112037e57680df82aa037e03580df95fe037e23e80df841e037e0f080df84be037e27480df888e037e0a180df9666037e26680df8aba037e13180df85ae037e57480df85ba037e16d80df87be037e45580df95ee037e0a680df95ea037e38b80df84ca037e28f80df8b52037e0dc80df86ea037e57980df922e037e4e280df9526037e17c80df96e6037e1f981ea81632bfc058c263016305a4058c88901632bb4058c15501632bdc058c6ab016304fc058c19901630d0c058c9fd01631a6c058c65301632bcc058c9130163288c058ca3301631a64058c4ef016309dc21d404180360106168804181c20106444804195da01060aa8041810a0106035804195d6010657f804188fa0106020855c810b006c042c0e1032501060a18041888e0102035caed00d7014c1cd40418b1601060a9804183b6010604284188037006c020caed0083058c020c01b00830984576401b896a006e00d8041808201ae00c8ae08037006c035c04100d72b84035c0b100d7010c06f401b8326006e013801b95ee006e084801b95d6006e020801b95c2006e058801b9112006e0aa801b95fe006e0a6801b95ea006e087801b80a6006e021801b89ce006e0fb801b8736006e3cd801b81ee006e5d9801b8432006e00d806b8e3201ae035811582da04561b381158322075207bc88901ef055407bcaff01ef0f7c07bc9d901ef03dc08ac00915d1043e020810f80322b82084c04102132b84084c109021f0064087c4b5021f064c087c027021f2bdc087c0b1021f2224087c155021f2bfc087c053021f08dc087c26d021f096c087c043021f07dc087cae9021f0404087c9d9021f2ecc087c51904e5042625a81098082042657080f1816203c602180f181be006600c8afe81bf064c06fc88901bf055406fc05301bf09b406fc1f702150326022810480832224020c15500832bfc020c14d00832bd4020c14b00831574020c14f00830104064c08d01931ce4064cae90193276443b408d95fe0236444808d89a60236455808d85fe1e0a020c4b50083070c020c0c900832bfc020c14d00832bd4020c14b00831574020c15d00830104046c377011b098c046c143011b1114046c08d099501060648041838601060a6804195ea01060a5804195ee01060a78041828601060468041881e010656b804195fe01060a6804195ea01060a580418aba01060a780418386010606480418286010604680418b0a010606f804182ba01061de804181e20106574804182320106575804195ee01060b48041911201060aa804185f20106451804182ca01065c68041822a01060ec8041808204262fe830080832bfc020c3df0083043c020c12d008319dc020caa100830424020c12f0081045657581158aba045615a8115822a0ac2046caeb011b1574046c499011b143c046c417011b2ebc046c20d0119057657f815d828605760a6815d95ea05760a5815d819205762ae815d95e6057657b815d829e05760ae816f8a1e05be2a7816f81be05be56b816f838205be48b802682bb2bac0aec15302bb2ebc20c412f893e04be1f8858482332bac08cc1e1023304641584115854a) (q (ReplayFast.packedGroup 6 0x3c01cc03900d9002604a8009816e002657f800982c60026446800980a6002625a800980720026004805d91120176455805d89a60176053805d8f0601760f1805d815e0176014805d888e0176267805d81620176289805d95ee017602e80b395d602ce01680b38e7202ce05180b391a602ce4eb88ee81470024051caff014705a4051c3e101472764051c42702150176057805d888e017657f805d80ba028e57980a38012028e01c80a382c6028e44680a380a6028e04a80a39156028e26980a3814e028e26880a38162028e57b80a38b66028e05180b38d4a02ce00d80b3960202ce56b80b3816e02ce4f480b38f3602ce2a580b3924e02ce55a80b382d204e2058c44701632bfc058c02901632224058c4b501631e0c058c58f016302dc058c16301632234058c01b01632c04058c77901630404058c17d016303d4058c76301631494058caf701632b84058c049016309fc058cad70163218c058c02d016311f4058c0c701630964058c2bd016327845d540af814e02be45580af82c602be44680af896a02be16580af803602be05280af8a3a02be28f80af95ee02be00380af812a02be57f80af82c602be44680af896a02be16580af80a602be17e80af8cf202be05b80af807202be00480af911202be3bc80af81ea02be57080af93b202be13c80af90c602be10285d6814f222451e4095807201b202ec03900bb222402ec16300bb05e4036403980b600e60b1888c8013002401cc027007300e402ec05b00bb058c4464039801200e60138039807201760b1888c807300e402ec00900bb009c02ec829014d00e657b8039801200e6013803980ba00e6446803980a600e617a8039859600e641b80398d4a00e602f8039911200e60048039804e00e657f8039805200e623f8039975600e61c28039947a00e617a8039813600e604f8039807202564558095812a02be2bd80af92f202be57480af83c602be2c780af81a202be01580af836e02be4ec80af816a0a2202ec00900bb058c013400991120026004805d80ba02be57680af95ee02be0aa80af95ba02be029832a80bb058c004c01b00132c04004caff00132224004c05d00132ba4004c7ad00130024057c88d015f1fbc057c0af09a9017602e80b1820e02c623f80b195da00d202ec01b00bb2c0402ec88900bb2bac02ec05d01632bb4058caf70163055411b405d911201763ba80b0807311fc01cc01b00732c0401cc03900bb2bb402ec06b00bb1fbc02ecae9006900e601c805d80b601760b1888c807300e402ec05d01672ba4058c47f01632bfc058c889016300a4058cbab01630e14058c4470163027c058c0cf01632bac058c0b101670294059c0530167058c059c2ab01672a2c059c9f1016721ac059c09b01670b1c059c8ab0167006c059cb0101672bfc059c889016725e4059c7830167073c059c77b01670344059c741016705c4059c67901672bcc059c02b01670f84059c9d901672bdc059caf501671594059c9f30167279c059c1ed063102c60b1888c80bb006c02ecb0100bb0174058c2cb01631fbc179405d8072017602e80b182c602be22380af803602be44480af911a02be05280af951602be4f880af842a02be57580af820e02be0038af680bb2bfc26a403995ee00e657f8039911200e62698039915600e6059803980720176007805d880e0176257805d80ba2b8201cc01b00732c0401ccaff0073009c01cc029007302c401ccae90073033c01cc4cf007311fc01ccbab00732bac01cc0b30073111c01cc0b50073149401cc3bf007302fc01cc8f7007322ac01cc3850073027c01cc8890073058c01cc2ab007328f401cc0a700730ef401cc9790073223401cc0d10073026c01cc2c700731a9401cc69f00732bcc01cc829007302bc01cc02b00730f8401cc9d900732bd401cc10b00732e0c01cc043037d00ae01580398bae00e601c8b02817f2bfc05fc027017f00a405fc447017f11fc05fcbab017f2dbc05fc9f3017f0ab405fc2cf017f2bd405fc3e1017f25d405fc8d3017f2bcc05fc7b3151902d657f80b5911202d601380b589a602d645580b588fe02d628980b5816a02fe36580bf93e602fe0e780bf95ea02fe1f080bf82c602fe0f780be816b13d405ac027016b2bfc05ac029016b033c05ac513016b13bc05ac4cf016b222405ac4d3016b22ac05ac01b016b2c0405acaeb016b06ac05ac47f016b2eac05ac5f7016b23dc05ac0b501870a64061c8a9018711dc061c41b0187254c061c55d01872a24061c3db01872b84061c3130187000c061c0cb01870374061c05f0187244c41a40b5804e02d600d80b5960202d656b80b582c62232059c0270167016c059c163111902c601380b1816202ce02d80b382c62232058caf7012b2bfc04ac027012b058c04ac88d012b029c04ac6ab012b1a9404ac9f1012b209404ac889012b28f404ac447012b17dc04ac8ab012b133c04ac57b012b25e404ac215012b078c04ac9e9012b2bac04ac677012b030c04ac927012b261c04ac553012b2bd404ac2af012b27cc04ac201012b025401140a7804e029e57b80a38036028e58080a382c6028e44680a395ae028e029886a810b2bfc042c18f010b121c1054079924a028a020caed0405006e57f801b8036010629a8041805a010629980419112010653d804182aa0106020807980a6) (ReplayFast.packedGroup 6 0xae3a1802b805601060b4804187c201061ed804185f2010657a80418156010606e804195e6010630e883880570024015cae500572bfc015c47d0057031c015c44700571324015c09f00572224015c099005700ac3a34039801200e6572803995fe00e623e8039818e00e61bb8039806a00e600d8039960200e64438039883a00e6455803989a600e60b4803992a600e601c804184a209d201acaf7006b006c01acb01006b2b5c035400795ee001e003803595da00d60b1888c800f006c003cb01000f2b3c003c035000f2ba4003c7ef000f001c4554035801200d65728035803600d6580803595fe00d6444803580d600d60aa803595a200d601a804182d201061f0804193b2010657b804195ea010605180418082013e02e804f809a013e021804f809e017e579805f95c2017e1a9805f884a017e0e0805f907a017e38b805f827e017e0b2805f81ba017e03f805f8c0e017e105805f8322017e1c189fa80bb2bfc02ec03500bb0f8402ecaf500bb2bdc02ec00900bb2b9402ec05d00bf017c03ac37700eb22ec03ac90b085d017e444805f95fe017e01a805f87c2017e57a805f95ee017e004805f8032017e570805f8e2e017e035805f8082017e4ec805f8146017e0b4805f8036017e580805f95a2017e0aa805f85f2017e09f805f8b5e017e06e805f82ca017e303805f8216017e09d805f841612ba02ec06b00bb00d402ec04100bb2bfc02ec9d900bb2bdc02ec0a300bb0f8402ecaf500bb05a402ec01b00bb2c0402ecad100bb222402ec15500bb002402ec26300bb100402ec13f00bb042c02ec13b00bb082c02ec8ab087d010657f80418012010623e8ae4806b002401acae5006b2bfc01ac47d006b017401ac06b006b00d4020c825008100d601a805f8092017e01f805f8036017e580805f80d6017e568805f9112017e0aa805f8012017e03a805f95d6017e324805f896a017e163805f80be021652f808580120216572808595fe021628e8085805202162178085813e132202fc01b00bf2c0402fc88900bf01ac02fc15500bf2b4402fc07500bf2bac02fc64900bf002402fc16300bf1fac02fcaff00bf157402fc41b00bf28e402fc05f010b2bd4042c035010b0134042caf3010b055c042cae1010b0724042c4af010b10fc042c8bf010b2bdc042c61d010b07f4042c413010b21f45344075819e010202fc01b00bf2c0402fc06b00bf2b4402fc88900bf017c03aca390073002401ccaff00731e8c01cc889007301ac01cc15500732b9401cc01b00732c0401cc43f0073163401cc141007301d401cc163165900d60428035808200d6444803580d600d601a8039810a00e651c80398aba00e625a803982c600e63898038810b2bfc042c009010b11f4572405f80ba017e035805f904a017e57b805f9112017e407805f85d2017e0b2805f82aa017e004805f95ca017e57f805f8f46017e0a0805f947210fa01ac05d006b01ac01ac889006b055401ac05f006b209401ac009006b2b9401acaff006b11f401a406b95da01ae0b1888c80bf2bfc02fc00900bf055c02fcae100bf2b9402fc01b00bf2c0402fc88900bf147402fc43300bf11c402fc55d00bf067c02fc06b00bf10f402fc61d00bf181c02fcb4f15e9017602e805f8012017e572805f95fe017e02f808588fa157202fc05d00bf002402fcae500bf006c02fcb0100bf2bfc02fc88900bf0f8402fc3db00bf276402fcaf700bf2bd402fc0a300bf2b3c02fc09500bf006402fc47d00bf2b8402fc83500bf1c5c02fc16500bf017c042c88d010b02ac042c155010b2bcc042c51d010b0704042c07f010b1324042c0dd010b0214053ca67014f083c053c20b014f118c053c151014f054c053c191014f15d4053c04f0235025600d80959602025657f809595ee0256567809593b20256051809587c2025657a809587b602560b4809584c6025620080958bda02561328095911a025635580958206025608580958b920ed202ec05d0129028e1df80a3922e028e48e80a38aca028e2958af2812b2bfc2a9407f911201fe57f807f87c201fe57a807f95ee01fe38b807f803601fe580807f959e01fe0e0807f81ba01fe303807f907a01fe45d807f82d201fe037807f827601fe085807f8d3a01fe363807e80bb017404acaed012b058c446406b95fe01ae28e806b83522c6202ec00900bb2b9402ecaff00bb11f402ecaf700bb006c02ecb0100bb2b4402ec88900bb055402ec05d00d71aac435405d911201760aa805d80360176580805d95a20176195805d95fe017651c805d8082017625a805d90d60176162805d858e0176352805d8072017601f805d8052017628e805d899e01761c2805d975601760c2805d813e00ae21f802a8073002401cc8890073055401cc03900bb2ae402ec43f00bb261402ec4bb00bb075402ec1590c1100e60858039820200e628e89d68013006c004cb0100132bfc004c00900732bb401cc06b00731fbc01ccae9007300e402ec551008100e6004803995ee00e6013803995da00e60298039803600e6580803995ae00e612b8039911200e60aa803983ee00e603580398fde00e6574803989ce00e657f8039915600e64bc8039814600e62eb8039829a00e62ae8039976600e657a803988d200e60a58039841200e65708039832200e602183ce80132224004c0090073))))) (q (q (q (ReplayFast.packedGroup 6 0x24e04980a380de028e57a80a395d2028e10780a38592028e0ce80a39602028e5d580a395a6028e05180a781e6029e2d780a7921e029e0608af281470ddc051c44709990266004809995c2026600a8099906202660b2809989a6026657380998c2a0266455809985e6026615d809981262ba2046c009011b001c046c015011b20c4046c165011b134c046cae7011b1854046c1250d09009e0218027888e009e01a8b6e80070024001c015000720c4001c165000722ac001c08d00072b84001c4d300072b9c001c6150007009c001caeb0007000c04cc2f301330aec04ccae90127001c049c00901271a14049c9c7024901ee00389b2804f0024013c4d3004f2b9c013c08d004f2b84013c615004f22ac013c151004f04f4013c015004f20c4013c07b004f0644013c9c7004f1df4013cae9004f078c013c609004f13cc013c289004f0394013407b801201ee269807b95ce01ee30a807b886a01ee0a8807b827a01ee049807b82f601ee304807b95d201ee39c807b850601ee0ba807b8f5a01ea049c43503a5023621a8554806b04741c64003800600d657384d280070024001c08d00072bd4001c48b00070054001c2f300070aec001c2cb00070bec001cb01000720c4001c43500070544001c13d0007024c001c0350007000c04cc94515ed00d60048035927e2bda001cae900070bcc001c4350007122c001c4d5000705a4001c2fb0007054c001c13d00072bdc001ca4700071574001c5f70007106c001c29d000714f4001c09500070644001c0350007000c04cc73d01330c4c04cc77f01330ed404cc4f101331eb42924035960200d618a803581ba00d65298034812b002404ac217012b084c04ac07105e1024e004809382ca024e05b80938c2a024e30d80938c0a024e5aa809395c2024e1238093831a024e03880938266024e0fd8093842e024e57b809395e6024e463809395a6024e2d3823c811b0024046c94715ed02162458a58806b229c01acb21006901fe00a82f28037006c0044075801201d6572807593de01d62ee836680d7010c0ea405b800e016e3b4800880af2e6457b40318062015e57380f8806300c457f4049800e08c2018c8ab00630024018c0cd0063003c018c6a1006301b4018cae500631634018c01500631cac018c2d90063111c018c8810063074c018c0eb0063134c018c7810063078c018c2390063049c018c16d099d005600480158062005600a80498c2a01265708049831a298a00ac8ab002b001c00ac009002b016c00ac58d002b012400ac47d002b005402bc28300af2c6402bc71100af093402bc8d515ed012600480498d4a2bda018cae701f1005622380158012005602d801588fa0056035801589aa00562c6801582d200560e5801583a600562aa8015802a00c6024803195c200c603a803180fe00c652380318aba00c657380318ef600c60d98031899e00c620d803191ea00c63698031841600c610980318e8e00c657480318062015e049805788c6015e20680579606015e266805780ae02161b5808586ee021656a8acc80ff057c03fc2f500ff0b1c03fc2bf00ff2ba403fcaeb00ff08d45234075801201d62aa807595c201d630a850480d70024035c47d00d7016c035c8ab00d71634035c06b00eb01d403fc06d00ff2cbc4404075800e01d60048075841601d60378075910201d659780758d0a01d63528af680d72b9c07c4067800e019e004806782b6019e20c806780de019e58f806792921a12030c1e900c3077c470405f8012017e575805f8c2a017e570805f8c36017e302805f8a12017e1c3805f815a017e54b805f8416017e3ed805f83d2068202ec2c90439013e003804f8d0a013e388877a80832ba4020c38b050d00e60048039800e00e657b8039928e00e64608544806b0e04016c47d099100ae004802b95ee00ae06e802b8b8200ae451802b928e00ae49f802b95ea00ae2f0835480530554573402783aa009e0e68027886a24b200dcaf700372b4c2e04019800e3312004cae3000f2bfc003c0070013002400cc029004d00260038009804e002657b800991560026004801980d60066444801982aa006600c801b95c2006e046801b800e006e57f801b899e006e004801b95ca006e035801b896a006e015801b805a006e111801b95ea006e574801b9112006e0aa801b88fa006e063801b86ee006e223801b8992006e00c801b95c2006e01a801b83c6006e39c801b8e7a006e01c801b82ee006e292801b9466006e1df801b95e6006e3a5801b907a006e00d80418572157200dc01b00832c04020c889008305a4020c2f900832534020c0dd008318744cb4039801200e6572803995fe00e623e8039964a00e620b80398e6a00e629d81fe805701ac015c16300570024015cae5005712d4015c88900570554015c00700572bfc015c47d0057031c015c44700571324015c09f00570b1c015c8ab005700ac01cc3bf0073149401cc27f007329bc01cc0f50073018401cc067007329c4473402b80d600ae57f802b801200ae572802b819e00ae455802b95d600ae25a802b858e00ae23e802b888e00ae264802b813600ae0b1802b911200ae0aa802b807200ae18e802b8d5600ae004802b95ca00ae57f802b88fa00ae063802b86ee00ae00c802b95c200ae01a802b803600ae580802b911200ae267802b8602) (ReplayFast.packedGroup 6 0x35657080d581aa044e11481138b76044e4658113822625fa045c0f901172b9c045c12701172b94045ca3d0117014c045c2fd011723f4045c4ed01172bac045cb0101172bdc045c15101170534045caf5011716ec045c08b02c313340b0c9ff02c313b40b0cb0102c31fbc0b0c8fd02c32bac0b0c2d902c303e40b0cae702c305540b0c8ab02c3133c0b0c4d102c32c640b0c16102db1ddc0b6c38b02db029c0b6c0dd02db0a3c0b6c4f71661022e57b808b95ce022e0aa808b86ee022e1b7808b95e6022e045816d915605b63bb816d800e05b605a823c82a3049c0a8cae502a303e40a8cae702a305540a8c4ed02a32c040a8ca3d02a313040a8c37702a322ac0a8cb1902a31ddc0a8c0a702a300ac0a8c08d15c1049e267812781f2049e573812782aa049e0c58127888e049e00a81278e56049e16c812788fa049e2aa812795c2049e0468127895e049e0e9812782fe049e093815182da05460318151806e05463df8282824f03e4093cae7024f0554093c18b024f11f4093c015024f05fc093c06f041500de0a8803795d600de0938037883200de0f18037806e27ea0b6c01502db03e40b6cae702db05540b6c18b02db1cac0b6c60902db2ba40b6cac302d9062e04e8af680cf10b4033c43900cd06160d081858d82082a07bc05301ef2b5c07bcb0101ef2b7c07bc0f901ef2b9c07bc08d01ef2b8407bca3d01ef03dc0c2c447030b1ca4264418188362bfa0a2caeb028b01a40a2417f95da05fe0298402803300640c0400985a600220bec28b001104360868008800f001c11340ed81da00220bcc1f30011022e0458008822f001c08b4177800e06d20b5c16b00110146028800882eb00644154171803209aa0b7c0190649058e00c83d682bb001c524415b965e00220accb550011055e0038aac829f0c74004414d963600220a5c6a90011051e186800882832a7c004413f800e297209eca65001104ee003875c8247048c00441398cae002209bc651001104ce4578008825f0dcc004412d8032066a092c00712a1047600389008237001c49a41198032199a08ac0190345043e2c680088217001c2a24109870e0022083c31d0011040e00385de81ef1a3400440f58b820022079c0070b8903c62db800881d7001c2ac40e58a2e0022070c5090011037e272800881b3174400440d18b960022067c0070d15033625580088197001c34340c38bba0022060c429001102fe4a28008816b24fc00440b3928e0022058c5d5001102be2e98008815719f400440a78c360022051c6a300110276352800881331a84004408f8c0a0022046c61500110216336800880e319bc00440698caa0022031c0070c5901360038688807f000c57f4037801200de0c68037831600de04e8ae080070024001c01500070bcc001c2cb00072bdc001c8ab00071344001c4d30007133c001cae700070234001c16900072514001c947000724fc001caf50007122c001c55d0007106c001c03f0007000c01bc8c5006f2ec401bc967006f111c01bc027006f2bcc01bc389006f2b8401bc04d006f2d7401bc615006f261401bc2c3006f2bac01bc647006f2c6401bc189006f1eb410f40038012000e01f8003811a000e0b48003802a000e57b8003928e000e57a80038916000e2ae80038836000e49f8003928a000e269800395ce000e26780039156000e001803785e600de1658037906200de0b2803780c600de01b8069960201a617d8069859201a6298806995d601a65748069862e01a604a80698e7201a60ef87de806f002401bc007006f000c01bc4cf006f134c01bcae7006f005401bcaf7006f023401bc947006f2bd401bc48b006f20c401bc165006f0bcc01bc2cb006f22ac01bc945006f24fc01bc169006f157401bc03f006f018c01bc41b006f15c401bcad3006f00dc034c07100d30214034c21700d3105c034caeb00d3023c034c6e700d31e24034c9f500d32d540da4037801200de00a803785e600de046803782d200de57b8037928e00de57a8037891600de2ae8037800600de267803789a600de5738037906200de0b28037859600de4558037928a00de49f8037807e00de031803795c200de30a8037806e01a622f8af280c70024031c41b00c72bdc031c19100c70634031c92d00c72b84031c53100c714ec031cb0100c72bac031cad300c7191c031c3dd0b8100de0048037800e00de20d8037891600de573803795ee00de1658037824a00de0318037882e00de0cf803795d600de18b80378c0600de044803783be00de1248037920a00de3ef8037803600de01b8b0080c70024031c00700c72bdc031c0d900c70254031ca8700c72ba4031c62d00c70884031c2c900c71784031c01b160100fe004803f811a00fe0b4803f802a00fe57b803f928e00fe57a803f891600fe2ae803f899e00fe418803f82ce00fe001803f85e600fe03e803f878e00fe5d5803f888e00fe1b5803f813600fe0ca803f925a00fe18b803f80c600fe0eb803f807e01a6581806980d202660ee821680c7069c031c46300c7018c10b4093888e00d2046c08d0127010c049c18d11010236004808d800e0236269808d95ce0236455808d802a023657b808d90620236001808d85e602360b2808d95c2023630a808d80f60236046809382fe024e49680938d82024e04c809395d6024e3428093955a)) (q (ReplayFast.packedGroup 6 0x1fdc00cc3ed0033002c00ccd5b00331eb400cc03f003335a400cc83f0033370c00cc7f300330fac00cc35f0033048400cc1650033044400ccaf500333c7c00cc167003301f400ccf7f00331e4400cc78f0033019c00ccd290033116c00cc41f0033054400cc08f0033023400cc0a700331dbc00cc15b0033038400cc06500332b8400ccdb30033001400ccad300332bfc00ccf8d00333d7c00cc3c70033134400cc35500330dac00cc879003304cc00cc01300310546088815195ea0546067815182d214020a6ca3d029b2bfc0a6c8ab1769012e165804b8fc6012e3f0804b952a012a0a1caff02870bcc0a1c053028701b40a1c07f0287050c0a6c0f9029b2b9c0a6c155029b100c0a6c0f7029b28f458c40f781ee2bda0a1c2f30287027457b4015802a01b209ec0a7027b18dc09ec457027b264c070412f947a1412044c47f011311ec044caf501130224097c0b3025f2b84097c12f027b2a2c09ec97315cd04de2238137825204de269813795ce04de0ad8137947a04de519813795ee04de5798133888e04ce2d98133899e04ce2328133910204ce5d5813388b204ce0c1813395ea04ce059812f82f204be57a812f88fe04be4cf83d481e7003c079412780a60baa090c7ff02432184090cafd1ced044e01d811380b2044e75281139d5a044e347811395ea044e73a81138242044e1a08113818a0c12064c7f301931fd4064cdcd019336fc064c44f01910146061811680832bfc020cae700830554020c53500830144020c041081d035606a82f28223030c088c0b3009902ae57680ab813a100a04acad7024d019e58080678d66019e5db88a680a32bfc028c4cf00a31344028c8ab00a301b4028c47d00a30054028cb0100a30274028cae700a313e4028c53500a30144033c067012b2b2404ac82f012b1f9404ac095015713a4055c4eb0157105c055c673015725f415840959602025629a809580da025626780959156025623e809595ce02562a78095815602560ed8095975e025604a8af481db03e4076cae701db0274076c0b301db055c076cae101db2b5c076cb0101db13b4076caff01db01b4076c53501db2adc076c8ab01db133c076c0ab01db1264076c6ff01d90426223855481bf2bdc06fc91701bd03b603680ed88fa03b600a80ed81f203b60aa80ed80ce03b60768109905e04263e3804c8157133c055c4d1015722ac055c06d015711f4055c015015703e4055c15501572bac055c53501572cec055c1570157019c055cae10157086c055cac90157153c055c1870155040e0c2810383b6224a06ac06d01ab005457f4019803223ea036c06d01f10296052801c80db2b94036cae700db2bfc036c01d00db0554036caf700db03dc03640c982e21222044caf5011302cc09e406b95ee01ae029806b95ca01ae455806b935201ae122806b816a01ae123806b813a01ae56b806b972601ae580806b95fe01ae269806b899e01ae033806b95d601ae084806b81d601ae081806b80de01ae223806b95c201ae572806b805a01ae2c5806b8dfe01ae108806b811201aa033c05300cf2b94033c15500cf019c064c04f019300b4064c12901930234064c49915f102ae2a780ab82a602ae58080ab95d602ae45b80ab848202ae07680ab850602ae02680ab814e04da00ec01d0157027457b401d824e0076572801d80a6007607c801d95ce0076011801d88fe0076099801d95c2007600e80ab95d202ae02180ab88d212a200ec023003b11fc00ec127003b2b9400ec053003b0bf400ec2d9003b03e400ecae7003b055400ec17f003b089400ec599003b1fbc00ecaeb003b06b400ec0ab003b1c6c00ecaeb003b133c00ec57b003b0f9400e40ab81f202ae57380ab888e2a2a045c38b09a101561de80c88047111c011c0f900472b9c011c0310047049c011cae500470554011ca3d0047014c011c2fd00470b64011c17f0047022c011cae900470894011c59900471fbc011caeb00472c04011c1ad004713e4011c143004722ac011c4d100472c64011c57b004705a4011caf70047051c011c0b700470c44011c01d00472b84011c11100470f94011c02300ab2bd402ac35500ab1d7c02ac3bf00ab2a0402ac04300ab13ac02ac0550209022e26a808b824e022e572808b80a6022e07c808b95ce022e0aa808b947a022e055808b95ea022e011808b81aa022e260808b86ee022e045811385fa044e16c811382fe044e3bd81138f06044e3bb8113811a044e053811383c6044e3ca8113851a044e3de811395c2044e267811380562c32055c12701572b94055c0f901572b9c055c15501570354055c4c101570ddc055c08b015728f4055c17f0157014c055c2fd0157168c055caf701572bcc055ca8101571fc4055c41d015702fc055c4d501571dec055c78301571ddc055c0ab022704bc089c4ad02271c74089cb010227178c089c7bd0ad5035604580d581f2035657380d5824e035657280d582aa035651e80d580a6035617e80d5829a035657a80d581aa044e1b7811395e6044e57b81139502044e08981518eee22aa089c36f02272bcc089c4b902270ddc089c12f022705f448d40d5824e035607c80d595ce035657280d582aa035651e80d5829a035657a80d58116035602980d585fa035616c80d59156035626880d5963203562bd80d5811a03560f180d58f2a) (q (ReplayFast.packedGroup 6 0x914019c247027d005e12380178496005e066801780d2005e0588017811a032a008caf70023004400bc165002f027444640119e3e004657b80118032004657f80118096004607c80119b66004600f801195ca004600880179d56005e4688017817a005e3eb801782c6005e1258017848a005e02b8017809a005e57680179c5a005e103801782aa005e56b80179b9e005e14280178062005e57580179bee005e649801783ca005e3fe801781ae005e01980178016005e03b80179b8a005e0b78017802e014e3fb805380e6014e6b08053860e14ba026c247009b092c026c0cd009b2b94026c47d009b01fc026c2bb009b2bac026c0690249012e57f804b95ce134a00dc09901e5006600d80198096006657680198032013657380f880972bfc025c01b009701a4025caeb0097005418d401b8186006e123801b8496006e066801b95ee006e026801b82ca006e04e888c802f351c00bc44f02e1004612380118496004606680119ad6004606180118022005e00b801b8032006e026801b813a2bda00cc1550033014c00cc2470033092c00cc0cd003301a400cc29500332bac00ccaf700332bfc00cc0190037005400dc0ed0155005e6b58017802e006e575801b95da006e15d82f28033030c00cc9ef0033230434b4017848e005e1258017848a005e028801782ca2232008cae701f10036462801a800f2bdc003c093151d00060a180018596000639c8001800e0006000800d8576003657f800d802a00363f0800d911a00360b2800d801a004613e801182b616a2006caff001b018c006c8ab001b1bf4006c4d30ef9001e372804a80033734000c73900032a64000c13900031f5c000c163000306ec000c0ff00031ad4000cd5f0003050c000c2cb00030534000c1f500031eac000c7ad000338bc000c88d0003324c000cd3d00033dfc000c165000301f4000c167000304b4000c03f00032bdc000cf1f00033514000cd6900030444000cd5b00030bdc000c83f00033ab4000cdc70003370c000c7f700031fcc000c3ed00030fac000c00b00030d7c000c1210003001c000c0110003023c000c08d0003029c000c76f00030034000c057000336cc000c0e1000336f4000c00500032a5c000c28100030a4c000c0eb00031fb4000caff00033e34000cb0100031be4000ce9700030364000c0d100030fa4000c4d100030b04000c2cd00031f74000c909000321e4000cdf500031f84000c22b000300ec000c07700031b6c000c62500033a8c000ce750003185c000c68f00030b84000c35100030edc000c3a900031bcc000c17100030454000cd290003349c000c01300031e3c000c6d70003000400bc327160900460c080118222004657a8011819e00460b48500801b07d4006ce2f001b04e4006cd3d001b1eac006cc93001b04b4006cd45001b1eb4006c88d001b1ce4006c08d001b1dbc006c15b001b36cc006cae1001b02dc006c181001b0594006caf7001b0444006caf5001b34f4006c143001b0b2c006c00d00231f84008c2c100232c04008caff00232bdc008c355002311ec008c50100232414008c30905c9003657f800d82ca003657b800d8222003657a800d83020036268800d9f1a003654c800d827200363eb800d82c600360dd800d81fe00366af800d85ee00366e3800d8fee00366ad800d807e00366b4800d907e00366e1800d8fe600361f5800d86be00366de800d8fda00361f4800d9212003601d800d865a003635a800d87da0036005800d82420036756800d9efe00363ea800d84560036312800d9cea003602c800d9d4a0036347800d8a0200366fa800d95c20036124800d8486003602b800d868e003601f800d9ad2003678f800d95ee00360b3800d80fa00360b2800d82d200365b2800d87b20036026800d804e0036189800d80de00360a5800d802e003608a800d8de600361d4800d876e00361a8800d8d620036008800d859a00360de800d8df200363ee800d85c2003674a800d932a00361a4800c80232bdc008cb01002316bc008c90506a9001e0a6800783ea001e446800782ca001e57b80078222001e57a80078286001e03e80078e72001e16580078b22001e3f180078a16001e58080078546001e15e800780ca001e05b8007811e001e0468007814e001e0ad800781ba001e0038011868e0046367801195fe004628080118b7600461e3801189a200460088312800f1ce4003c14d000f07d4003c88d000f0594003c143000f0b2c003c7e3000f0194003cdcd000f0064003406580c6019637e80658b6a2672003c143000f0b2c003c591000f2c04003c1f5000f2234003caf7000f0594003c4c7000f1ce4003c50b000f1f8c003c6db000f0444003caf5000f023c003c08d000f029c003c76d000f1dbc003c15b000f0384003c159000f1d9c003cae1000f0374003c899000f03ac003caff000f001c032c69500cb019c032cad300cb13bc032c3c700cb0d54032c44700cb2a043f340079602001e11f800781e2001e1aa80078b52001e00380658dae0196553879c80331eac00cc1f50033223400ccaf70033050c00cc59100332c0400cc95d00330b2c00cc7390033142c00cc2bd00330a8c00cce2f00332a6400cc13900331f5c00cc163003306ec00cc0ff0033357c00ccd3d0033324c00cc12d0033351400cc2f70033371c00cc6b50033) (ReplayFast.packedGroup 6 0x1657b80058722001656b8005960200162768005800a006e30c801b8006006e57a801b802e006e0aa801b8902006e579801b813a006e07c801b816a006e016801b8252006e017801b9502006e267801b80d6006e452801b8a5a006e140801b8522006e143801b80821bba00acae5002b122c063401195fe004600d8011804600460b28011802200565768015802e00560aa801582fe00561228015848e0056125801595ee005607b81768023008c008c1650023006c008c0170023000c008caf500230014008c2450023091c008c24b00230054008c03100232bdc008c0b5002305dc008caff002311ec008c619002300a4008c0170023006c008c02500230b24008c4ed00230054008caf7002302d4008caff0023133c008c011006f2b8401bc11f006f08740f3403182ca00c61228031848e00c61258031801e00c60bb8af6802b006c00ac023002b059400ac017002b091400ac247002b092c00ac0150063003c018c17715ed005657f8015802e005600d80158046005657b8015816a0056008801595c20056123801582ca00561228015849600560bb8015816e0056012801589da00561648015800a005630c801580aa00565798015918a00565478015802a00c60c08031850200c62078031914a00c625b8a80802b008c00acaf7002b02d400ac245002b092c00ac165002b091c00ac01b002b005c00ac177002b02dc00ac011002b2b8400ac025002b13b400ac005002b186400ac055002b2bcc00ac8c5002b2a3c00ac2c9002b09c400ac0eb002b01a400ac01500631f64018c50b00631bf4018c21d006313b4018c00500630b24018c4cf00631344018c57b00631e340d24015804a005600a82fa804b006c012c023004b0594012c017004b0014012c245004b091c012c24b004b2c04012c031004b00dc012caf7004b02d4012c177004b2b4c012caff004b0044012c0b7004b0094025cae10097012c5794037803600de011803782ca00de00b8037848a00de1238037849600de007803782ee2bda018c01b0063008c018c1650063005c018c2450063091c018c24b006300c401bc00f006f05dc57b4031960200c6011803195ee00c60b28031800600c657a8031802e00c600d8031816a00c657f8031848e00c61228031849600c60bb803188f600c60028031811600a605b802982b600a61c28029820a00a61df87e6804b0914012c24b004b2bdc012c0b50389008e57b8023802e008e00d8023816a008e008802395c2008e03480238046009600280258086009605d8025815200960128029816e00a6077802986260eea012caff004b091c012c01b004b0914012c017004b092c012c177004b0014012c069004b02d4012c023004b0044012cae1004b010c012c0bb004b022c012c3b5004b18440724011811a0042011c00f0047028c067401b95d6006e00d802380922bfa00dc0170037000c00dcaf500372bb400dc06d0037055400dcaff0037122c00dcaf7003702d400dc01d003701b400dc0f900372bdc00dc0f70037027400dc8ab009d006675280198d1e006675080198542006642880199e46006674d801986c600664d5801990ae00661fa801982561f7200bcaff002f2b9c2694011815e005a001c02900072b94001c01100072bfc001401195fe004657b801195da004604e8011848e00461258011819a004607c801195ce00460aa80118062004603480118066004614280118036004605b80118022006656f801c80232c04008caf700230274008c2470023092c008c0cd002303e4008cae70023055c008cae1002300a4008cae50023004400cc47d0033008c00cc0df00332b7400ccaf30033011400cc0250031008e04e80239efe008e7c6802381c6008a018caf700632bb4018caeb006300dc00e402995ee00a61228029848e00a61258029806200a65768029813a00a6028802995d600a601b802981f200a6014817e80632bfc018caf700630914018c2470063092c018c0490063041c018404b81160152024c01500930aec179403180a22baa00bc0690195004657b8011848e00461258011819a004600b80118062004615d801195d600460348011859200465808011952e0046122801181ba004644c801180220126448804995fe012600a8049822e01260b2888c8063091c018c24b00630334018caed006301b4018c0f900632b9c018caf700630274018c15700630424570401795fe005e12380178496005e0668017802e00c6576803180da00c607c803195ce00c657b8031813a00c60ab803195c2042200cc0310201005e00a82f28023012c008c01900232b94008c011002f2bac00bc01700932b84084401180220126580804995fe012616b804985e6012600e804995ee00de56f80ec80630594018cb0100630124018c031006f055401bcb01006f1fa401bcae5006f091401bc247006f092c01bc18d006f01e401bca19006f052401bc471006f00dc026c0ad009b0474026c211009b02dc026c32101b50126123804984960126066804982ca01260ab8049804a01261df816a804b2b94012c47d004b1314012c499004b1244012c6ff004b2b94012c47d004b0efc012c247004b2bdc012c391004b0124012c7f1004b227c012c0b7004b0094026c06f00b5012604e804995ca01261228049848e0126024804d8ac601360818aea8067)))) (q (q (ReplayFast.packedGroup 6 0x3704012c4cf004b28f4012c485004b04b4012cd45004b05d4012c83f004b0324012c803004b2424012c023004b1494012c17b004b2eec012c739004b023c012c057004b0204012c01d004b0594012cf1f004b2bdc012cf7f004b3d7c012c39f004b2c04012c7f9004b3e34012c145004b23ec012c5e10051008e00d802395ce008e0478023814e008e02b8023899e008e00b802395da008e2238023807e008e57280239156008e0a3802395c2008e30f80238086008e44080238102008e47c8023803a008e0b280239e3e008e57b8023947a008e00280239efe008e1df80238a26008e1de802395e6008e2d980238112008e7c68023804600963ee8025804a00b67af802d8b1600b6099802d90a600b6580802980120312012c03f004b2b94012c001004b021400a402390ae008e37c8023801a04da00ec0171119006e2698afe802f22ac00bc06d002f2bdc00bc9a9002f027400bc005002f111c00bc0f9002f006c00bc017003b00f400ecae7003b2b7c00ecb01003b043c00ec0d3003b2bfc00ec881003b0b7c00ec15b003b04ec574401b803a2bfa00bc09515fd001657f800589a600160118005802e001657b8005800a006e567801b803600960b2802595ce00960538025811a0096047802595c2009648f802581ba009648b8025914600965798025808a00ba011c01700472bfc011caf700470014011cacf0047006c011c165004702cc011c0b500472bd4011ca4700472b9c011c08d00470384011c08f00472b84011c90700470244011c37700470f1c011caf700470014011c01b00470594011c00d00472bcc011c045005d005e00b802395ce291a00bc025002f00a400bcaf7002f001400bcacf002f006c00bc165002f030400bc01700472b94011c15d00472bd4011c02d0047008c018c07b0063126c018c35515c1008e57f8023802e008e57280238036008e0b2802395ee008e0ae802395ea008e0028023959e008e00e802395da008e0b48023817e008e26a80238a02008e2fb80238a2a008e2678023804600c60c080318f5a00c65748031843e00c61ff8031825e00c60248031859600c63be803195d600c63a18188805b2bfc016c017005b2b94016c01b005b0594016caf7005b0574016caf5005b11ec016c005005b2b3c016c01d005b2bb4016c4d5005b008c016c7ad005b2ba4016cb6f005b04bc016c0f5005b0124016c63d0ef900a657f84d2804b29e4012ca85004b005c012cae5004b008c523401795fe005e57b8017800a005e5678017803a005e01f8aec800b001400bcaff002f2bdc00bcae5002f0e4400bc01d002f00fc576400595fe0016580800595ee0016002801782d2005e059801795ea005e012801794e6005e56e801795b2005e5768017823e005e10c801788f6005e52380178bee005e2b9801789f2005e28a8017899e005e573801795d6005e18b8017802e00a65748029856600a6045802985920cc2012cb01004b0014012c169004b2bfc012c01d004b2bb4012c0250053291c014c029005b28e4016c55d005b14d4016caeb005b005c016cae9005b0b2417940178f5a005a014c00500532bdc014c0b300532bd4014c47b15fd00965738a46800b006c002c165000b0094002cae7000b01ec002cae1000b010c002c02f000b0014014ca8300532a144434005803600160b28005804a0016573800580f600165708005808600165808005805e001657f8005814a00165768005805200165758005805a00164438005914a00165398005800a00c606a8031827a1dea017caff005f2bdc017c447005f00d4074402d803600b60b2802d95ee00b653c802d823600b6002802d800628ea014caff00532c04014c0a505f5009657f84d280472b9c011ca3d0ef5006e00d802380da223200dcaf700370e4400dcaff003700744184017800a121200aca3d002b00fc00ac015002f01b400bc01700370d9c00dca2d003728bc00dca1500372bdc00dc01b00470884011c7c900472bac011c12700470594011c10b004700e4011c169004702d4011c0bf00472bd4011c31500470bec011c2f300471404011cb0100470b2c011c1810047021c07a401b947a006e01f801b802e006e1b3801b945e006e516801b95fe006a00bca3d002f00fc00bc015002f287c00bca21002f2bfc00bc06d002f005c00dc03f003701b400dc2eb0037059400dc10b0037291c00dc0710269005e57f80179416005e5108017943e005e1108017845a005e3e480178c5e005e575801785f6005e17580178092005e17980179602005e0b2801795ee005e57480178596005e085801781ea005e528801792ca22a200ac715002b288c38e401181ae00460418ae8800b2b9c002c6c9000b2b84002c043000b0644002c1cb088d000e008800395ca000e57f80038006001600e8005807e2bb2001c003000b2bb4002c011000b00fc57240038006001656f8af680070044001cae50007000c002caf5000b2bfc002c48b000b005c002c247000b2bdc002c0b5000b0e44002c005002b2bb400ac14f002b012400ac07f002b2bac00ac2c9002b0b2c00ac069002b00cc00ac0eb002b2c0400ac06f002b2a5c00ac173002b083c00ac7db002b1f9c00ac05f002b018400ac3bf11bd001600880058006001657a800595fe001600a800586ee0016223800595fe0016008800595ca) (ReplayFast.packedGroup 6 0x2024003c00b000f1fec003c805000f0d7c003c121000f133c003cf7f000f25d4003c459000f39fc003c00700130024008cb0100231f4c31d40098bc2002602c80098076002678f800992ba00262d780098d86002605f80098b620062003c017000f2bb4003c03f000f2b94003c01b000f2b9c003c01d000f0594003caf7000f0574003caf5000f22ac003c1b3000f28f4003c77d000f2e54003c1e3000f111c003c001000f0c3c003c167000f057c003c4cf000f2654003c09b0361000600b800195da000601f800195ca000600d800195ce000651e80019156000657480018002001e4c881b28003005c000caed000300fc000cae50003006c000cae7000322ac000cae90003051c000cae10003010c000c8810003111c000c61f00030074000c16500032bdc000c08f0003029c000c001000f0bec003cb01000f001c004c5b3001300a4004c01100132eec004ca8d001305ec004c45900132a04004c00915e9004657b8011803a00460b28011802e00465768011807e00465728011803600465738011915600465748011828e00465708011811e004605380118002004617d8011960200462238011800e00462d98011805200467af8011899e004630f80118086004644080118102004647c8011800a00467bf801190ae00467c680118fba004642980119c5e00466d980119ad2004669e8011801e0046091801182c6004633f80118f5e00466e28011803e00466e680118fee00461f6801180160046649801189a200460088021821a008603b802182de008617380219ac200863b0802182ea008641f80219b8600863f9802187d600861af8021824200866de80218fda00861f48021921200861ff8021812e0086165802180ae008605b802182ce00860af80219e3e0086234802191a600865d5802182d2008624b8021892600862d78021802600861df80218bc2008608a80218042008e5b98023878a008e03380238c4a008e14b802382220cea003c017000f38bc003c01b000f36cc003caed000f00fc003cd69000f34f4003cae9000f2b9c003c00f000f048c003c163000f19fc003c7af000f3714003c01f000f3734003c7f7000f0fb4003c00b000f324c003c4d1000f029c003c011000f0004003c10d000f01dc003c16f000f0b9c003cd61000f1d84003c4cf000f2b94003c175000f20fc003cdc3000f1fcc003c3eb000f0d7c003c121000f36f4003c7ed000f0fa4003c909000f111c003c8ab000f051c003cae1000f187c003c3ff000f025c003c2fb000f2c04003c08f000f015c003c043000f2204003c081000f0074003c167000f057c003c165000f3c7c003caf7000f0014003cf7f000f2bcc003c355000f0ef4003ca33000f2bd4003ceab000f05ec003c0b3000f2eec003cb7d000f001c011cf5f00472eac011c0a10047065c011c01300473a54011c11500473e34011c3c5004707c447d4001802e00067178001803600066d9800195da000601f80019ad2000669e800195d200065738001801e0006091800182c6000633f80018f5e00066e28001803e00066e680018fee00061f68001801600060478001814e000602b800189a20006008800199260006223800195ca00064558001828e000657080018c3e00060218001910200060408001803a00060b28001899e000678f800195ee000651e8001800a00067bf800195d600066fa80018272000654c8001890a00064028001825a000603b80019abe00061af80019a8a00060ba80018ec2000609080018456000641f80019b82000631280018192000640180019212000601180018a4a00060bd8001977600065be800180020096023802595ea00967558025818600960888025802a00967af8025873e00965d58025832e009674a80259f1a009630b88fa8003005c000caed000300fc000cae50003006c000cae7000322ac000cae90003051c000cae100032bdc000c4470003187c000c04300032204000c08100030014000caeb000338bc000cdcd000336cc000cd69000334f4000c00f0003048c000c163000319fc000c7af00033714000c7f7000337d4000c80500030d7c000c01f00030fb4000c00b00030484000cc93000328f4000c485000304e4000c12d00033514000c22b00031894000c4d10003029c000c011000301dc000ca990003357c000c76100033704000c4cf000305d4000c83f00030324000c80300032424000c02300031494000c17b00032df4000c02700032eec000c0b700030414000c0fd0003023c000c05700030074000c16500033c7c000cf7f00030094000c02900032c04000c6f900031ca4000c001005728b4015ca1f00573e34015c71b005701d4015c7dd00571b9c015caf50057044c015c46700570454015c33d01f5000600b800195da000601f800195ca000600d800195ce00064558001828e0006570800195ee00060b28001811e00060538001804e0006014800196020006000802b81c200ae0a58218800301a4000402995a600aa012c017004b2bb4012c03f004b2b94012c01b004b2b9c012c8ab004b051c012cae1004b010c012c881004b111c012c61f004b0014012caeb004b38bc012cdf5004b003c012cc93004b1344012c0a7004b0044012c139004b01dc012cdb3004b35a4012cd3d004b048c012c163004b19fc012ca99004b357c012c761004b)) (q (ReplayFast.packedGroup 4 0x1e0478007814e001e02b80078f5e001e6e280078ff6001e402800786be001e01d8007803e001e40480078016001e0908007803a001e0b3800782be001e0b280079e3e001e7bf80078052001e7c680079ebe001e5d580078982001e094800791f6001e04f80078d62001e009800782320d42001c01700072bb4001c00100070124001caeb0007000c003c01d000f0594003caf7000f00fc003cae5000f006c003cae7000f28f4003c8ab000f111c003c77d000f0574003c743000f2bd4003c009000f2c04003c00d000f001c05c400d807e0036572800d82ba003657a800d801a00461aa801195c200460578011802a018a006c5e10019002600280098c760026164800981ce0b8a003c017000f2bb4003c03f000f2b94003c01b000f2b9c003c01d000f0594003caf7000f0574003caf5000f11ec003c001000f0124003caeb000f28f4003c8ab000f1df4003c743000f000c003cf8d000f111c003c5b3000f38bc003cd3d000f113c003c4d1000f0014003c131000f0504003c7d7000f058c003cd31000f3514003cdb3000f35a4003c1b3000f2e54003cdcf000f08ac003c625000f3ab4003cdf5000f0dfc003ca99000f357c003c761000f3704003cd5b000f20fc003cdbd000f1fd4003c803000f2424003c01f000f1ebc003cdc5000f) (q (ReplayFast.packedGroup 3 0xc002c08d000b056c002cae1000b12a4002c005000f2c04003c4ed00b9001600b80059c5e001657680058002001602480059bea001600d80059b66001601f80059ad2001669e8005889e00161bf800595ca00165758005953200166af80058ec200166e0800589a200162238005800a001e09880078282001e3eb800782c6001e69880079a8a001e6ad8007907e001e6de80078fea001e40180079212001e06b800795ce001e0018007801e001e649800780ee001e0b880078de6001e1d480078e02001e40080078c4a001e73a800782b6001e2d48007835e001e11d800795ee001e046800795c2001e01380078952) (ReplayFast.packedGroup 0 0x2bfc000c01b00032b9c000c01700032bb4000c0010007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000100001000000000102220001000000001101020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000100001000000000102220001000000001101020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000100001000000000102220001000000001101020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 48, 56, 60, 96, 113, 117, 121, 128, 168, 188, 252] 0x1000000000000000100001000000000102220001000000001101020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 24 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 23) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 23 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 58 ≠ false
    have hv : Q7.OrbitH7.ext p d 58 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 60 ≠ false
    have hv : Q7.OrbitH7.ext p d 60 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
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
    exact (j2.mp hpred)

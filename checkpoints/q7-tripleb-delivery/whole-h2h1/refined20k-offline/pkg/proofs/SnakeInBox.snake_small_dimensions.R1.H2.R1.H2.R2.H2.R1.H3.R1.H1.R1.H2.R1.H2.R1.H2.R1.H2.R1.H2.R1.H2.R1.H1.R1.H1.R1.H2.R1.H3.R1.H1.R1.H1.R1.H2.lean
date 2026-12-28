import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1e61cc29833) (leaf 0x11161b434))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ee2dc59837) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ee3d479873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x145683504))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xdf5b724c)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c0600b806) (leaf 0x1f23a4738e5)) (.fork (leaf 0x10f18d) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11e88c)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x4f01e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xfbdf025c)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1ea394718c5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb155b2b4)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f23dc738b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xecdd2254)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xe615429813) (leaf 0xd159b244)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1762d4598a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x106e06262)) (leaf 0x1b235c4c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 15, 3, 27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 0 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 9 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11762726c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1be35c678c7)) (.fork (leaf 0x1722dc5a899) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1c22844f899) (leaf 0x14585a))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe5dc4250)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac658ab)) (.fork (leaf 0x14224447889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x120890)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3a473867)) (.fork (leaf 0x15226444809) (leaf 0x126645274))) (.fork (.fork (leaf 0xd214424809) (leaf 0xb956b236)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x10d1a7) (leaf 0x1498e2))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf45e1258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x142854))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xd85a9248)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xea1942a845)) (.fork (leaf 0x17a2e45a895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf61d439853) (leaf 0x10ce12266)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 2 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0xf21d439865) (leaf 0x114621440))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148689288))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe2dbe24e)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1f23a472869)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0x11f88e)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x6d05a)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfedf625e)) (leaf 0x1ee3646b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x14622c41803) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xb5563234)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16a2b452825) (leaf 0x148860))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x117195) (leaf 0x141852))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xd4da2246)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xf60f41d81b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1021c436831) (leaf 0x109e0c416)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 1 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(bitC h 9 1 5 (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 10 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 25 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1be36c6b8d3)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x10e1a1) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1298a2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xcd593242)) (leaf 0x1181c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x19222424809)) (.fork (leaf 0x1e22c456891) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x103e00260)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11d80a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622a452889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xf85e925a)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x1121ef)) (.fork (leaf 0x1722844c889) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xdbdb035e)) (leaf 0x1ba3446684d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x17e2e45b897) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x134838)) (leaf 0x1141dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 12 4 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc59873)) (.fork (leaf 0x17e2844f89b) (leaf 0x146685508))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xe05b9370)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x1e23a4728c9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13065927a))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xc3d802fe)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x5b036)) (.fork (leaf 0x1d62ec558a3) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xfcdf23e2)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3a472865)) (.fork (leaf 0x102a03) (leaf 0x1398c2))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xb355f2bc)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xee5d53a8)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xd2d9e33a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x620bc1682b)) (.fork (leaf 0x1e62d4598a3) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x108e0a264)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 13 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(prev h 5 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 21 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 0 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 9 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1e6394718a3)) (.fork (leaf 0xfe1dc39867) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x14227c48821) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe75c738c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1d638c658ab)) (.fork (leaf 0x16224446889) (leaf 0x13666527e))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xcb58f240)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x18620c21803)) (.fork (leaf 0x1e22c4568a9) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x102dfe260)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1d239c53867)) (.fork (leaf 0x13623445883) (leaf 0x128649276))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xbc5712e0)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023f4768dd)) (.fork (leaf 0x15229c52889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x12d82a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1b22644b889) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12581a)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1a233c2884f)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x10de14266)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 7 6 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 3 4 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 126 [128, 118, 110] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1d639c728e3)) (.fork (leaf 0xea1cc32855) (leaf 0x115623444))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1f23d4798b5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe3dc037e)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x10e1e9)) (.fork (leaf 0x11218f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xc758730c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x610a212422843084)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x14c868))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xffdf825e)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x18628c41803) (leaf 0x124e42274))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11b806)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x106121) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xd65a5348)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1e62ec59893) (leaf 0x151872))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x10ae0e41a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 14 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(bitC h 51 1 0 (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 6 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 2 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 10 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e43a869) (leaf 0x138840))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3cc728e3)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1c62cc51883) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xeadce252)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1a625449883) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xcf597242)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xde13c1780f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x10616d) (leaf 0x105603262)) (leaf 0x1f23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44680d) (leaf 0x12c651278))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xc05792f0)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x85)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12e8ac)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x105125) (leaf 0x2023c4778b1)) (.fork (leaf 0x17627c4d88b) (leaf 0x144681286))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xdd5b324a)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x110619430)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 8 7 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 2 (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 4 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(prev h 27 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be36c6789f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2dc53837) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14227c4d897) (leaf 0x145e84506))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdfdb824c)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1d239c728a9)) (.fork (leaf 0x11318d) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xc357f23c)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x5702e)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfc5f13e0)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1ca38c628a5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xb255d2b8)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1478de))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xeddd4254)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x103153) (leaf 0xd1d9c336)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xde19c17827)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x132834)) (leaf 0x10e1d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 13 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 5 4 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 21 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 0 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 17 5 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 40 0 1 (by decide)),(prev h 9 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 25 0 (by decide))⟩,(bitC h 43 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1d6394718a3)) (.fork (leaf 0xf21dc39867) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1722dc5a839) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1822844f891) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe65c5388)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1a224447889) (leaf 0x13f84e))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xca58d240)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x12620c09803)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239c638a7)) (.fork (leaf 0x1922a444809) (leaf 0x13b846))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xba56d236)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x110a1f)) (.fork (leaf 0x1161a7) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xf55e3258)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xd95ab248)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xa213c2684b)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x152874))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x10d613266)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 7 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 2 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(conC h 7 (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 11 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023846c8d1)) (.fork (leaf 0xfa1d439865) (leaf 0x114e22442))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xe35bf24e)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1d239454869)) (.fork (leaf 0x10d18f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0xc6d8623e)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x79072)) (.fork (leaf 0x17a2c45688d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xff5f725e)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14624c41803) (leaf 0x13a844))) (.fork (.fork (leaf 0xb212423809) (leaf 0xb6565234)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2a4538a3) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1da394668ad)) (.fork (leaf 0x16e27c4c897) (leaf 0x13d673282))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xd5da4246)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1e62dc59893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1021c434831) (leaf 0x10a60d418)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 14 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 6 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 22 5 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 1 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 10 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 25 6 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1e63ac718c3)) (.fork (leaf 0x106a0b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1d239c728e3)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ea3945a875)) (.fork (leaf 0x1c629c51883) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe9dcc252)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x13625449883) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xce595242)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xba1340e80d)) (.fork (leaf 0x1e22c456831) (leaf 0x168eca592))) (.fork (.fork (leaf 0x2d83b03e0700da1a83202c) (leaf 0x131832)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de39c63867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbf57723a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2023e470881)) (.fork (leaf 0x1d22a452889) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xf95eb25a)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023c4778e9)) (.fork (leaf 0x17627c4d893) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xdc5b1360)) (leaf 0x1ba3346284d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x154878))) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x10fe18268)) (leaf 0x1181dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 8 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 22, 118] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 4 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 12 5 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 27 3 (by decide))⟩,(bitC h 45 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x116a2b)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1da394568a5)) (.fork (leaf 0x1ee2dc53837) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12781e)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x1e23a472869)) (.fork (leaf 0x19e27c4780f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xc4d82302)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x6704e)) (.fork (leaf 0x1622b45582d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x12f8ae)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0xb4561234)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xea19422825) (leaf 0x12b826)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1da3ac668ad)) (.fork (leaf 0x111195) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba15429845) (leaf 0x123896)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762dc598a3) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x10960b414)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 5 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 1 2 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 18] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d639c718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x1378be))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1b235c6a8d3)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c22844f821) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe7dc838e)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x121812)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1322240c809)) (.fork (leaf 0x1822c456891) (leaf 0x14d86a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1035ff260)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ee39c71867)) (.fork (leaf 0x15623c45883) (leaf 0x12964b276))) (.fork (.fork (leaf 0xd613425843) (leaf 0xbd5732e4)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1722a453889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xf75e725a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x10d1ef)) (.fork (leaf 0x1722644a889) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xdb5af24a)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x153876))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x10e615266)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 8 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 3 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 20 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 12 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 26 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1ea1d439855) (leaf 0x1368bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1da394668c5)) (.fork (leaf 0x1822e45b8b5) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xce19431823) (leaf 0x128820)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1111e9)) (.fork (leaf 0x11718f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xc8589310)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x640a813024043084)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1646c1298))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1005f93f0)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3a4738c7)) (.fork (leaf 0x15224444809) (leaf 0x125643484))) (.fork (.fork (leaf 0xd212422809) (leaf 0xb8569236)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x2023e47a8d9)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xea15422815) (leaf 0x124898)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xba15426845)) (.fork (leaf 0x1722d4598a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xee1d439833) (leaf 0x1338b6)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(bitC h 51 1 2 (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 6 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 22 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 2 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1d2394718a5)) (.fork (leaf 0xfa1ec3986b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc738e3)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x12a824)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23b4758e5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x122894)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x105e04406)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xc157b2f4)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x87)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xfb5ef25c)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023c4748d1)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12689c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1da3345688d)) (.fork (leaf 0x17e2dc59837) (leaf 0x15587a))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x110e1a432)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 4 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(prev h 27 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be36c6b85f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xdf5b736c)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x1d239c728c9)) (.fork (leaf 0x11218d) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xc2d7e23c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x5602c)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfbdf03de)) (leaf 0x3d06e0d81aa3104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1ea39471865)) (.fork (leaf 0xfe1ec3986b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xce12423843) (leaf 0xb1d5c2b6)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14785e))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xed5d3254)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x2a43482d0560a814c21012) (leaf 0xd1d9c244)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x7e0dc17827)) (.fork (leaf 0x1762d459893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x107607262)) (leaf 0x3b03e0700d91a83204c058))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 13 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 5 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(prev h 21 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 0 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 17 4 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 45, 33, 9, 105] (by decide)),(inc h 9 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 24 7 (by decide))⟩,(low h 108 [106, 112, 100, 124, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x11762744c))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x1de39c678c7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x14227c4c821) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe65c5250)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16224447889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc9d8c240)) (leaf 0x1ae31c61847))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11620c05803)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x101dfc260)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1ee3a473867)) (.fork (leaf 0x19226444809) (leaf 0x126e46274))) (.fork (.fork (leaf 0xd216424809) (leaf 0xb9d6c236)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x10ea1b)) (.fork (leaf 0x1111a7) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf4de2258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xd8daa248)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xde19c27847)) (.fork (leaf 0x1ea2e45a895) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x10ce12422)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 7 3 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(conC h 6 (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846e8a1)) (.fork (leaf 0xf21d439855) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x148689510))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe2dbe37a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239464869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xc658523e)) (leaf 0x1151c5))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x72064)) (.fork (leaf 0x17a2c4568a5) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xfedf63ea)) (leaf 0x1ee3646b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x18622c41803) (leaf 0x12363f272))) (.fork (.fork (leaf 0xa212423809) (leaf 0xb5d64234)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1488e0))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x16e2644b893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xea15429815) (leaf 0xd55a3246)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc598a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x10a60d264)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(prev h 14 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 86 [88, 82, 94] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 22 4 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 1 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 10 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(inc h 25 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e639c718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1ee3cc6b8d3)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15629c51883) (leaf 0x14685c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe95cb252)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xcdd94242)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1622b448831) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x103e003fe)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2444688b) (leaf 0x13c848))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11d88a)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1722a452889) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xf8dea25a)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x114a27)) (.fork (leaf 0x1b22844c889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xdc5b124a)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xee1cc33863)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x1348b8)) (leaf 0x1151dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 8 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 12 5 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(bitC h 45 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x16e29c4b837) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1e638c59873)) (.fork (leaf 0x17e2844f88f) (leaf 0x144858))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xe0dba24c)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23a4728a9)) (.fork (leaf 0x19e27c4788b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc4581300)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x6604c)) (.fork (leaf 0x1d62ec5588b) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1ea39462865)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x12163b272))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11a804)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0xeedd63aa)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x10f195) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb215429815) (leaf 0x123816)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1e62d459893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x10960b264)) (leaf 0x1ba36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 13 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 5 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x13783e))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1de3ac678cb)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1822844f821) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe7dc8250)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x1a224446889) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xcbd9031e)) (leaf 0x10d1c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12222408809)) (.fork (leaf 0x1622b454831) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x102dfe3fa)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de39c71867)) (.fork (leaf 0x13623c45883) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xbcd722e2)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1622a453889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x12d8aa)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422644a889) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12589a)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x10de14426)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 23 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 3 5 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d439865) (leaf 0x13683c))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba354668c5)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14968b514))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe45c124e)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1101e9)) (.fork (leaf 0x11518f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xc7d8830e)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0xffdf83ee)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x13224444809) (leaf 0x125643274))) (.fork (.fork (leaf 0xb212422809) (leaf 0xb7d68236)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x13e675282))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x124818)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x20230440841)) (.fork (leaf 0x17a2e45a8b3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xee1d439853) (leaf 0x133836)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 14 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(bitC h 51 1 1 (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 6 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 22 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 2 2 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1da3a4728e3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1388c0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1de3ac738e3)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1111f5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeb5cf252)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16626c49883) (leaf 0x140850))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x122814)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba1540e815)) (.fork (leaf 0x16e2d459893) (leaf 0x14e86c))) (.fork (.fork (leaf 0x10716d) (leaf 0x105e04262)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce31c53867)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xc0d7a2f2)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xfadee25c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023c4768d1)) (.fork (leaf 0x1b627c4d88b) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xdd5b3364)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x110e1a268)) (leaf 0x1c237c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(bitC h 57 1 2 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 4 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 12 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c6789f)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x1358ba))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2dc4b837) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1ee3cc71873)) (.fork (leaf 0x14227c4d88f) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe05b924c)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x1d239c72869)) (.fork (leaf 0x13e2444788b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc357f2fc)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x5a034)) (.fork (leaf 0x1d62b45588b) (leaf 0x1606b9296))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xfcdf225c)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc3583b) (leaf 0x139842))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xb2d5e2ba)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16a29451825) (leaf 0x15269d28e))) (.fork (.fork (leaf 0xd219422825) (leaf 0xee5d5254)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3283505a09c13025442014) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xba1642a853) (leaf 0xd259d338)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee19c1b827)) (.fork (leaf 0x1762d459833) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1328b4)) (leaf 0x1ba36c698cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 13 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 5 4 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 0 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [81, 90, 18] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 74 [76, 78, 66, 90, 106, 10] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 9 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1e6394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x11862926c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1a233c668cb)) (.fork (leaf 0x1822e45b8a9) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1c22844f891) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe6dc638a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xcad8e240)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0x14620c11803)) (.fork (leaf 0x1822c4568a9) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1025fd3f8)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c63867)) (.fork (leaf 0x11e23445883) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xbbd702de)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1171a7) (leaf 0x159eac556))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xf5de4258)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1722644b889) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xd9dac248)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xda1ac2684b)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1e61d439863) (leaf 0x10d613424)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,⟨(up h 92 [91, 96, 84] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 7 5 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 11 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x202384688a1)) (.fork (leaf 0xfa1d439855) (leaf 0x11562326a))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe3dc024e)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d03e0780e91cc32054068)) (.fork (leaf 0x11018f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xc758723e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2b44682d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xff5f73ec)) (leaf 0x1ee35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x18624c41803) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xd212423809) (leaf 0xb6d66234)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x112a23)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1da3946686d)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb215422815) (leaf 0xd5da4346)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e62ec598a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x10ae0e264)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 14 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 116 [115, 120, 124, 100, 84, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 6 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 86 [94, 70, 22] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(prev h 22 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 1 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 25 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e43b869) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1662ac51883) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xea5cd252)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16625449883) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xced96242)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xda1341680d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x1318b2)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2b44888d) (leaf 0x12be50278))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xbfd782ee)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5)) (.fork (leaf 0x1722c454889) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12e82c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b627c4d893) (leaf 0x143856))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xdcdb2362)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1722dc4b837) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x110619268)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 8 6 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 12 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8d9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11462126a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x13e26c4b88f) (leaf 0x147e88288))) (.fork (.fork (leaf 0x10aa13) (leaf 0xe25bd24e)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x13e84c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f80e)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x6a054)) (.fork (leaf 0x17a2b45582d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0xfe5f525e)) (leaf 0x1b235c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x12622c41803) (leaf 0x12263d272))) (.fork (.fork (leaf 0x109147) (leaf 0xb4d62234)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x12b8a6)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da3ac6686d)) (.fork (leaf 0x114195) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xd45a1246)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x1622b41882d)) (.fork (leaf 0x1762dc59893) (leaf 0x150870))) (.fork (.fork (leaf 0x108a0f) (leaf 0x109e0c264)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 14 3 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 6 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(inc h 1 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(bitC h 9 1 3 (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 10 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 25 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d639c718a3)) (.fork (leaf 0x1ee1dc39867) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x129822)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x121892)) (leaf 0x1151c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x15222414809)) (.fork (leaf 0x1822c456831) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x15626c45883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xbdd742e6)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1d22a453889) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xf7de825a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1101ef)) (.fork (leaf 0x1b22644a889) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xdbdb024a)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd219c32863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x10e615428)) (leaf 0x10e1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 8 1 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 3 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 20 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 12 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 26 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21d432855) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1822844f899) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1288a0)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x12223c46889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x120810)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x130830)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x19224444809) (leaf 0x125e44274))) (.fork (.fork (leaf 0xb214424809) (leaf 0xb8d6a236)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023e4748d9)) (.fork (leaf 0x34c398570a814e28843026) (leaf 0x149862))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1161ed)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xd7da8248)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xda19426845)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 2 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 83 [84, 81, 87, 67, 115, 19] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d239471865)) (.fork (leaf 0xfa1ec3983b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb0d5a2b2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x15069928c))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x12a8a4)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1e23b4758cd)) (.fork (leaf 0x16a2644a893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd0d9a244)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19416825)) (.fork (leaf 0x16e2d459833) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x106605262)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e23a4738e5)) (.fork (leaf 0x10e18d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11e80c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x4e01c)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xfb5ef3dc)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4d81b) (leaf 0x145683286))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xdedb624c)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2cc4b837) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x11161b268)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 114 [113, 116, 50] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 0 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 9 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 13 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9b6137826c89db1e6c14a87a089d704441b144e9932a1724273c923121d139608281b089ab169c2d684a889a70d142a085810a751326350879a897f07d44ea81ee89771e8c51287a0897305d44c244b7923a236c4b644b58c92192c4d044b39246249c17144b1906220cc19444af8e4a1c7c19a44ad885a100a254c7ab095112ae3f187dd134112a63d7833484db09b418944a7926e248c20544a58362271c0d644a38e322632250c97f060a01e405d449f92fe0c1403e80ba89370b0415f8312883b264420e449985460aa419944979c2e389a1fac3f518a5124e1fa8c5089230fd4627448f87ea313223ec3f518950e761ce8b6688f70e745b2446f873a2d8a236c39d16c111ae1ce8b5e876f0edc5ac4469876e2d5a233c3b716a911961db8b5288c70edc5a843bf877e2cea230c3bf1671117e1df8b3688bb0efc59a445b877e2cca22cc3dd15c9115e1ee8ae288ab0f74570445387ba2b7a228c3bb15850f461e88ab2889f0f4455843d387a62a921f4c3d315450eae54a83e907562a1a221c3e9150511064be86a8887b25e4264443992fa123a21bc97908f509364bd824c81eb25dc07a40f192ee03c2041c97b010510be3f28990847b08f43418992884b264420ec7fd0f9d105627e863e882325fc01f80ba87ff149429389a087fb0d0426084bc87eb311c0008c4887e32cf42a88b3e87cb05c44c243d580f201d21e6c835106e0ca20a9c1530b45011e4c5827d008e0a121dfcb2f068a2cc21dbcb4d169e044e0898984874f2cf44e08b3e87472da45b5839f827e26121cecb5b06fe2d72005c00b161a2c6a005c3f107460f7457383d715b20f5456483d115720f341cf83a7076e0efc1ce800b1c4a388c524400b8016295a1cec39d14c90efe1df8a6e876f0edc53e43a7874e2a321cfc39f15390f361e68aaa87470f741eb83bb07a20f4c57c8afb15d62b9456a8ad7159a2b145598aa507ca0eac1d18a85150e2a0453a81a714e50f9654a83e515210fc657e8b0a87d30fa4538833f14e50fa61d18a7487cb143c4c043dd95b60dec56e43d787760f5456343bb87ae0f741dd83ab07462a5c54c8a91150a2a1c5408a7502de29ca1eec3d3154d0f5e1e88ab487ab0f541e983cd15510f561e88ab687a72a7c0018aa087a32ab41a08aae879b0e7c1dd8a9a873f0e9c1cf8a8a874f0edc1d38a7a876f0efc1db8a6c877f0efc1e68e231c42291a1e6c00b14a90efe1ce8a6287770e7c1d58a88873f0e9c1cf8a78874f0edc1d38a6a876f0edc1dd8e211c3e29121ddc00b14a50ede1ce8a6087570e7c1d18a76873f0e9c1cf8a68874f0e9c1d58e1f1c3a290a1d5c00b14a10e9e1ce8a5e87470e7c53383a3074e386c70c8a3e874f002c52643a3873a296a1cfc39f0746387470d8a408747002c527439f94ba0e764bd8a58801725dc5254009801227ec0054397801227e40054395801227dc0054393801227d40054387801227b400540078012276c0054005800a26c4003437f800a26bc003437b800a26b40034003800a26ac0034001800226a400143458002269c001434180022694001433f8002268c001433592fa25e44ce433392f625dc4cd432992f225f44cc431392ee25ec4cb4311801625d4004430d92e2002a17ac96f00150bc64b5800a85df259c00542df92ba002a16ec95900150b6e47c800a85ab23d400542d19026002a167c80f00150b363628006858f1b0400342a18d7e001a14ec6bd000d0a6635c8006852b1adc00342938d6a001a148c6b3000d0a263338002850f198c00542798cc2002a13bc57b000d098e2bc800684c315dc003425f8aea001a12ec573000d096e2b8800684b315ac00342578a72000a12ac5370005094e279800684a313bc003424389da001a118c4eb000d088e2728006844312ec001421f896e000a10ec4b50005086e2568006843312a40034217894e001a102c4a5000d077e251800683af128400341d1893e001a0e4c46f0005070e2358002834f11a4001416f88ce000a0b6c00708ca00120b5c00708c600120b4c00708c200120afc00708be00120abc00708ba00120aac00708b600120a7c00308b200020a6c00308ae00020a1c00308aa0002093c00308a60002092c00308a20002091c003089e0002090c4390011047e21b8008823b0f54004411b87a2002208cc2630009045e1308004822b097c00240f384ba0012071c2590009038612b800481bf095400240dd84a6001206dc251000902c61118000815f087400040ab84320002050c1250009027e0918004813b0484002409b823e001204cc11b0009025e08c8004812b045c0024093822a0012048c0dd0001023e06d8000810302840024073813e0012038c09d000901be04d800480db0264002406b812e0012034c0950009019e049800480c702440024061811e001202fc07100010176037800080b701b4000405980d6000202bc06900010156033800080a7018c002405180c20012025c05f0009011e02e8004808b016c002404380b20012020c057000900be02a80048057014c002402980a20012013c027000100960028025000d008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x392170c2e1131d0b96172898e85d70bac4c74315870e0c52174c2e9131d15f61bf857c8dd30d0403a40b9817225fa061c0c312fd02ee05d897e817b02f44bf40c1818225fa13ec27d131500b619f802c82ef05dc4c2427b84f6262a132c00504c91b7e1ad899286a30d444c9435786ae264a1aac355132505ce0b9898482c7058c4c1415d82ba260a032c00300c905660ac898282c305844c1455d822625f42ae453b868a14ea10ac00704291b563e78990850b0a144c542838506262a13fc27f13151b1e42989928d8b21544c9459f8b3e260a2ccc599130516862d089828b37166c4c146c390ae264a360c39712d90a7e14f898c801300244b946bf921a26522f3c5e7130d146642689928a2f24544ca451592222652289c90f1329101620289948a23145c4c044bd868212f223cc5111301117e28c898088ab144c4c0444d8a2a260201fc009089900f601f803d131611e44c143d388be11545938afd13022c345888b0107a62ba457584ff89fe264222acb0d08a909d668585a51a19056e0ad898284e709cc13a83128d7b16cc25446bb93221f3c51485d28a37014c020851a8d73014419946698cd22a4a22ac4551629106e20d8dea8d6f106c6f446578cae2afa0b8c171159d1ad60c389848d67238445b46af931600e4029827e8d5b261c31085ea855732ec1558cbc8c4b2fc43128bf28d57261c30f85490bdd1aa668587b11a191a7e400898081c7262c13e80e304fd1a5600283328d2730b41078c2a8d1b2ffc6008bf117e62f944eb8bdc8d1732ec3938cbc85030a044c5468782220daa048c98b050a26d4140408f8122023c1f246858472263a341c1af03520dac03382f0891b12344c0417982f22612340c91d1232268233bc9910956174a335c7ad0f522682256c4ad13291316262850592fe030c4da80be88ff264c11c841906a511c61e1812f0721115e2c08587065111464b1847e87bb07ec0f643d7834a068c18943bf89c214421ddc2f70f62263a1dbc5890b160ca21d3c993063e0e641a9439d867e11c2159ccbb056632f2053c9910f9d002e1d3866b073a0edc1e88b4b077e115c228800b07760f5c1ee8b2b165a2bf42828ae9163a2aec053897e8a0b2b0c56b867715d62c7c5668505130119de5728ad315c62bdc5838b0d162d11462288af315fa2c1222bcafd08ae2c1c58c800b165919ae1d18b74874f2e245c3866b16ee0e9c5bc466b87a22d1c234847b08c30e8c5b943d188c219ac22a8b1907a2115c584466b965211545868b1488ab0f4457e8b0487a70eac57743d18756114457a43ab88aa19ac33b83d107a619a41d546778cae2b02335c17115a119a63348981151e12345484669931a2614548804f151d199e61c800718751996639800518e9198e4c88c810dca320a330c9911a8a200c6a145338cc214cc4c98dbd11ae36ea330c98b0cc214cc4c98dbb11b236f2330c9831b760ecc6de45339b760ebc6de441b8836379c2f98de48837264c2998de708363792299c5331329197670383971c11116670780091c21115e2288af708b205c41eb8ad488a3115c32e865708a119760b88ad28caf2aec4c38abd09e625fa327c64f18ce092c632464f931a31943538c668c8f261c49081758a9e179a0b8cacb09c62b3204ac98502e202540ba462f866a0dec199462b93260a64148884c8c53238c46088b48c4f22dc51588b08c37106c30cc5ed130d185e2a785ec8c17044c271860b03510aee15d86158e4e262a309cd9906fa366a308c99310a6287c42a45e58bca261a307c2bd056a0cca301cbf117e618dc4c3441b883617cc4c94409881226522fec995128e20ac48645f590462094194459d8b3a260a2f9c935130d178e4c58285008e264c1ad8353022e178a2f8c0370179178e04d83328bc3043c0d445df8db21b7c19442f186ea0ddc199428785a20a1c17889a08bb3028c05283128baf1cec3a083348bab213c4c945d38faa26422e7cd99110e366a2e3c7d913210ebe1d788cf131516fe07683588b6b04ac25f45b186da27141b3423f931e0bec20f823f05c107065f881c117e516be670877119c516b62d885ad134116a62d785b51341169e36683288a6737946f38533124a263a2d2c7c10f760cd22d1c6cf106a22c22cbc4dd079916564e181768b2320bc416832885370a6c4c6458f974a2eea2c6c6a10b071e94502879e8af71e2c4c7457989ba12ea2afc3190abd15de3d28a070f4515d634e87a28ae726140bd89c50971088e11182310a2d15c66e783931ba115be4e881ec8a4f0834293456d900212ea271c4e3130115ae66f8cf28ad335441c38d528acb37c42b2456793d6102a298c5311bf515962988df885cf0b9c4c74561910221fc4d0455f883210322a3c23f0d02264a12dc9830b3a096c2cd45398a960cd229bc6990f4514d64a384bb09da094419a42e785ce2784174452184a214821bccd9906f2366a299cde50846379a298cdf5072a37da297c5d90bae0ca2043c585116d006600c80868a5b1ff43d14527833607aa0bdc17b1309149640287d284a7094c19a435986ae27841ac4521853a0cd20dccbf103722fca28dc111078205f2287c98d0e2a289c389450b93221ff43ec443b872a10ea284c4071329141e1358267062513ce03e84c5131d13c64c9835306b6026c1ba833289df261408883c107c9)) (q (ReplayFast.packedGroup 6 0x1a7433988230cd9188631083348f672f3c5f247a78b661662166c2cd0f45094e4c084e10f4213b41298510877b0dc41de836a8f3b175412f86c28f3307ac4e581f08f2f137425e420983f2082425f4423926e108c4c742438bce090c30c423b847a08ec4c7479591c622f445c479391c622fc45c477988321de23c8c98302ba26fc0b1478f9306038c3a2815c81a70354069899e8f1b11d41ce478b863a0c6c189433190720cc44ca443d84fe277c14142a18d8a0a842ea407d931e01f421e47898ce619b23c3c6430b0a18fa3c2c423083214523c1c045009603023c0c883110a0cd2195c32b062e0c944c985959242144a1f3c3e70ef101f603e897e897326142ca84b88ef3108c289420b8416084c4cf455f8abe26520d0c1a1033e0c4a3bbc22d062603ac191819f0ee7042c1c34769865e0cb4189415982b227240ad474582fe060c1994733931608e41d6827c8be70c8c207c419081d07de10681fb025607da211c5f30846264a398c995123e2084289472f89ea12f2185c30b0fd6263a395c69d0cd919fe4c884b78dc61b52183c4b70fca0c1c4c744b78fd2262a11ec23d0cfe262a1cbc7e7072e192c25b40c392fe030c4dd80bc8e5325fc065872780f602fa391cd751b1d123e6b28d39091d1c866888d248e3f339c680469399ce33ea348ccc119ad113e2278caa8d1f32546554667992a32c2331c6670cc519965fb8c0a8cbf2fdc608465d97962f82327cbcb17cd116e22d8bba8c5f2df45cb447d96fa2e42232c4650e6633f2232c4650e6233a2232c4650e5e3362232c4650d26330a232c44f0cca32b2227c62f089e119423e8c5c8c5f193c64b444f8c5e113c3958c228c5f15c43948c0c8ae311ac3938bf888d7118c3918be288c7118c3908bcc88c7116c38f8bbc88b70e8c2358ba687470e8c2318b9287ab0d04009849b07a90e8e22d83a316fd01d61a080a300f2066403a42b5857a1cb439a82b50c5d134632f84d0893b197c24e448591e612122b1c8f30d2114ce4ab893a899b255c347444992ae158a21ac95709990fa64b288ee879f259444d430f92ca1d12127c30f049d0236187808c81f70f3c07d40f9886a03e2044c435011103de22480f687570eac58883e90cba2c9222dc3ab08b615c4589441b8a66106a39cc5330e7119a633487388ecf365c6d547659b2a36aa3b1cd971b511d866ca8da88ebf35b46c1475d9ada36023adcd2f09251d666848d1e8eaf341c68f47559a0e34723a9ccdf19e91d4665b8ccc8e9f32e4666474d9972333a3a5c46f19410fd660b83f48e9330641fa474797de300a3a0cbef18091cfe5e18bd68017002c5d9473d80162ec21d5c73d07562bc239ecaed160511666ff845888f737f422c44699bfe380a230cdfd1c050f461e88b9a88870f445cc400b87a2002c5ce43d388862e021e8c73d08c211ec23483d307a22d2239ec44317091cee2218b8288b3380422c45319be614c220dcde308351ce66f0841a8d6f377c35b47379bba1ada299cdb90a6519a66db85328cc336cc33446579b5e195a249cd410925124669f84908ad334f42b486611a9515a62b48d588e673394398ccd50e5f32fc349cca90ccb193c649446f98c611ba236cc6108d9119e62f84668cc7316c232464f88fa198c3328c590c9e31a2332c66518ed198e3318c8487eb30a41fa445d984e1172229cc2508a5199e610844e88fb1cac23e8667183e1a4c61746678cce30f2395cc090e532fd4393cbdf0e472f24390cbb90e3f2e8c235cb8f08c70e8c5bd445b96460fa21d1c65d074611ac2318b411642116a1d1c3a316d91976587857195da2bfa0b8ca8102e1125e53f817088b3125c22c865d1c19116622c8e14892f125c2b8865d1c1515c622c8e128a6715c46e685331b8515c62b88dd68cd319a46e585331b8119a62b88dd48caf195c6e485331b7d195e2b88dd28927124c3308d4e892715a46ae4491892219846a644918ad2356a247c48f0cc23522247c5691aad11be237848f0c9e31c2247c66518fd11be3318c8c88db11b4237864f18dd11be3328c7c88db198c645446788ce11b43278c6c88db199463d44678cc63222232c46508ce193c63544678cca31e2232c663190d0fd61fa84650d2630da232c66718891176249845d0d2630d222ec6671885114e24884530d2630ca229c6671881113e247844f0d2630c2227c667187d110e221846f07a62d14233444387462dc21f4c3e908da119422e8b4287d30e8c5b7417188a605c432b844f07d2110c33445538aa6261a38ec03d12fd1a1669a8d330d0a34cc1838d348d0b10bc4c7435b9242264c49389230d0a0d6a072c345063a03ac07245e1929625342f045bf93260ddc2df4225800208b418d82248e370d1409b810d01c917be4a3894d09d509c61348271084a26322f6c9910fa228243ec41ed83da27340f8440d930e17bc50085ec810701742718082880f265420689d5080d088e111898086b30d644c9440b88162652201c40313291c6620689948bd717ac4c345e98bd2261a38bc5ef130d0b8e171898e8cdb00043364393872623fa38ac85113251c4e1ca89608e231c4c4c6444b872e112a05fc0bf12fd1c2e3c3898e8e13138c041470780020892382c71d13191c0e38d898c8e031c5c4c646ff8fb2264237ec7d113211bae3e9899086a70d4c4c94387868a) (ReplayFast.packedGroup 6 0x159439b88cf0cc125be4c886db100a1b52496c92d0d810ac665d82b119790ae62fa86750cd90abe65e8cbb055e0ae4390c98d0d16262a15dccbb13d232f2158c2bb05622632247c721091d1b4e37083b68b4f1b4c2d345038a0614042c841619306058c4db81608847108c4c3410986ee04241b3496d86521b8436a496b89fe2bac3ff4135826604d418949698a9e231c2ea40cf942a1792064c7c30192033c1784115822a0cca4b3cbe517f51f3e33085470f9d0d863f0898a83830d840bc41b9838206e44cf496586c603841b5496389be12f24b0c2bf10af08ac133885692bf00cc13e495d932213f44ac41f383e626f40f5495b8336067435f49599322200435d49578702267a4a6cbf111ba2fca481c98303f60572140c98b0502277413f44b18962240a2a8c399131503be0778551130525262a38d7c92830f243c0893b821e0d9a49bc3c106c524d61e0836a8aa7264c2a98518924f1ff43cd423d9296245a11dc23b047a262a172c98f05d626ec17249199232264a279c4f312fd24961e480030665246638a8a0d0d85245601d815a9227000c19a49119316264c11c85e2921f1a8433646a38d421a8a486c23b0cea0b8a3c4c6cd0f111a8e35183628cff264436a867f0dc214ba482c8cd1175191e32389869037206c481c947122d191e2e2864681df03bc2a9899289ff13fc4c04901994a26346628cc70d16324434748ff89ee1e5a47ec4330a2901ae05d806b017912ce49084b30472264a226c981089a280c22f48fb931608cc142484982320cca353c9830a9e231c2cd448d8db61f22027c04f091a2632125c6a7049626323ffcb0d07551fce4c5827b13ce0a0a3e4c8050f8f13f436a4177930a041c0bf81768eb70dfc19a473b8e761f24424473b93261f246c98767119e1f1a342c7c90ffd198e342875a891f1fcc342848e8caf1f2432b45698d0a15a21f8c3f10e7515c63ec866288cf1f64233417187e205c42b88c1088db1f64236474b8fb21d2a221c3f108850f4e1f883d287a30fc41e8444f82e20fc43ec844e88d70fc40b8846a88cb05c43ec83f108c923e60b883f10ae2302a22dc3f102e2116a1d1c3f102e20e8a1d5c3f102e20eaa231c3f102e2118c5f3473f80161cfa334c7c90cd1106e3e4841a8e731f2439c46618f9219823afc7f30ebd1d763f9875c89231a1424844938d0a34c424948f78fe635a22a3c7f31ad508f611e8547131d23d6087838691e7264427b86d491df04dc09d831291db04440d748df8d1a2f145e748dd8c6a18c419a42b599760ad465e48db93160aa401b828289e713cc4c345d1932a17444a586be91af13643cf48d3827a234610681f2919f36946d385cf1b0a3632243c17107e22e3422d42a7854a0a9c4cf429f8932091414f4473890e11cc1ce48c9930a08340888178917f17140ce820d03e922d61558caf191e3262456ccc5198e0aac647868e914b1f246c988450ece1ce4330889d8a621cdc2b2889a913323343e847fb8c86261a39ec6750ba9002e1f8873d0ff62e2c3fb889900151fee221800a8fef209c5bb47f39abe0cc46b043f1967a1fcc59e8b3f0fee0fc44c347f781de260a3f9c9930aa62cfa3e4c7c9130905c60b8897e8fb31fcc4c787d90ff6262a342c97f0d0a1fdc4c5489b9c0a116244cc3d307a1136e27b84db097922560318061017d0b1e10084970bcd0a4e14982c70f450a7614e82910f450f2644a889306690c261e483c111650bfe17f8309133d224609e813f1161223e18385ec843b0f241e088b8834f08740d38328911b13dc27d8328816b0ca42c8855b09a502ce05a80b305c5222e410891688ab252c4aa8718859b260c19484570a82086210dc1df043611520b7c1a702de11e20ebc51103ae11e214cc299059922264ca894b0a29221e1e0839090fb235c43dc3af132521ce4c6898502221c0c382848d07920f92435c22f10ad17ae4c2804d130a0f1c088813b07c909762f3825d0bd5215e123870690ab0464429c2fd06650ab6156833280ef01fc03b47d7841a1f5a428c4e30351213e4a5884d89c21e6a424cd930ece1f1c422c3791b4921066c68da083272e7c0c98ba0907b2e3423e483b87521084225483999d633fc68a45e9930e17a450585ea87572bf41d547eb86920daa24bc1fb0fd6261a0b8c497007a05c2419ccc5193232ba418cb9f0b562e82414cd99112a366a021c0bf008602ea413cb9f030e2e8240bc98306661d1401a87908f9b1f344c645838952160c25d869b09ae0cd21b3c36713c60daa40ac7af09ae1e82409cbc7179d204622b853c901f2334458480d87922612405c19703320c4a251c98d0e022884251480383f604ac0f747ff9b0a0de43b08d911b4a1f1a3fdcc550a8e315a3fbcd33061634d23f9cc55047a315a3e1c3730f851fbe5f8863117e5188e0ff81f9133d14f629e853a8c3b187431147eb8a9e260a30bc1fb1306080430b89868c33261c10081fb0c3215244c147e9963e2c7406587e581a20cca12fc25f0c31188e31189a08dd3340c68c407780ee1ba23eccc550476315a3ebc13d03d5092612487068fab085c0e884548433166c10c85a08fa7230446589a08fa3115c45847cf9afa36446d247cd8d4a239c38247cb87760cca3e4cdc50792371a3e3c6690cc214c439b84610aca11ea3e2c54f0b311f0e1b8899e8f6b))) (q (q (ReplayFast.packedGroup 6 0x27a423248f9944a28c447c445b944a28c422d43a3944a0e8a1d5ca250755163e518858e88c728c451284628e7f28c439f400b9462002c5e18bd88a6328d42984565946a159252bccd319b529565188bc094a728c45df49d399a6337238cc98d100e122c388435f8dbe0d7c38c489d932a1c644e984048c43187c310438781de179a080c101070d1ce651a873911390f261c1837b0791294601d80b8949f03bc38a8a370aa529361d7815c922b23144c583af118e24544c14a4b87060d92524c06105d1291e40683c1115d197e32f845281d7260c01d80ea844f262c1998499044e0a0a075c98301d6056e1d6815a948b231c45b4a438232287605083328cfb19542db8786820719f450e40e78206039c1c34a4193160eb413d4a3f994a0aec6534a359bda10cc6f7468d97d61a3213bc419132a108c3bc8a3d0a29097e13b825e946703ac3b94a31976a06745db48df97ba2fa446f49f1932a27c4201430b8616262a025c04b06651f3e68c87ce8dbb25246c846d78dae1b74194495f860a257a441c99311061b0a517c68f145b19942b84a2b932608e420c86de850b08e41424a2997e206ec5f94a27865219b23ffc7ff144b2ba427f8aea92e72f445f289729447193465947cf93661f3a4f8c9f10811287e2e085c3065128764c787e10af5286e3b4871a80a3162429d403580a200d250cccbb0c1e32f250ac45317f6303a509ccbb0eb632f2508c09d066521f6446896e8d5b21f435f425d8d5a0972037c2e300de0baa229c9e908a515c64f4857088bb27a422e474993d21d221fac9e907e9113e4f4844e90fb285c28b43af90fa0ebc4c54a0d89e612f42e589869413239c45c41eb841a07aa20bc4170895281e22387d6806b25fc01a80c2940b016c02f81a886df04441b744e7932a139a4fdc8251349204e5ff868d0c4a204a1c1c383070a0cca4dec8dd130d234e4a984df0f351f5e46989bd0fad16ce5cf85b317411fbe3f789868e6b32ec39a8cbc92e72ff45e2865c924b35bc6bc441d870a1072159c21912e61682156ccbb197a0acc156491f923e206a077c0ef130d242e0028334883b0e0c49243a793260e9c1cc809b81361b7a200c52f10350fce0888936816310041fd8991057e263c05780b100020fcc36d841d09fe27ec502898514061f5c457890b130128164c886db0f922602501c80d11ce13aa4fdc4ff130a27ec500c13f0a4d0fce1f9840107f60afc4c780b1000228044c0882b128e27dc4c384a713fe245a500c0af016226341d98984921727dc4c88801106e241c48583cd111a137447f85d30ede1e824fbc9910dc627da1fec5cb07f927fe2e485cb0651175e65d85d7197927f62ad853a93f714041db49f993221b6c28549f7932213ec49449f593221b6c20e43b3878e13aa1d7c3af0766264c463898293db07ec4c18933058d27a660e820718350f461e88b8d172914a628c8a350ba9095629185290669088611082550651037e06d80df05d1279e08c80f305d127864c186430d4d13ae21684ea93bb06140c0899e93b722e450988ae93b3261c49185bd0bd100ae015804b02e5275e1eb8997070d21e66d28d031b2234644d989488adf21e46c241ef8ade07ba12ec25d066919c6338866c933b13fc36a469b89520cd434d87a49253264440086d48fa3231c3e8474792521c4a3a0c7470e822fc45f98be917ba275a3ecc9970832101a3afc993124217523aec6e3116113e64ca85131432145a27ac4f509f20f322a3c99d1325124e249854688cf124c3ae445388a6119a221c44317590f461e88bae8a8f151c3af446f8a8e35fa236c46d0fb211bc65149d188da327a326c46d19391246696849082a71c740a942078c9a081c4bf464d930619344c3496d92da26424d3c157134d0ae60a682b89397130447f48fd885a23f2246c48d13211f263e4899092f3252c21988ec840307ec10084970b4121ae0fd8201092e166a3dac31b10d51b3e36787b492c3170c260872e8d0f10b434343d5801a0f5249cc423127102d60a780b492af0cb44b0475b8e5a183c39a875a8c2736646cd861312ad20ee181883a822f037408b83648aff17042a0857f0a7510f621e898a898f13cc4bc84c68d1308ec4bc86888c5f0fc431747278e4e25fa4bac6d113160ea44ba49898b7626224e2c5cb0b92270e37186e1065127064a3851687530ea41d2899e9377264c48f82a0936f248c28a49b58b8a144a4d9cd2b092113a64ca883709d126c6198882b0809269e4d38992935f137425d402d809a00b24d5c9ab132926b6410891f0a2d26ae49188898b7a22224d4c94b0f41269e3c0854d0e2926962a2853a9347083408581b08d8324c4360423d879a08f24cec3550dbe03bc1d7859a847b248c2de823c933702d41944999818226f405c499786420c8c18945f3881e17cc1908312819f261c06785e6858f261c326854f019e0b1a4b4c969132525564aa894b080e0c644ca49898982258a05ac143024a16e405a46638cc61d724becc9119310abe15782b1133d25c64b886a9131d013e027898491ef34542b4c8f71a5215a24bdcb9f0b522e820cacb9f032a2e824bbc0af062508560c7821492eb262c37286db050a0a9c4c646bd973e2e8441886bc92e7098c19a49719a160bf468648cf804600843f4897e9137264c6b78d791b261d9c33485311136) (ReplayFast.packedGroup 6 0x264c4c389330c8605d43bd896892f320041294517932a144c28b819d12f12afe3b587a2957b091c2f7425383ae094a55dc10506652ae63a2817c956f13040ba4ab58c86153c2d04a97903a2a5a2e3c993130e28c42a789330986184415082b286c326442be826906c2171a295cb1f0a562c72559c9870a921684130840c8a73264c3c086c5110614e2558c2b30d8928f64ca85c5124628f249ac11112692aae0c5833281e703cc555469b906216cc34d429b80920a6a557c993155b231c41085d4870318ac159437d87020df44cf4aab81b60d924dbc9950b8a26da554c8e5134126b64d6899481ff03a407f801693130de46d045018a022622420c991100213f435d41419b0a0de44204139828204e2553c83d0fee29f23eac10702e5086e3ea821b0b3d220626e879a87ff21fc44083fe88f3013c23c4aa5885a04440d4436f885a0dba476c42d11d9259e4b38a6a88e30e84238483d8c5e20f44d345438a8617521dfc655077d2a8e125879a8a7b155c29e413982720c4a51ec515147a144a550c331115d234632688d0902f007400d801f102d2a7e6648752953b28b4312898695371a2c64849039206260a3a5cd6f149e340c3ab86630e95288627087a088d3263465382ab150511662348458914b1e84510879e8c5b13f431641718cbe22940b844919a2a124254cc9d11965147e28f8334952f19d4487453f8a7e14ea23dc26109511186230847a8d23163c32e8690952b2c7c12a8b1c91af288446b4a9393e61012395c8230e55295e1d5847c91a332cc39accc9149d1a4e67b86928d0b04ac46845cd996633243a987550d09014641285cd0a7e1554028468f94ea295c39a868f129a28b2342ccaf149e29d4681868493af323c4eb4a559a0a346250dc9510011275e3338a7514ae1a2c653868e93a7264440084fd0ba504d609a84be9137366420e8d9a9117252c44544a192ae1284189474b99d6226a00bc0170026275a338c1a30026286a236c6cd0ce10fd61fa846c8e931d243a5453187ea1d2a234c53108d1118629884608ea7274c3a94a5393a633c2527c9d319dd110e2218a5487a30f4452a445d982a11724d3cbab14a5151e48085468fb71f6c4ca487d90fa26423ecc7d913290e1e473838692bf257c4c5481f82d2269a15cc12705710f9e19883e6833f0c8c0cf455b903e156a521ca4f1325054e077815281e303bc078424d8496093207ac0ef01e910e602784388883092c22042218102290a0e4c1c904411f3e68187ce91f3265c3ed4767963e2c743b387e884830904383412d825a04a4189457191f215c244dcd1919fe226a39ccddb0e712a4636d88ae951f06a403381ae837306e44b9452f99ee33fa229c52f123d05c60b88452913b13fc4c887e11002174a3edc4190936227238cc98d0d4a1c62316c8010fb5180e5f88bf30c0618b24d8c8191326106424d89b0951b265c44e4a8b8b1e193a26bc16909ad2a264c88a878fc21b4437f4a859322200444685d294cb20644c94a57998e295a519c995079a26d2099c331063226d2075c98303f604cc07549bf8a02270a0dcc8a517f5035606a81b88dcb2c7c58e86e50fd124064c986df137e0d523fcc9910fba1fe437f48ad825228ca452c62517b9199633285708ecf001412a41638f22058c07785d483772fc45f981bb1159067e094819e88df15a42378d91114a1d9c6bc8d710b9e29920dfcbf117e606fc0dd849880af015c05d415d83020572332ca2f0cc9156e2dc855a8e7732ec65e87350e75056e4c181fb02b50aee52b82bb12012a0e6578a7481ab2c7c06a8b1c8dfb26443f086d10df9056e4c1803b02b5033606680c895030dfc19946859a3233ac4d98cff092623dc3424a7f982611721c1cd990706366a1dbc3b70bea22da53ecba914a529ee4598a37115d29e615188fa913726cc68a89490ad2226a53bc4c109b529d66628a5694e7265449185cb0a25240e01d89028dcb0dfc12a43ff87fe1e022bec6e51321136e2dd84da84cb0a8c13245598ab222142a6861f0af929c62c78bd0945f163c32e46b78cae159635b85648d2328bc3484a6f993632ba536ccc514ae33aa404c80914ad299e4a48ddb14cd29ae607845294d30ccc24c826494cf3644532cda50e73198439c4a63932a27fc27348339066295a101cd990792366a0aec20302b9156e2ad89a4870f20ac2c28386833f067c51949318a9210323edc7e10da21f6a495c93112562682530c32912c313744b04a5f8556323a2bdc68f0d210a5627f896f13010a4614a82910af529762cd81a7019d070e0e1859094b716e42dd832889af055425484d70ad9296633d8858936b265449189b48e33177c38c4175930e24cc0ba490597e206fc5f947d3800e1f4a247c4650d52123a1c3c6cb12090d5e36f835708460e1a316c62d1341235e3d788d6946b24fc4d04a31930e24cc2a780ce944b0d144e14833994e26344c58c91055620ca10fc21f06511cae33a872a915b06fc1994809994e263464d8caf1159002640480089107264c33d888293d310cc2168516924b0dec19a444f889e1a4239dc72d06691cde39b85648d0b28d4237873b0d0a249244dca351135229651a88a4890f28c451284868d23334c3484171944a28c40b8475399a61d4a2b5ccd30ad5113e5128a31089d11ae5128a3108d511966698a31144a)) (q (ReplayFast.packedGroup 6 0x29405189811322040427f86fd069a056c548898d1002274c053842f0dc61b84054834514c2261a054c1e91562161405180a503c2076c0e98313016202ac205809104fa00f401d80a9130e278408f8352836f2be44c3411f84fa161432189e10a8e054c2f1811f15d2261415381b704290d364c180eb00760c4c0558afe82b726040f2810109fe1bf40ad8afb07b626444c3842313022a444c681e1014a028c0ed84ff0c8620044b089d3014e1b8c37089c3143e0d142a083130bce2614057876f076615b42c8860b0afd056e4c1815b00760d3457fc27d085e274a57dc9871302040457cc981152226344c884ff100225844fb896d044a0d142ec4af7885e09f2548c9910db62a42080c9910c5a262a074c0e902010e76371839c95e328fc53a47f5995e1cb653a872d19791bae4828af0850708cc14144d18fda13443fa45a7932222342d386ea95eb0dac21986be95e710cc4a389f095e325340018a2906651cbe4c9881912d114d626e85350e5d26e63688af08097027c0254011814a00cc008417b930a05e44dc817a95e316143cc4a3b89c2254c51d4aef95da115c57586e30f312bb641686e111712bae22b8591116d2ba64ca842b132a11140cd840a95cf25bc37e8ca71922288a567c98109c2200432a84fd0a2106ae031807103552496418892503250f164c283c5022200aa531c6e10dc6298a55dc8b1156723cc1e646b9873e16144c2820d03e901ae03586b908792ac60ff844a95270ca434e8a268ebf20843af4a6584ea000c1ab4a399422041c1994a179306264c2a788c71382115c55849cf8ffa2a1a4c4c4a90d32262246ac4331296159a3afc9210a2516fe2df87ca8c3b238c474861c877723543af412f874209b4097416582fe03b40b24237846e0eec17049c19326153c46382a0921f265420c831907e50cae192899513fe0caa084c42d0632042214fc29f06650806463820091af23bc29348bb875e1e6445d839914c922be57182b48faf239c457475f8ebe264a3d7c9471382285c35f472d94ea1a3c3968cba84b7081c0fd825a8d271a4c68b472b90161f5a31dc4ff0c7607d226cc4d90f5e252c46b89a88db31b6439548fb932a2a4c20447cb93260ccc17887ca8b8f10b42e3488788461064289412f825e221a221c443173e0f441e98b7916ee273c5d047ed931e25fc4c583050fd90ed64c1887b076910de4bf803d086d08fe3ba823b05c208fc47d45398a72260a2e3ca391329155655d898488c7169c231417182e2261a22dc5c7130506e60a18554805b116c0dc4011802200b240ec45b159d1fee55989828e33048c38c46478ff6191a07fc81d121d003e00780fe877f0efc4c0447184d211c2081c103131d005e007801691d720344754567932a159c201422584ce089250dc65b143519c6007867086af0d5c68549c193822652572c01f0036064a571c0250042064a570c9850256232201cc98b00722b820acc1591305275e4eb898a808f0e640234431833a10c44848402909b254c4264ae1855210f256fc37f04e929f642e879a947310cc47e8a390d7d093e12780fc942305e40178a10938f02740d74257928e1e9210fc257043d0db61b689c706d10186036806103552046040806903551f2e11b89008b1f08ec17143579a1a25c43e542d995fa25fc58689810b1e121c5cf8ba1106229f43b342d7825e260a066c99309e601ec178835681930b5c16c86de818f032406680c705e115562aa88108e3326344738718957712e40bc8049157506ce04080690365278e1b389e3005e0bc256ec03704f5236641588d8805f05e401783e49523264427e8805014d140e473850315211e663cc88b2939327240b94adb918e23144c1803b1315191e279864695b30c4c477804d02f90a164c5839905090896123822495af1da456ac2450765203e2c2880e8a5f14bc68d4ab7956e261a46cc8e70db6276a43dc8d910f52b4e3db87bf134124ee216893a95a310c44a58402921f19cc48748fb85e6267a06ec0dd11f52b3e0dc8a6a93131ff42bb47238aca1c8c4c48656959b345c2b443a7932608e41d34a3b900213223afc54f0ebd1136490881a84bf090c12f833487e70fcc4ca40d381a611323ccca3b1161150e4c986e3138617d42a1474b92fe0c1403541358bb21e640d2813488df293c6818d190eaa26cc2498ceb0e9633fc68a846e959726444e185ec8b6b07ec2da402d91de00b2553c3f1130a2e345ca8aa690272f3c46f8beb102504d60fd813494a325fc0fd8a50950f2a1c4c84a45873e291253ec18b1309118e194888d0f190bb611c82ec83731ffc1f88b9514fa2f4423181b9130d05760ae89829593231c4584ac790c636120b8c46b02e12b165ee8570944320045104193973e2e844c28193155526d64ca89470d7d24b60ce81ea8aa324a44c044f58fc624b2277c24b06c505d60ba8269131621044c043f3885a14220bac551130e05d419889b482eb15444c38a3d1302261c27a867d02ea15444c389b7086604f41e1820d02220fcc277824700920134405868289eb26042a88995130e13d44da405380a605ca2a8c55113012b0e12584ea8137026c1a94551888e26440ba831f078604f41c8862d0aa105d60ba8980958313f433e4175932213f440085d302ea029a29cc2190a7105d6455898712c205d42e089c282eb) (q (ReplayFast.packedGroup 6 0x7840f480211326046407b828d12fe263c4c084e10caa264440081d709520efc567816903ca074c14185770202250c4a884230206262c111898f132619ec149829905220a6c4c9867b148628dc053862b1152228c31f82870726164c06b898284470cd4111870b0cea0a744c8870f08821ac424e80a70dc610e214ec9f513190a6e4c986c30e2a03bc48a410f821e2612146c1e103d2046446a80f709fe26441414205840a1c12141c9810caa13844bc422989c2200427641698b6e261a087c3c707c903de08c8021132607940f081db09fe25fc4c8898110020a0c4c6828d0daa1b8c0b480f70cfe171c087824706c604444c2410f8bb20d14087896d06c6259426e824b0f36213c2f081af00ce28420b4c1e103d200844c9811912fe02940518283131a0a344c884ff03ca260440086d50afa274c1838841132a08a41d7842d0816108c0b4823b11b60a6c120898f0dc61b8414e86c5104a29844c3429d8a9a261a0b4c42d13261e7440c81690626091c275898482d305a40ab829d132508a64ca81d309fe07840f281e9004204644bf80a30506263414689911302200436a857d13a60c1c42080a502d2055c4c98229132a15f44c58993113e231c48a8adb02a6260c48180ef04fe08ec35782a505361c54211840b15d2112c21389dd130908a6114899503d20784211842d081508a6256842d045208ec055829d0bb108a64bf8991060e262c010899303ca09f401d871d130616142a582290b3d0a764a0855311e90a6e4ca8157110a0f2449d836d12ee12b2146c283131a0f1c4c240f7932224a437088010cfe27dc41085d312ba05a44a3840108a61134177828b12da1b4c07b428b89ba1e5c3d084c7059e1342141c98109fe25ba120c995085a159a114c5ab11910896114824081ef155c29f408581ee0212110c98d09320f1c14d829e842b1d1456c41b1901a00ba0c7c2a3050506264c0899311061b0c3ce85610ca2075c28f851082a70ebc56d827c8233261c4c28981023217042e1899102a613fc400896c82c31b0c50786c682a7076c0f081190b6e17144ca833f00b50466010899312fe02940518769015103a614e868881b31b4446287988013253c32c88e50011035e35a816081971c4c31b81b081531d7c4ca405b8ed2016c552402180420c74010831b0bb225fa04eca290ecd02665148695129900860108980811f1ff436a402189fe00842be89911002029a031c8cd137100864c080a9131e07a40f281e109fe00844ca8567132210cc4e98801108225bc18386d5131a1b843718063011e263c4c58239100210641a2832909ba23fc3d084f3046e0b8417e897f11b60ccc0078984811f07840f480a9131e00844ca8419080a0afc2ec897e80c7287c4c340218042263403186db132102261e6879680e3108c20c851280c713fc494402192ba261c01080a9131e25fc16c89830b0a262c182823911b6074c0f281e109fe171433e86430f0e26142868063130a1714054898f047202940f281e103b6025c04980e9020a17640bd8225013a126c0d784330ebe1e141aa406380c61dcc0778071015a1c744f0859b133a0ebc44f8091110e026424c82e1044201a44d1406392fe02a44c7898b060a08e446d81d30bb2018c01f822680e325fc4c58305087a126401fc0cb00f602e2010c0a9131e25fc16c89830b0a07940ed80210e3a261c32189e1130a00fc04b8093020a0d640bd83af00e100fe27f80a9131e25fc16c8983130e19f44c286430b8a262c010871d015a161418281d303d220ec11c81e503c2076c0318773021603bc0a9817b0b36063c1d780910932027c15383cb011e0a34145803f0bde24a4215889f0d7d01c60c5859c80c702a44c782d9130616144c5871d13c2190c2e283050472236c0f081db0bb2018c10a878480c702b41708547044204641998069094900864c3898b12fe02a44c78305087a0a9416c89830472236c05181e503c2076c27f81d30cfa0084054898b131e0b64182843d130608e40f281e103b6191c03d8499012e024c07483550bb20b4c3da40218172018c4c28021020a05ec04e818909ca035c044870880c7126403880630949022604480d885b3262c182803b0e65027e4c7841f05f20b8204cc35b1456144a049c099012605ea04bc09f012e05ea10ac3c7048e17ba0dfc9910d921492054c0a912fd056e2c889fc820310cc4a5840a815302a44c884ff1302200405386e30dc2287c4c340a989fe26044c88801014e1b843718991130213fc0f480a501522a444c686fd1316040440086a919ee0eb44c189d3085e376c4b583f107a2002c5bb883d17aa1d042c283991b5a0aac6488ca7075e34840ad834514c2261a0adc9870c8619f4530896117ba237c5c68541059a1f6c3a4847d0b3633843a882d9007a15ac4b9843d08ba06fc3268ae719922f143fd865d0cbe326423485cd08de20bc2c1856f0a75040608080a909fe1bf44c583ad130616144ef839913022a444c683af132207840ed880113a619fc21788db130a056c4158947116e245c43a876d04ad056e1e3815b130219f44c341b78ca210520adc42d023f04443414101815213fc37e898b075a260c4c08a91131a07940f081db130e26dc51e867d0866261408883c7005e1a0a054c991130213fc05489f712521b844c384e914c102a64c08101036e) (ReplayFast.packedGroup 6 0x153234aca15013214a2342cbdd0d090a1664882848d27326429d405f97ba3244511805f0c8220c42948c988bc7239c2f14285850a1fd44188a2e850b32444c58caf0fea29d44578a2e83bf077c0e8859c822b263c4c5823905d60a14023806f0229197e538865e8b33077c0e885988d1f04441e383528a7714ec3204685978a1ecc2948099142919fe47188c111650bae4c7823908320baa33ec98f04721064171466f8032301a2eecbf30bba261a2e1c5c31af1153639a88b50a99197e5f285288cbb0aec4eb44679936329c4048caf19d6152c682875908ce1aa468c464f919e064a326c4f30615191e403884c800f001c34043d787ae07ca2bdcceb19da15ec67187e119210da61b289f306d1063e0c7898a86eb108c1ba45958b2a26522ebc5d70e76262c155898c855b0ab450c87208a8f2a7c02285468c831cd42a68045947e32ba014c045005205ca31fcac9132518ee670877d19c518e64c884fd12510a8e00883128123262c15180908723111c18f83908c6f06740cd84e7130d18be3f186c082b71b8c0ad89c28c57218c525460b942a20ca2f1c5df13b5134626889a7171a0a421a9c353130914a65e28987142a14a43128bdd145d037e4f380df06c9178602a8aa48b3f22143c084a90986167a213c42708560a9a2e6c58513c1171e19a878114b1170e2b48a651a29170640586b88a1b28bc3fb850c8b57081c24b85e48b3f263c499870a8b271a7c23c4571956a260a2b7c52511bd15764ca84470305155e38987bd0f720cd2132c9910ffa1b5211ac23504c9154e515809b10910ad6088868715e9017e648898b0e6a153415a8caf15c628a464c8a7112cd015e02f805687570eac4d38b8d14ad0b7e39f82de88d3147c292874111be11a22a6cccb149d152e6658a528a8f332c3a9453f9992294a149c9d1052514ee4e88cb48a6b1934149452997fa29aa221c44317a5002e221800a87a30f445e9452587a22f5228fc3d10015121e243864e8a1b121c32e44e5890e2f42268c7ff0c5d0fc63ff83f087570eac31741db83b60ca20e9c1d31309131e51c8984846f08dc4c741718dae2a4a016c02d02e1112616d825911d6157422488f0853f0a7c4c84153918a054a25dca79131512ce0b68988893b273c4c843bb8776264a135c19d0c75004613580108373053c0dc40e58252039223ec99912fd0c0e356899483fb0c0c0fe446f90022202235c1250e31003e09b800e86b3055c1ac44178df61be42cd40ff8d9a03fa1fac46b180e2e34221841707ea2f1453f8bd310261ffc553446b888232444ae898085bf1d0416f446994fe0fd216fc2df07e9117646684538da222c2225c3ab07e102664828ae50b660262048c235012105961d6816488831ffc1f883d100162f145e987410e922a9c409441780161d045e28bd285af1a9412b411782ea0b5a079c11701e609ea1a7c34f1485039608680e4878b11ac20b4213818e26141098111078a06ac178430b92fe141418580be880325246bc8d930ec6100221dc7ed0ac61fc220ac4151301107e2be8507101e262a20bca9d1589105627e89908817263c18284b305c608ec11c8968880b23043594401932635c46bc88450cc2106c391845887df27fc4e543db9156298a036c77105fa292403643d99406261216ec985041a066c09e82dc879700f401d859a87631384400879a813b28b42b887ef01390e86671871f0d25081610287108727261c2618a30857711a415d8a7486fb091c1d94375924223ea1adc6e70de21c0216ec985078203820f8c2070c8607c216ac15f02aa055c16e885b05aa107444b435982da26f21aac80d078229ea1a9c9c907c90d36653898d05261d4452f864c85f3202467541ad8db62822036c06f00da0f640d6406d810201b417442df902629fa169c43307de1afa162c8ef03d50b0e2b4883310710a7e40288f2853b2b7c1ab40e1930a1a1c27580e103a50a6e3528926853309141ba836c83fb07f421f83b1082d0a4e3a6874f147e32ca148c7ff08f90a36088810e82c305844c9426f85de0b3c16f89a081c7262c137895e80d702f4071806a8517066c3424283933e0df421d4223928e245a0f4c5291325011e023898a83cb1b6c36889c3131a262c1a28957062507863fe869d0f350626333818883b71a5c3378a2683af17d456441b7931a32943458a8283132bc43474183932a066c120411993220c1c2e940f78b662492043c8c7010d035e32081b6815710cc3cd4019930a25fc4c089911002028c05280d701ee0464010899303d207940f081db09fe088c06b811112fe260405180f7023200844c981e903ca07840ed84ff113a00642718aa5030606a200cc9f5131a0f1c4c980191302264440086390cfe075c4ca84a909762b0c3d140198e62171c4768aa500ce1c2400c82c50156247c56a81d2815726444c089d30fba1f8c1838801014e15f44fa898d13260904256840b0586108c05580af02a60ecc40c856d00121dac0c44223931e09044ae8929131612344e9867f131a0f1c111895706260d144e181d3048a2b542f7881b0a6a113448d81550515088e0548986830710cc4d6417d8092060c0be41d3822200bc4768aa500ce28e20b4c7af1329040e52189190d860ebc0ac4101875e0e8445b40d7851a263c4c880f709fe260432a84e11002075c254856d09fe))))) (q (q (q (ReplayFast.packedGroup 6 0x79c4e18591068a150426982a3079616840898227031605ea120c32f05c208dc4294051958226540cd8319048212344c683c700a113d600782a284e7264c4c58239060a106413944f19326262c11c83050832263435288e70db61ff43828aa11176026c2a9860f15b9139636d87fd0a061b52139c2730aa612f601b82a904f509ce4c5823906620c8c4cb827312bd12e64c9831905e213c434383af061112ce3b089b314cd1286006898a88f335e423c44618942118220fc41f14cd12863308334890f1f3c1a944799ae2264c1ec88450cc20cd4230847788360de420f44519016047a224cca5131a1d4454d8534836f323c4c58813179e29fc2a583b70742198c6758761036e0db464c84590a520d4c5728ae30cc20d5c43c43a1876e33fc33183a10ec226cc1b686dd08b23694330835288732e544d3441f92921d8a1ecc9491b250efe6828d1a876f340c3ab43a19a06346a1bec51f0e810db66ec866886a7376439b434f9bb619a219acddb0e6d0cbe27984bc865b16fc4c741a1878e0682192c6110b1d0b76219862a85b7167c4c7427384e6107a05dc0bb13250596095816485b31abc4c742bd8c62261a146c5bd0d650a16342898684b30a344c2420b8d1e26120afc1d1090d00460af84b2801b003400841dd8a9a19120e8c4d109c9021e043836a83870af430a417782220d9c1b983c7077a0a94154820b023d05ae4c688e713b6070c38840f7978a2f3c5ee8be513260de46c28c911316338c4c78d710d0a017c64c8d03050a1d6467586630a5e33fc3b089b3129236446d28661083611642b28657028235e42b483a11a2a34343dd87c105ee1bac07b8a130d21054e3058cea826329d4396816b0dca0cba096c98d0d9612bc1ec40df822210b41e3898f15ae01e406f4101865a0df2061c98b191e0b6205dc67b1126146205cc98d100e1c0a04fc21904861fec19a408788662a8c1b6405789320a9c03d809e800b00144c08840809b1b3c1944019930611dc3d34005803216242c580051302264440084fd12c225b2002c04d000a00642c289830262162c2c484f5131e262c182803b13220f1c4ab8981100213f44b686d509ba15f40c781a1041e07ec23c85110b9a12e2026c019132226343fe86db0c7a1b5200cc2dd132202e436d898b131a00142be86e10dc6287c4c080190186274c4b085f514c20c1c27a820d007607ec1a289fb02260134499803b10ee21a445b80870202054c0ac823b069d0136216868f009a04a450280570bc202ea094c76906fa0c4a061c991017200640fd898b0076001410686db131a15f427a898f060a063c088842d078e1a3c4ab81a1009a04a40968a05094100664c8898109fa0b7405c86e10dc6287c36d80051306190c2a788c70f0e15c410c86590ca20064499843912c229844e985f5076e27ec3ee82db0892096442f886f1342155c2e34019932202e42be86db131a00644f0803d000a08344c5898f060a063c27a83c712ae0c940d040b99322260440084fd014d014610681e701c10016002858908a204c44c5803b0b6e2644028857d0da61b6c4df850112c6137c4c6898f09e60f1c182818f13022b3c400865503f600fc23c80b902ee1f92028c991130220043e3400588a216dc4c884f5000a14044c0880109fa2a441df80a7131a013c0e889c3078e07741a989fa800b15744c58451007616dc4c884f5131e2604567880109fa07ec1df80190e96013c0e8849f0186077447f85730e8a001412a86d500a2270a2aec12b08a326444c18ac113010c960e7813b026e12820d0c28d03a601340d042dd89ea11442ae832505b915764c8898110020efc22381d088a318cc4ca86fb1316157422384508abb18cc4ca83250df6260c0ba898f0ab91bf64c5830512ae063c0d081d28b1f163c36246fb9322263436d89810f910efe4c084fd077d1be60cb831d11591b9e1e3820d0bd6128a072c1a301c9128e216811103422a9407081d30ed2015406f43d9931a128c381824b07b11b5e03c80c484db09b44c545b3884617a206ac0d50cbd110e0d587268017002c3a08bc50885152e647898b131a329434588d085b332640db40d5942a03541d1426d84da0b6224ac8310b661252197c3a30a19011629f80450a95039e19780e68c8b32944c68a990c890cee19d87ea86b3264436d87f882c729340b142bb993632bc15d416583f600ec0b240d78b8a035a012cbf306b22fc2011c02500460ab20b6c15502ae175a0b5c16b02da175a00dc01b003a0ab2322c73515361a4a2e6c03f0e8913d64ca85c501511256485819283a307440cd403f807e25fa238c957054510e632288c309e9027657e829112fe28bc04e41f7931600ec182823905b2279452041d1887207440fb85cc88a30c9423841f792fe07da21cc981087226342464439891a27dc36b804f0872125422884370dce260c2c289e08b9b17344c146e7841a1a3a0fbc01903ed1b5e4c088408d9b090c03e80ce8acf0cc441085668d932a3c55c4189945a0622318c6310a921792294ca8b0a510d4e08983528cbf2f7432f46c7932a17142fe46338b8a11322abc6330aad0c361868a348b1f0584211858e8d87265420c8a8c8b7f01bc2df4145829605142b946b5850a33aa359c92111151ac616d88ea8d5f08e420c806e8d5b0a8c34bc98f060a01e433e454d9532) (ReplayFast.packedGroup 6 0x136c13b82c710861f4213bc7a105e60bec3e183a91455035e17980d684bb0cc418c863e847b27dc11e422385ca088c1714241931e1064270818b08aa13cc0f088ff08ad088e2798222844f0bdc56983330c520dfc41285f50b4a223423942239306086438b86ab0b4a188434c879e834704dc0d181f284431f8c32586c080c70c144c9807900f6141c4cb8062843f260c2a78819043222dc20286490c962aa2107c923105627fc1114205930619ac32484d50b41071e0dd808119c226cc0ee86e88377106424d88fa82bf1eac29b414196ee2f140af8ca508960eac29281d10d1a29fc511898d0ffa1aa467b86db1b5a260c3128011038e28540ac8c990eaa32bc0dd8d710cc605042de808113661ba432285af0bfe180445241419b0a264c1bc87611ae22f140af8625142a2634008844b075614940e8868d14fe1ff43548cf702ea05044c686450266338431d8a750efe05b412e41418dd226cc04086dd09b236942eb866114ea106c22c86b7028235e447b8cff19d633842d7877f135217dc4ec41bb8db2027c2dc81c90375073e088842d0d0e259450e41cb857615ec0f341c7931a1a94469816a8377260c2a78933118e1b6452e409f9306153c4998ab7013d05d630f893082b721ec13d409f9306115c463809e826714fc099804482b32a7c2a381338d1625f208cc8f70011045e4e187d0813b231c36d809c822b1da40c1402999ee361467f83bf13661b743b28029044d04264c18993118e153c10381c710d608641ba8475058e03b4339867914b6188430b40ed9326231c2a789690a320cc441185f5043e2b4426f84ed04bd035e11c84190b4a0bec00180d680af263c11c830500ad035e1d485528197342c68682f305f6188a04ec21d01c1026e40e811112ca064a035c98f001a255c09c83d6805336146d28da71b32366c4148d8d070a170a004cd7108f100164c880290012260404d800513260024014806b131a05d44c1839b1322260440083610786045c1c8409b87b618e2035c981152100e66b883d91325008630386090f35002601486a9132200146b889931b5a260427e862d100225844c58c9107ea348454889d3014e26346538afd085e15f437086e30da60aac3a883f1143e008401c89910052260440084fd014e1b843718a1f12c21b4c4e18021041a16440048a3313a61f8c3ee8ac103361e1c2bf84050ca219dc335830d1256044c2b687a509c62194065403993062de441383ad007607dc01c81fb09a22f14048827d19c206ec0ac8525102615ac07780ed068e056c3f4806b1b322f745c6866f052229fc32f8b0d15ce20cc349844f08ca02742478ceb0e3e2b342338a5509221002010c9910052260440084fd014e15f44e9842f0c5a262c0028993022a00a44c08a91131a0f1c0028993132204cc4b0880109fa029c4e183450dc628cc2be89d3085e18b44c58ac103360084106800d02120404088842d0766035c0cd8ac10222026a06bcaa50626088408f849900aa0a5c015803701ad04564c183ad007607ec0ac80ed004201aa06bc78300c9026e216820d151d02264d980819ae2264c6c28379083d01ce20c82ec80d320cc1204063932610644884051885a000c17886870b6220341258204808f32bc53681e6805300a44c1898f000a264c4c0804712ba07da023c981132213f44c686db084900a64c88005132601442e28029008e0cc418b89b500c623641908323131609a44c64047805226444c084fd000a264c034813d008e0f0c4208929131615f41cc83910d8d011e0288029132200144c68387008d01a60288029128e26444c0880109fa17144c780051326018c46c8585105617f4004898b131a035c20289170472003434089f71252174c2be82cf00d220041a2896d0af101a624d82690492095a014c051132217144c780051326026c0148331062e0c6418d83e7022a1afc2198585041a044422e85eb1016262c3c581a9060a08e403c805d05c500a604d83c713222604400805109fa17144c7800513262b040108787041e04442f58069084610843c288fd0bde0d9c1098119048e0d0c40586830e3600a40178313039e1b5a034c98113222b0408880510b8a13f43c3820f000a264c010809b078e20044c789f7108224a42e9898b0afa0c1c11c88db04e20bc403d82e100d202040398811094a10cc0e5895b0c9a0222138c11110020ad42cb8086813726344c0848c808f263c4c985c504ee262c11c83050ffa236418b8399082a1b7c04d8271008e244403d82e110aa0b5a18fc461131509a6006898f09361ab209cc137001a263c4ab849b0d2e23ba08ac33106321742028c98f000a264c4ca841900a20c7c250898b060a0e641d384b3078609a408a82c1057e04e41c844b3932226044c6880109fa1b6c36a44a19302210223bc6a50c8d0f661ec88450cc20cd423b845888c300dc28d87f284e7263c03d81b305c1090667581e6844f0d3c23041e7876e33fc33183bf0965062e4c783050cf901460028993131e265420c89910b0a260427e880100a2018c4c583050472062c16082bf09ca1b544c6857d0dc61b8425088db143e126c27a834513861374120856c831700144c9898f132226040288063131608e41828585132a190c33e82eb05b21a5c27984f104e607dc1d787990afa1b8c370820d001a236c50f86c311fe)) (q (ReplayFast.packedGroup 6 0x7cc16b8445087e276c176808f09fe2bf425f80cb178a1d545e7866317ca02044d986e90c8a285404c80d480df16444ed403d833608344c781f3034604ec24d86970d8500ce002802d0336083455284e3085a044454788ed140e26344c886db131e260440388c70066231c21681110336083436d8305027e224412e83550ace073c0f181cd006e00ac05e403383e60994019858708ae17d434e866d0aea087404e823b03a60f7c17b83f705c900ce12e82d714f500b64c6898108ee263414a802d130600142da820c805b26344c886db1302201c01684ff0da900b601689930632263c11c841901d210fc2228305006607ec01d8901018e02f2019c02d000a03a4223898d13221b6c21f8445007a08240198981131a201c27d86d48067025404d898d131e03a44c886db1302201c00286ff07da0fec01e8b0d08962ddc1d58525005a264c18c8239083235c469084471b5a099422289d5060a338c6528cf7180e07145e282df10262f3c53f84490ad600cc22b8b8d0d3a295c088887304e60ef437880cb19221d545118663010226cc37486450e6a01bc294403381d207144c6898f13221b6c4c088070dfe0fb41fd803d005a264c11c841904ca10fc22289d5060a00cc34e811110e609cc25c8037005e1bc40e1815b061100ce10389930632263c11c830514b60ca41a285410936105c01980b30906121429984350fe21b34177893906221fb2059c04710f628ac13d80c70f860adc066847c813712fc1064095800a08244c9898104ee12fc106406f95c60ab2023c2cd086e166a01ec02d13260c644c78239083203a42238981131a264436d8265088a03b42708305100e04fc09b813b0cfe126c4aa82d905d6062c0f084f30f421efc3db84b5007a03b43db87bf096a1eec27086db100e13ec2458473073a05bc2e985a50c42194c2a4826f0bc900f652d83290d56150406b87d3044500b64c68295000a00b42da820c805b03a40028447132226345c6828d1a42260436d82651b0a1384312898f19c62c344038ca519ee2ddc1d58a5701ea35bc01e8107000a260467b898d194a201c4c78ce3132218942708d8501d2111c36d82651a420a345868b7707562e3452b80f51ade00f4104844b0a4a231c2a78dad087e11144ea8305180e081c0e28bc510262f3c16f8a7f089215ac01686db130213ec36a402d83ae17d42c0845711721e5410e81db009a05c434e81e10aea1bfc648823b08662bf4511802d07c20fdc023823b131e366c309884705e603440674047808e191439a8a1500462a2c08882730325011e0028bc51b0a338c4c78c07076e198c0f3876119d60d3c22c83350cc2369436e89b30dd2342c4b880cb05ee0ac40ca86e514ea0f1404d8a6e805b329460383ab089614945e2881314fe32445118afd059e087467182df089215ac6b78b8d131e0c1467b802d040e263c182898d0846104c06782d509e602e4174804f05fa0bcc17b8573012a011c311402d80de0b9405982fb0f822c74157849511360f1401687350395041e25f820c81a313cc170404783220cca01ecb0d089614946d686db060a301c09f81cd03ae13ec24584730f1a0e7422f8c91007a1ca422080bd01a2148c5e28203092a284c4098bcf15161d4453f8a150ad6077464c804681eb231c2a78981131a001407489910db6099421f8445088e03b4270898f100e106418c8115041204bc1f682bf0daa1bfc27d81d70bea160422b8795043a05c40f085751096250c16781231096263c11c8305058e13cc11b823f074a0dc41de835d0b62041c08680f5049e0932091c4b50246126c086833b0ce104be002898d132203a408a820913021b6c21f8445088e09dc25f820c824700cc24f80ce822b263c20c88c70a9e260436d8265088e03b42708305100e04fc09b813b039a224433f8a7b03ae126c41f8823108613ec245839d02de255416c82eb0316174c22f803d0ca613cc16880bd019e034432582870c3a089c3a340e9800a03a44c181fb051503a64c8898d000a03a408a812b0246264c18c898f075a11fc0a582390832240407281fd007604ac4c689910db60c144c08807033a069409781eb09fe075405281450936013c120832d008209ec466878d157607042af41eb800a07ec4018211018e02f2091c12307b904564c8898d024603a44c9819b000a07b408a81ea83830d7c0e0412389fe1b6c212411583f207fc18c898d13221b6c4c78981027a04dc09d849b081e10a413b40e9800a03a40fd828a81d3263c14680e9014a028c08a40e9800a2804002898f01d20afc16088d681d30c8c0cd800503da081c4c8828d130213844c6898f100e0dd447d82c70832048c1038a5b01d217ec0f04323833600140f68207118e153c10c8981131e090c15f82c111ad090e14684e1131a201c1ba88fb0c2e106431089c106622354276424186320902076c8e9143503a616388c70a9e21ac10d80ed0dee03a421b42318486285a074c483086a1334118814d01d108c62fa807d054209442ba868882470a34270898f131a201c091812709f6122c22f8231142e0cc40c1430f8db20c3622b81d685db27dc1e642d7901a038216ac993131e0c1416386c509e60944174807d05fa132c3ad830f079e0b543a14265932213dc1324277931e106418c830509c2260c4c6880705d6062c4aa84f303c2) (q (ReplayFast.packedGroup 6 0x15043b789c30bd9014602880a3025101464c18993118e153c49984e1000a07b40f8845b13da0e4c4118825150a1dbc3bd87a307021462014c19b13022644400800b19ee0014603898f19c63484014898f0336001403582c1057e23bc0f9820c80532f741068101140e10b40d181f3026a2a944768dad0bb204fc09d898316ee138c0f681f1093613441e98b0d178a0144234856f179e264c6b78a7f17ca0dd42a78567118e08042ea82a104322914362894d11ba097c1318a150b562e3413a8a950a420a4c52b8afd0ad614343aa8a2d0cc6326c29d87a10f46242438682f9005101f64c184571326231c2a7820710d605bc52d85f5046101ae002819b00d607cc106406b931e066c4c880051302002c02889930256260c463854f06ea273409b813f09c2200403580050256066c4c889810016014409f8801021207b427f86ba80d7262c4ab830508e217641a083d500aa07b40f882c7040221ac10c83cb018201ac2198567064a0a842ea826304be148412a85b90bf615dc2888289034d01ae4c18993118e2884114825100fa0acc26786c50a32158c411868880a304ac4c1813d0276273409b813f131e200403581bb131627dc36888cd1566114a019c79b022213ba00eca2f0c9e1432008c9f71575002e4c0898d100e0014008898b0d96002c23587cd132200744c1820d033616d427f8265037e16443768a070359007647386cb13020014466819b140e0994577400b800a002c4c682950b6a0832005c011130200144c18b771322002c008898b131a12744c0898d0022262c4c18991003a1224365872501721a74403815502ae066c019844704ca115c12e812c8067001414a89811306233436581ed040e09944b784fb0599002e652898d13161a2c6478c070336281c5c6800b0a621d441068aa509c636b4216811107a62334365880719ee0a54268856f14fe288c54f8051088a348424e826512de263c67184fb0a9600cc1db89931ae2198c18c8419077a0204000808f073e1ae407080cb043a1ba41768088811f10b40cd820d06122aec0708407058223ba040c4fb085a066c1068457111a0c2455d834501c2101c09d849a80a310b4088819b140e2334365852714022244184825d06c6092c3cd8907030612744c7401d931e2634008898b1306001400e844713021b2c132899112de13ec019899308320de46b88b77171a0a4440386ff0fbe1f9c6908dad19c632943458c8f180e0f4c268852506fa14c43a8856b033603b46c28cf700a20fec040894312f629c43468a7f0a96079c67580c3178a14a2040c6cb04ca25bc27d803313260c6427088cd100e07843cd845704960c2427540518d9609944b784fb0066264c270895503c22264176890e80671b2c367830c803b00140cd8033033626340028991052a07b44c1801113162604367801d04860b0415f88d68067264c18c820d03e6068c09d849b081e10b200ec5bb0b72296c22b848b08c500464c0898d100e001400886a5041a066c50389910db60a544fa82650b6a05ac4c14011803a1aa4586844b130226344038ca519ee0014603801117ba08340cd8a07022210b45528dad151e138c4c886db02be00cc00e8981131a201c00280110336083455284e31322057c36d842d02222a3c5038dad11da2f743548b0d0896329467b8c07027e04ac09b813b13062ddc1d584690ade29fc224829504ba00b44c98051129a023c21f81cd1a42127413286ff192210bc51180810db610b41768a470d0e073c10985f08103020450a8be5178a2f3a040cd7102b232643aa8663132602044d986e90c82338424d890e811f26044c6880702be25346b88993000a066c50386db04ba0a546d6842d041a1aa46528cf7180e07c42538bc5179e2f9450a8a9902b21d5469089f504ca1bfc33184fb038e0f3452384eb04961e8c3b782bd095100ce14a8d21093a27d41328afd0b6a324427d898316ee2f14220830f07560f444098bcf132635c453f8be5063201442248a2305ae25344ed8a1505da056464c8755195e198c04089b30dd204cc53a8023026100b636d89830cfe09742a788c706aa29ec11084eb11d2092c10287a280232634002801113060a542da820c802326340028295002216d41064011803a26044c8898d13ea13ec24e8c9108822c34016819b000a0a54270808f088e004452d81e10c0100464c6849d19221b6c40386ff13ea348457e8011180e08340fa8207006605d454a408f800a149a037c6e503a100b64c0801d1322263457e80ed0db62c344038005180e04f409f812b0cfe348424e89f506b21bfc64887e3088200b4324852b0067112c5bb83ab0a4a2f144098a7f08920502016c9a10cd6250c510401d93022634403800513221b6c106801d130616d427f86d4803b00140cd8a07131a264436d8981003a11ac473826500dd0076002820d131a264436d8981100e00742da84ff0da90076016842d022200140cd8a071b5a08345ee898d13221b6c671898f161a112c67b8981180e2ddc1d584690ade29fc224856b0066264c6b88319077a3484132808f130226344c78005005a00cc4c989910db6066c1328d21047210646718c07161a112c5bb83ab08d215bc53f84490ad608342168111151e281c6d68ca519ee04fc09b813b0972126c00e801f05ca243c3f482ed08ba2bf41d180f6811f) (ReplayFast.packedGroup 6 0x2c155800d16ee13440248011132624cc35483d31306231c2a78d6f1a4236b44ea83c71b0a33dc603813f026e27340e68021000604dc09f8981003226444008a871316002c00680490022264c4c1854f118e24cc03589d5078e138453b8a5b065217d44d28611022610b4094860d0f362054019824b07ee0da403b841c804315bc55288ed022204a453f84e300fe01541a08535005a012c28285f5194e15f42a186111446008454f8ce10eaa1cd433186e913661b743b2802b0706073c6d283f90e71008611d898b078e0c14238877511b60f543d087a3112a092c16e40198022000c4ea800b078e00841068101022210b455288ed151e00640f180a50146016c2ec87090d0e1dcc04580a101f603c200cc021041a002c080899100860064368898b001a01441a08ad7034101464c786d113160c14006810103ca0b043734019930226444008095000a000c4ea8021041a010c0fa82070222002c080898f088e00444c883c70032262c006830501c20fdc25140438006001422389830276263c09b849b0016008408088ef00f226444c083c70022264c4ea820d11da10b40888a8f039a0d0402586d113161b8c2fa8051060a0aac6718c91180e2ddc1e984d10ade29fc36d8ca714461cd4234834d0ad62c346b78d211b5a361467b8b8d14ae1a144198ceb03ce010c1c1405187c6102a025c13f1306200412e81d7039e13ec2e983070085008600189811322200400583c709c2083402584ff03c60294051876904b213ac2c9824b0041012e0888005041a2644001801113262604270898f1306153c4ea880100160f1c025898b001a0c14047898f0096262c6488441060a002c1558005001a0444080820d1322000c223801113260a344c084e119c62ddc1e98983118e153c6b78d211b5a275440083c71b0a33dc603813f026e0734477849b06820f5403c84d101be01dc58685250326019436d86e10dc6270c65385f514b626940dc8b8d0ea2181452b856b043629c413a868d0eaa29fc3318a230e6a1ba44d986dd0eca0d3c22c83350cc23694101803700a1019609f8983118e224412e882300ca1a1a047c1f5011e025c1a084f70ed213ac12580210b26043a04bc6e1000a08340fa8111131e0f1c0f28457058201dc464802f0402037c555408f90020254103898f060a0034088820d088e264c4ea8801078e023c411802f0132025c04d8079058201dc4f38332813710b408883c715ae1da419986a3076219b42fc86010476186c1394099860a0444343836907ee0f7c3b4824b00f22434336409589ee1b52047c7d10bea13ec36a405180560312025c111000a08344c180111326000c22389d513022644400800b078e014422386d10222040410688c713aa20041e3813f026e04ec0e688ef1122097424d834100f201dc41185f5104a1a1c56a84fb0f1a169c027830b009605ca028c1f5040e006427b86ba80331b444c98983118e153c028858708ae17d4464802f0ce61e2400c816104960f241b44065939a260c22b81d709f6104444a8043017e0e74199804b009e1f5202cc6530cb62682024c4fb096d0046001843f088a27544c089911002002c1e3831900220834088842d053213ac3438aa50d06138c024806500b204ac36440599306002c008820d000627541e38319154a138c275824b088e26044c888010f36016407040658092031c1258a870f46262c3d88177006e01940c687c306020c54147843c80b3263c20c8319027e04dc09d81390936262c1f988cd120e114a008c00513022644400800b00222a1c4c5805901ca00ec1d680890b6a0832044c98b09fe028c2ec85d30a0e08b457b4059932226040088a771002002c080805909fe176451280a680b300444c8898110020c6400583c709d6092c2bb87b1000a000c21f84450d0e031c1b98111041a0164543898b04121f0c1538301062a0a5c0874059930626040018011132229dc11e800b10022a1c4c5800d09c20c6421f844513aa0f1c09b81cd03c613ac34381290496031c3cd84c50a0a17e430080590b660fca008c005001600444c8898f03ee260440086bb09fe16d410640118632002c1e384eb04960834008898f08322604270899110020ec42bb80210bf218044aa808909fe164c12c40898632002c1e3868706e6044421683bd000a08344c78419000610fc22289d5041207d43e182ff040e0bcc04486710bd6126a044c0ef068e034438b40519306075c23a86a68053263c4ab826880230c6409d898f026e126c20c800313aa26044c88801088e260c00581391316233409f86d100220fca001c981132220040058005033600a4028820d0202068c0f98135154a23b447785d91306138c1a0805d03da07c4044819b000a002c0288101041a068c2ec81ed154a07cc477805d09c623b42168111005226044c88801078e0c6434189f109d6129c001824b0f361e8c48487ab0952237430c4089932624cc24b88c700d602040448331142e130c31a85aa8113264c4998983118e01ac2568431104226ec04f4081932624cc3cd88150496285c19883b280a300140cd805103e60832035c99310461cf2028c029132226040cd8801001604fc0958137139a04ec028812b1306273409b80291322260453b819b1002002c1e38319020210b427585d9094e092c0f883b10aee17e4300840d0bd2)))) (q (q (ReplayFast.packedGroup 6 0x8340cd803f001e264c20c8011131600341828239000e21ec00a8017057e0b0424d88ef09ea265c0d1810b07da2a3c2a9849905c2004c13d4017931e264c11c830508321a5c16c82e5132e154a003c005000e00444c5800b001a003c4c9803f0336281c10689831302263c4c888010006005c1f682bf0582126c47784f5068a042c54781a90932138c2b680190afa1b5427b888d15de21c42644019931e262c182843d0026010a00bc005000e0044007800b007e066c10689831302000c00b84e31549005e4c9898b001a1a5c4cb898f083208e4172830505b2062c222819b140e08344c888010ada0bdc17d82f3002e263c20c898b04720b9417982fb05ee0c1416c8697087e11140cd820d132215f44ba88db066600b408281b5049602ac0d740178f32008436a84f709fe2bbc35c8209101a188c1d48555023a032200ac4bd1315004e05680b7097d001e4c7800f132600444c58239060a0014005800d0832066c503820d130626044c888010006068c0f9803d1362126c134813f128e1a5c16c82e50002099c1908405116e1d7400c85f3049223944ff81430856095c29e84b10f6e001c06b4011807e00140cd8a07041a260c4c089911002000c36888cd0f32160435d84f7111a2bbc00884e31549004643884c8801f00fc002819b140e08344c1800b131e26440018981001e0044025898b001a004c1fb83ed057e0b0424d88ef02161dcc0d48a8f012603c407e808d0105004e0cd820d007e004c2718aa4802726040058005132208340cd803f0022281c4c18003009615b400780150afa004c1cf86e108ae20042c0888d0ba6005c019801f034100ce0058981000600144c789911306066c50380110096262c01f820d001e0054370857d0026115c1a0856d073e20042c0888d0ba6005c151843f006608cc0d04033821605ec4c7898b060a01b40198773012603c419980f909760ee4023405199221a4c034404782360ed200bc98f13160c14115806d11b600cc1128249066611bc0828433002d00ce4c783eb07be0b9417b8333020a005e4e3817a8027260c4638819002622da00ac81910022b244ed86d50b02223443884c8802326040058003000a263c4c8819b140e003c10681f3034604ec24d8017028604fc06c8983118e008440c81e51316263c1828003000a066c10681f30276260c00a80108027263c06c898b060a260c4638819100215b401481610476236c009402990b629f200bc98f027e03644c583051306231c010857d103229144e1834109ba23bc2b6822b11b6004c42d885d08dd004e4c188c70a9e20644c786c5064a108c03d82e505ee2a04028400f800a066c503800b1322260c00188c7007e2604023804b1316003c1a28028801f263c4c8819b140e012c4c58239060a003421f8445118e0834400805b029a049c00086e115da25b40eb8269004213fc2e080130216003c10480170362015c1a5827b016e062c01983ed10a215b202dc98f131608e4182800d118e20640cd89911002223408b834109ba265c2b686d50afa010c46d807b141a016c21987d9057e126c16588ef09ea1dcc19983490696037411a405b931e01ec0068341132e08e40cd899108de0064125802d057e126c16584f50ee60d24534404780062064002819b140e08344c881f3027e008406c875d0dc2262c023803c80a3260c46387bf0f6e087c2d2402d801a265c4c78239060a0bac38382f70059012e40c88010da203fc44c84f70d75011e4ff844c807f260c4c0800b1322200400184e112a602d451d888d007e002c00289911302000c4c180b5147622344a984e10336281c40088190a9e231c08b83410b7611bc1148a21065e1aec2e986d5060e0b3c2be804310ce05843628689125e10ea01fc9930ba60c1c35d803f068216ec510832f0daa15f4021c98b131e08e446d8032807f270c36a4033931e0c1420c8239031608dc17082bf05fa00b627a83328033263c11c800d132204dc448849b04d215f44e183210031008609e813f0f310066124846e8023264c2a7813d026e23bc522849b00f221841924003801626041e389911002000c4ea80110256006454380491316003401084ff03b2028c088842d15ae04a40be834501ce25b41998a77151d008600280110b6a083200cc01103f604ac00189d513022644400800b078e263c00c84ff03b202940518769022210b456b812902fa039c3b985d306660c1c54784e1041623240278147007e117a00cc005002216d410640118022264c00189d513022644400800b078e260c2a788c700322a1c499806b0092262c006802103b2078c051876900862a9447681290d0e019c3b980a10e1202140784021800a002c00189811322200400c8a871316003400889931266260c463854f13aa0f1c010802d041a044421681f511da2a3c1038033068213043b482bd0bca1a1c0e786350176244a019c00500062754016820d154a138c01081f5040e26442238981100200444c989830032153c463893300d6012401986db150e002c22b85f5008e020410088b709020bd41f486b0808729dc1948345025100ce05384f7061900b601080050006260400c89911002012400889931306153c463893300d627542708a7714b6115c19485f5134a0834302807d03e900860028003088e26044c8880100322a1c4c58c910882) (ReplayFast.packedGroup 6 0x1d442b58755000a066c50380031322260426b88010d360fc46908dad180e13442b78a7f14461cd437489b3092600844638d71007235e447b8cff19d600cc4194021804220642a7886710b100862688dad180e35c401c8d7911ee33fc67588330cbe2e341484013800e0014008898b13222604001856d10020124106800b06520d14010803b0b6a13fc2e9876d0ed6004c397402193020014008898b13222004003819b140e012419483450006266c648844100160aac14d8ca70ea215b43d8820f09ae1a6c1f88d211b5a00343548cf7180e2ddc268856f14fe288c54f87550012231c43d8d710cc6003c67087350dd226cc01c8d7911ee33fc67580331065007e3b58a268033262c01d8012802f1b6c3eb400f9326262c24d830500c601ca004c3290a82115c2c8840515d6088447282048003001c0028011131626444c0800309ae066c5038dad041a3244220800b001a1aa467b8c07034607cc09f812b13062ddc1e98d2109a200240a7814d00021b844168a3b0bb20b1454b856f03e235c453f8535003210cc4a380170936017467081a90ad6059c3aa8b8d173e198c148865f0d261ba44d9800f0bc620ca00cc9811322001c0018009105a0534093814f0d421b84513858d0ed62b2a004c19b041a000c00f89530012138c55240098022262c6488441000a301c0cd820d03e604ac5bb8a07000e260426883d30006007c4a9856f14fe14d45ee8947129e34844c181a3132236b4005800d0d5233dc2b687ab0f521af400c88c7119623044c98d710c062bcc24d8ce10ad61d543318bc509a232445e78be5142a326434986e91366002447b8cff19d620cc0c48a2f171a0a4200cc007000a26444c080030ada1ea40cd820d03e604ac503801f127e253c4c1813f0032050c27b84c1150a1f8c3b68021096a238443688b68043000c002819b041a07cc09580071302260c4c8856d0f5224fc4a7813f100200842a484a903be16b42ce821708bd008610c85a108f6179200cc7a913060064092854115d6238425a862f0409007e0cd820d1302007c27184e11549003e4c9800911ee33fc675800f19c1007e002819b041a07cc0958b77140e001c4c08afd09a234841e98983027e068c008898b132220046d68c910882002c155800d0d52000c67b8c07053615b43cd84ed194e1d4400f8125028602d42a08bdd0ade29fc5118a9f0eaa008427f80a30bb2174c58685070fc61db43b585af0e5e1cd44cb822d0dd209244d980b1092600b457588e511c20812010c003000a066c00f882f028608340f9812b1306001c4c8898109ae07c402180050336281c001820d03e604ac4c1801f016a2f745bb8007130213445e28bcf17ca07c43548cf7001600444c582ab192211044c8829b194e1d4460383d30ade29fc5118a9f0eaa15044178143024a15b43d88d21027e068c6d6800d0042009429e8a1513fe326441980450dd226cc249803f118e002447b8cff007a33aa010c0050336281c001820d03e604ac4c1801f016a2f745bb8007130213445e28bcf17ca07c43548cf7001600444c582ab192211044c8829b194e1d4460383d30ade29fc5118a9f0eaa1504092856d0f62200427684d70d36348409f81a31b5a00342c18219118e35c43318033193220cc02286e9136600843b685af0ede33ac2f38cff13fe0462010c0290afa083c01e80208087264c4998a16807f1eb44c18aeb0b42239447084d5040a12ac360403d99c2126c47c830500f201ca019c4d10cbe2e341484029930217b200fc01113163244220800b0556001c002899100060a6c653875113022004276856d033608340f9812b16ee281c57e84d11a420f4c4c1813f034636b43548cf7180e2a143b6876b0b5e1dbc397856b0eaa00641a089cb14ee141c2e58bdd0ade29fc51187350dd226cc2498b0d005a007c50585db17e62f145e78be5142a20cc6758cff11ee002440c88b70052216200fccf70d5236b44c18b771a422bf414d880109da00b400f89830a92168413085e4803f2ddc4c186a919ee160c54a81d117ca007c0108218805b21ec010809100de2f92010c8c710f6002404888f70dd6054c67f401f8a9e17740048a150585006640080490651005e4c18433128e2bcc20484031326108c198854f118e14e2009c3ad01110046003898113222004543400f893601d447c40079302002c002898f132220040018007025607ec0078993002227ac15f8049041a066c14585b5088a10fc1fb83ed09fe17643b986d50d76174c1a2810b0afa262c183896d007613742b682cf002e231c1d788bd1186057448182810f1e061c1538a8f072a254c2ac8012802f263c4c5803b031e08344c98819025605ec0c281810e8a05240d98273050208ec15282a702c206f4141401380b2094a008c00b000a26040038011002615f44c5803b041a16d4052812b002e00444c5800b000a263c4c889810006001c007899300260c1437186e1041a16d405180a509fe20042708953051a296c00c846f065e092c528820d0b6a028c05281fb051610fc222819b02560f1c12c8ae1085a1da41b7804f030a142409080d2803307944c74017931e0f1c37e4013841a16d44c884ff10021b52008c005000e08342da84ff13022562007c005000e2604005898f132220040fb86d10daa13fc2da820c800f263c00580051306)) (q (ReplayFast.packedGroup 6 0x1b5400b8991131a1b6c009829f1301005e4c58a89002a20d441b888d130100564c788cd022208344c68001132a0c0c10e8433129600bc1f285ef06d60bc408f804f04960dec22181990e06143c25780170dde229c12d401380022654005898300260bb44c04013800226440108111000a08344ca898d13f20c1c14a83030866252c0098015124613a427386370a2e24b4547801907820e3c08f80370a3610f200ac001132a0c0c4a5843300420444106898f001e00541e08399063e24dc49a80e3023e0bc4405819d00c202bc3bc840a802700044ca89910606252c219898d13f20c1c36d87fd00422334544821d131e0f94007804f00260d6a003c4dd000d006e6528cf7003500264098a7f19c619144c78ca519ee06dc67b83b70742198c675876105760db422c83530cc2369436e89b30dd2342c686897105ee1eec0c980088033177c4ed880d12ca284200bc20d02222334365821d005e0f944c78001132a276c18184331296047c1b58013032e0bc4117831300f606ac013847c802b1b6c4ed8013931e20341b5802f05e2047c408807b033a01c4170400f847608e44c9854f12422ab2005c13d130600044ca800f1246002c4c9854f118e01ac4c88995104213a45398116801700040078995002626442748015002e20d40058019060e2a144c04019931600dc154843d0afa00444c0400b800226544d58017078e04ec491800b139a000401083c7132a047c47e85cb05da260200bc00113560f1c09d89951246002c08884e9139a298c539830313d217bc0d4824b09c61a7c4c086ff0f4627dc00f401580022644010800f132a13a44d580131306263400a8017106a21f44c040178db6044400089951246273409f813d0c6e27a43138a47035221ec08f89cd0056262c01b8019045a23bc02a847c802b0c1c4fc400f827e04f44c18001132a26440148001132200846c2899519c6263c67b801313160fd46488005027a36b45bb83d31306301c00b82ab06f2348400a8821106a20dc6b8802d004a329c3a8856b0066108c164800f1a161d54331876106da11641a986611b4a1b744d986e90e6a288c53f84d10add00ce0008995106e20d401083c71316263c11c830513020bb44fb880109ee00441a085cb09ba0cbc2be88ef04e20b8446d824706ee21542f787a0805b263c000899510ae23bc1a082ed130100a64c9882101522714564402590fa260200ac3c71316263c11c8305027627340008995060610cc4a585ef048e044440588ef06ce06a408f807900ba005419e840a804326544158168802f004c000899119c6001409f813d180e0de45e28b7707a6263436d899509a214946908ca507ea204c53f84490ad6005c41a88370022260200bcb7709a20f4c292881314fe2f3c4c1899511b2361436d8cf7192236b456483031ae2252c5c68bdd05222f9434a8016803732643228caf076e0e843318ceb0ec229d41b6801b02da116414e8486802f017c00b4019931600dc13d804100a5005e64c86b50741004e4c88001132a260c466813f0da204f422e88370b462604008c88d1251003e4448994801726540ce880b157a1452004c6eb0cc9001e27b83fc800711b444c4001930200146038cf70016000c0038011131632441558441041a066c50389911b5a20040248d2115fa0fc4004898316f2209c0fd803b0b6a134458684ff052a174c36a8ca70dc21d44107800114ee26bc2b787ab0ed61db42d78a7f0ad6003c4c98d6f0b9e206440f8103152a0e8c32f8051158e219c237400193020014008898b13222004003800103360124001820d0012260c2da84ff0daa1b8400585d3007607ec095843f0b220ca41a280190026264c2a289330afa10bc4c1898b0ed607a40b183af114206043c7827f0ab6109c0888a8e802715b427184e11549003e4c1898b01d60062004c0051322066c503800300260024370882d10e2276a004c013000a34844c080070022264400184d71002066c503820d0d52002c67b8009028613dc26e84c1135e2a1443e87a90d7a1f8c3b687710ed616bc397800f0b6a067c00c400f9316324422082ab194e1d442b5875512a62f744a3894f07e236b40028c0716ee13442b78a7f14461cd437489b30926003c46388c11ae200e43018d7911ee33fc6758833142a2f945e28bce801f2ddc2688953127e251c4a78dad180e003c40c854f10b20b6c43f83ff0ac212d42cc80210a39003e6b880391af223dc67f8ceb1066197c5c682908013000c0098953130226440cd820d004a260400280111316264440080070336281c0248329068a000c0098953128e253c690820d0016003467b8c07001216d427f80190ba61db43b5872e80131ec43d4898b19221104155859108ae005c653875106520d142028bdd07e236b43548b7700121344463887b119615bc6b8800f0c0629fc6708a230ad61cd43aa86e90cc626cc01c8d7911ee33fc6758833142a2f945e28bce804b15b42718aa4804309e42f240139302264440080070092000c009814f029a1b8441686a10b1a007c56540139302066c106801309c613845524013930200444c589911002001c0248003041e002c006829b0ada1e6c0098143068213dc53b8a850daa10bc3b6876b0b5e15f4397802116ee04ac01d83ad0eee09f2010c0070d5233dc008898b1922110400582ab194e) (q (ReplayFast.packedGroup 6 0x1441a88370021001600380051302000c4c781f713221b44106800303f60004009830312b2223c21984ff0222110a002c991000e000c4c781f70da200044ca8005106a20dc0088980800b001c001898f03ee001427f8959130100160038003000a08340fd812b0002265445f81ef03ea065c0cc8021041a04ac08883c702fa0bc416982b506ca0c6c1228214800f0004010898d001200044ca800303f604ac14a88bf000e2602004c991131a00044ca8009106a1b6c41b8011130100260008991000a000c0fd812b041a26544c686db084a09ac0548d71052a2f141f883d103ea06640f789f9060e338c4c786f906f204446c28ca51a42209c603801305a62f74221800f000226544c88303128a001400181fb025608344c686db084a09ac14a81ef05a604444c789f9060e004c2218bdd0a2624743bc80a91ae22f141f883d119c60de46c28ca51a42301c34587df001600c40068b79102e1e44268817f05be2f3c3e5875117ca0c5c2b58dad0f26180c50a8009171a0a42007c98b04da00ec1fa8165075a08e46d682ad14821d4401a856b066603cc40689db16f213445c68bcf052214a4004400d9322001400181fb025608340008995131a1b6c212826b052a07bc1698111131e27e4183801308861de405487fd119a005410e89ef11920d943a281510296036c1a8400b9322001400181fb025608340008995131a1b6c212826b052a07bc1698111131e27e4183801308861de40fa819901521ff4405878b045e240400a881705e1001e4ca84e7002d000e00180010041000e0058001132a264c49080070662144c00089950006172c2e489c31321000e4c1800b1326231c0038331112204441068001132a24842a786c500060f1c289819d0b7a0c0c28b89e9005e2a3c16e8245098d002e00080070662002c0068a631321003600080070662002c4ca8003001a0834088898113de0f1c49189e906ca092c2748a730a2606740d484e3132227dc2f6869f157e289a006c0011356002e00389ef0636000c1e38331130600044c8820d0222004c181843306ca091400c8003000e27bc1e3811100020cc44c8830308660d94122824b00262f744ca8cf7000a08346908ce3131e0c7418d83171b5a0de46c28b7707a6260c60383f5001a0a8c007830510160d0403c8bc50352260458684e30d3e01744fb83ab0f460b9c171856f179e1eec19c83e714fe2f9437286eb1ae2172450a89c3144e0a4c2f6856b0dea2bf464883a3003a32643498a2d00160e8200cc98b119a1b4444885eb005e202c54784c7035d002e333865d19d5000e003833116ee260c0008995000a301c4c680191246264436d84e7052a002c106899512460cc44f481111322139c2de86370352138c2e5898d0db636141e9831713de0de46d689db101a0d945c6824b0522000c00f8439192235c42b7846914fe11244c88d21131a14b428585af050a006a005c99312d2231c33a889100160e2c496401b8ad6006a00fcac9057229cc22b4019931a001c19889830002265400f898b119a1b2c4488019000a08344c1801f131623340038331131a1b2c10e889102220f940278179171a338c6c28b7707a60004603831713de0de46d689db0f2623a45e28303052210cc21c8365049632944c6898b0d162ddc1e983d105be1d442b58983132a26441cb8d2119ee142c3fe893d036e1f7c3818d710b5212d437787c48033264c1dd86730d9600044ca84250a1602a427f86f3117e0724435400b932a0064005401f931e001400389830002265400780251326153c4908aaf003e0e2c1c68389064e1cac4af833f0ce60caa00fc0251322007c4c98007066200044ca85bd0015007e4c18993118e001c1988005131a1b6c4488111041a08740178b8d1a4200044ca89211ade0fd46528d8516ee0f4c6038dad001606744f48517151e28445e2838309a20a4401183d110260a1400f875114fe2a640ac4025931a260c00383170662264436d89db171a2034690800506360c742ec8dad06f2263c1828001132a0fd46718111041a36145bb83d3180e109400983030ffa10cc26882910a4a15bc53f84490ad6007c6b88921118e0ce419b80a91592145c448819d0b96172445f8587039200bc0d48a8f009a138c263857501e602dc11b401f97ba2f141428008801726544908512800f00040108007000226544c9892113062084463800b0606165427c8433033a172c2e4820d022206bc5478991138608744b28a108033172c3e84017906a20dc43e4013932a252c1814007800226544c8800713161b440098835106e00444c040138002008400983c7132a002c1818433129617bc1238111041a0f1c2f5802f08a1001e0008991132a005c41a8837000e36b445580111301001e00b89910002265400c8981000e0bb200cc019192200044ca8017104235c441b883500260aac1fa8991004204441e383791b0a348467b8b7707a6260c0028c07131e338c182800f13020bb443e801110021374653857d010e1d4446d837709a215ac1ab85250eaa198c3b0836d08b20d4c3308da50dba26cc3748735144629fc5e28812803300044ca8017106e20d44c886d10022260200bc013001a00044ca8021022208341e3800b060610cc4a585ef048e202c54789e2802700044c88021132a002c4c1898d052a27e43fe86db060e) (ReplayFast.packedGroup 2 0x130e25fc4c2899100022654002899310422484106800303f604ac28985cb0b9209ac4e18550800b00044ca8991000a002441a898113ee001a004c99100020014106800303f604ac53184e704d6029c4008980800f0fbc1764005800e26440018001132a263c0fb86d11302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000840000000040001000000000000080044000000890000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000840000000040001000000000000080044000000890000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000840000000040001000000000000080044000000890000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 55, 59, 86, 90, 103, 156, 174, 210, 215, 235, 250] 0x400080000840000000040001000000000000080044000000890000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 27 ≠ false
    have hv : Q7.OrbitH7.ext p d 27 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j6.mp hpred)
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j3.mp hpred)

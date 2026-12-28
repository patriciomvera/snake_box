import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x380400610bc1702c020) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xea0d419825) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x118e2a26c)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1f23646b8c9)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0xefdd8256))) (.fork (.fork (leaf 0x1961342580b) (leaf 0x70060)) (.fork (leaf 0x1da2c4568a5) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x19a32c4584b)) (.fork (leaf 0x10616f) (leaf 0xd85a9248))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1f23d474879)) (.fork (leaf 0x16a2b452825) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x400708dc1b034050060)) (.fork (leaf 0x15226444809) (leaf 0x1318b2))) (.fork (.fork (leaf 0x2b03603c0590ac15024018) (leaf 0x1822f4588ad)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x1578fe)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1aa33462845)) (.fork (leaf 0xe21a432849) (leaf 0xccd92242))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1f23d4728b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1c23746689d)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc21741081d)) (.fork (leaf 0x1822c4568a9) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e2384688c9)) (.fork (leaf 0xfe1dc33837) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1622a444829) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11e22c4380f) (leaf 0x10d613266))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xb45612c0)) (leaf 0x1f62ec5589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 95 [93, 91, 79] (by decide))⟩,⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 18 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(filled h 47 (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(up h 101 [102, 69, 37] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(low h 44 [43, 42, 36, 60, 12, 108] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 8 2 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 104 [100, 112, 120] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(prev h 1 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05404805) (leaf 0x400608be1702c050040)) (.fork (leaf 0xd219c31847) (leaf 0xc5d84306))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1e23bc58871)) (.fork (leaf 0x17626c4981b) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2402803002103c0700c010) (leaf 0x1b23244c859)) (.fork (leaf 0xfe1ec3b85f) (leaf 0xf45e13c0))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11221404805)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x1a233c6388f)) (.fork (leaf 0xf21d42a835) (leaf 0x12681c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x34c3985b0ae14e28843026) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a24446885) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x2023e4788e9)) (leaf 0x17e2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ce35c63847)) (.fork (leaf 0xf61ac3184b) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f23dc5b877)) (.fork (leaf 0x15a2a4528a3) (leaf 0x129e4c496)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1c237c4f85f)) (.fork (leaf 0x14e23c44887) (leaf 0x12f82e))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x16a2cc51893) (leaf 0x153876))))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1ba354698c5)) (.fork (leaf 0x1f21e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x19216428849) (leaf 0x2023c4708c1)) (.fork (leaf 0x1d62b45588b) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1de3ac718cb)) (.fork (leaf 0x16e27c4c897) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x11c808)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 10, 34] (by decide)),(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(prev h 6 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 48, 80] (by decide)),(up h 108 [100, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(prev h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 83 [81, 87, 91, 67, 115, 19] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 99 [107, 115, 35] (by decide))⟩,⟨(up h 53 [49, 61, 37] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(up h 111 [112, 79, 47] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 89 [90, 81, 73] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 100] (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1822fc5e841)) (.fork (leaf 0x1c61ac31823) (leaf 0xc257d23c))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e23bc768e9)) (.fork (leaf 0x1762744d893) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1b235464899)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0xf1ddc3b6))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x790da1ac35061092)) (.fork (leaf 0x17a2b45282d) (leaf 0x1576a754c))))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1ba3346284d)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0xdb5af35c))) (.fork (.fork (leaf 0x10b13f) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x1ca38c51863)) (.fork (leaf 0x19626c4788b) (leaf 0x106e06262))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2cc53897) (leaf 0x2b9)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1131c5)) (.fork (leaf 0xe21a424829) (leaf 0xd0599244))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x1161f5)) (.fork (leaf 0x1c629c528a3) (leaf 0x127e48276)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1c237c6d89f)) (.fork (leaf 0x14a23444885) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xba15429815) (leaf 0x19231c24847)) (.fork (leaf 0x1e230458891) (leaf 0x173ee05be))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x1b635469853)) (.fork (leaf 0x10a177) (leaf 0xe5dc4386))) (.fork (.fork (leaf 0xd212423845) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1a626c49883) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0xb7567236)) (leaf 0x3e85f0bc1762c85509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 96 [95, 94, 32] (by decide))⟩,⟨(up h 49 [53, 17, 113] (by decide)),(inc h 5 2 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(prev h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(prev h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 91 [89, 83, 75] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(bitC h 33 1 3 (by decide))⟩,⟨(up h 52 [56, 36, 20] (by decide)),(inc h 9 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(bitC h 57 1 4 (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 34 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x19a32462845)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xc958b240))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1e23b458871)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1be36c6989b)) (.fork (leaf 0xfe1dc3783f) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12223c0880f)) (.fork (leaf 0x1de2bc5588f) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1e43b857) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1d22a453889) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ce38c638a7)) (.fork (leaf 0x15a2344280d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xb1d5c2b6)) (leaf 0x2f85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a04406805) (leaf 0x1b633c668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0xd55a3344))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12c6514a0)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c237c6e861)) (.fork (leaf 0x15226444885) (leaf 0x130830))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ea2d459835) (leaf 0x15587a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1f43d85b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x5a034)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e25c43817) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xbc5712e0)) (leaf 0x1822fc5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 98 [100, 102, 34] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 7 2 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 0 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 14] (by decide)),(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 10 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 112 [111, 110, 48] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 90 [89, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 3 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe2fc5d83f)) (.fork (leaf 0x1c61ac32863) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0xea0d412815) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13e2744d893) (leaf 0x11a62d26e)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f23846c8d5)) (.fork (leaf 0x10817b) (leaf 0xf0dda3b2))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x7f07e)) (.fork (leaf 0x17a2c45682d) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1da334658c5)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12581a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x2023e46c879)) (.fork (leaf 0x15e2a4538a3) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x11e23445883) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x17e2dc598a7) (leaf 0x18ff182b0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x3883906a0c818a30842044)) (.fork (leaf 0xd219424829) (leaf 0xced96242))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1be27c4d88f) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x3b83f0700dd1b43506605c)) (.fork (leaf 0x14621c42883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1e2304588ad) (leaf 0x1706d95b0))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1e238468851)) (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d2394648a9)) (.fork (leaf 0x340580a012223044010) (leaf 0x10e615266))) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0xb65652c8)) (leaf 0x3e85f0bc1762a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 95 [93, 127, 31] (by decide))⟩,⟨(up h 49 [50, 53, 113] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 108 [106, 112, 124] (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 91 [89, 95, 83] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨(up h 52 [50, 36, 20] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(low h 110 [109, 112, 106, 102, 126, 46] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(prev h 1 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x400608be1782e0580a0)) (.fork (leaf 0xde19c31827) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1e23b474871)) (.fork (leaf 0x1ba2744d88d) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfe1ec3783f) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0xc214427849) (leaf 0x6a0940a805)) (.fork (leaf 0x1622bc5388f) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1de37c6788f)) (.fork (leaf 0x1ea1f43a835) (leaf 0xdedb636a))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x1d22a4538a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1d239c718a7)) (.fork (leaf 0x15a27446885) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x119882)) (leaf 0x3d85f0b816e2984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x3a06c0d019231044048)) (.fork (leaf 0xe21bc3584f) (leaf 0xd45a1246))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x15a29451885) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x116a2b)) (.fork (leaf 0x13222443885) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x15229444885)) (.fork (leaf 0x17a2d4598a5) (leaf 0x154878))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x4c018)) (.fork (leaf 0x1762ac4582b) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1d638c658ab)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21742c821) (leaf 0xbb56f2dc)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨(up h 51 [49, 55, 19] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 120 [118, 116, 56] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(cycle h [2, 10, 18, 26] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(prev h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(filled h 11 (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(prev h 3 2 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1822f458841)) (.fork (leaf 0xea19431825) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1e23bc748b1)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23846c899)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0xf35df258))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x2a04c02803)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15b6af55c))))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xfa1e43a855) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x16e2a453827) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1da3a4728e3)) (.fork (leaf 0x15a2744688b) (leaf 0x132834))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ee2dc59837) (leaf 0x63e)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x1ae32463887)) (.fork (leaf 0x1d21e434829) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1c629c51883) (leaf 0x128e4a492)))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x1fe3846f8cf)) (.fork (leaf 0x3105209411021441004) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x19a32c2684b)) (.fork (leaf 0x16e2d459833) (leaf 0x152874))))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1b634c49853)) (.fork (leaf 0xf21dc34859) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x2023fc708c1)) (.fork (leaf 0x15a2ac5182b) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x1f23a454869)) (.fork (leaf 0x13e2644b893) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x10aa13) (leaf 0xb8d6a2d2)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 96 [94, 88, 32] (by decide))⟩,⟨(up h 50 [49, 58, 18] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 19 2 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 91 [89, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 99 [100, 107, 67] (by decide))⟩,⟨(up h 52 [60, 20, 116] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(up h 111 [112, 103, 127] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 85 [86, 81, 21] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 2 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1ca32462885)) (.fork (leaf 0xf21a433849) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x2023c458871)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1c23746d89d)) (.fork (leaf 0x1fe1fc3783f) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xe218428849) (leaf 0x3a06c0a813)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1e2384688cd)) (.fork (leaf 0xf21dc33837) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1d22c4548a5) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x1f23a4738c9)) (.fork (leaf 0x10e18d) (leaf 0x10c611266))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11a804)) (leaf 0x17e2ec4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1b63346588b)) (.fork (leaf 0xfe1c43782f) (leaf 0x124818))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1f23dc6c879)) (.fork (leaf 0x16a2a452825) (leaf 0x12d6534a4)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1c23746c8d1)) (.fork (leaf 0x15226448889) (leaf 0x102dfe260))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x1622b4548a5)) (.fork (leaf 0x1ea2d452835) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee35c69897)) (.fork (leaf 0xfa1ec3583b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x43)) (.fork (leaf 0x1da2b45588d) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22644b889) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x11d80a)) (leaf 0x1fe3045f8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 98 [100, 114, 66] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 120 [128, 88, 56] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 63 [55, 31, 127] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 55 [56, 63, 23] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 82 [84, 90, 18] (by decide)),(prev h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 112 [110, 108, 104] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 90 [82, 122, 26] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x17e2ec5b83f)) (.fork (leaf 0x2003085e0b816028020) (leaf 0xc057923a))) (.fork (.fork (leaf 0xea0d419815) (leaf 0x1fe3c47786f)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1378be)))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23646b899)) (.fork (leaf 0x104a07) (leaf 0xf05d93b0))) (.fork (.fork (leaf 0x10714b) (leaf 0xf3)) (.fork (leaf 0x17a2c45688d) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1a23346588d)) (.fork (leaf 0x108a0f) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x2023e4748d9)) (.fork (leaf 0x15a29442825) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x400708de1b834050060)) (.fork (leaf 0x3103205409011221842008) (leaf 0x105603262))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x2023c4608b1)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x18c711620)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x19a31442845)) (.fork (leaf 0xf21a432849) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1f23d45a875)) (.fork (leaf 0x13e26c4b88f) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x1ba3546689d)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x15229c14827)) (.fork (leaf 0x1e22c4568a9) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x1c234464851)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1d22a444829) (leaf 0x13ee764ea)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1f23a4728c9)) (.fork (leaf 0x1a22444788d) (leaf 0x10de14266))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xb55632c4)) (leaf 0x3e85f0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 95 [93, 91, 31] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 4 5 (by decide))⟩⟩,⟨⟨(up h 26 [25, 10, 58] (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 18 3 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 86 [88, 94, 70] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(prev h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(up h 98 [102, 66, 34] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(up h 104 [100, 112, 40] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(prev h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 1 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09406805) (leaf 0x400608be1782e058040)) (.fork (leaf 0xee1bc33863) (leaf 0xc6d8630a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x1be3746d8d3)) (.fork (leaf 0x1fe1fc3d877) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x5a09406805)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1de3446788f)) (.fork (leaf 0xfa1d432835) (leaf 0xde5b524c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x10ea1b)) (.fork (leaf 0x1622a4538a5) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1de3a4738e3)) (.fork (leaf 0x19a2744888d) (leaf 0x10960b414))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x2023fc7c8f7)) (leaf 0x1ee2dc53837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1d232462889)) (.fork (leaf 0xd618c2582b) (leaf 0x123896))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x15229451885) (leaf 0x12a64d498)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x14e25c47887) (leaf 0xfddf425e))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1ce38c33863)) (.fork (leaf 0x1762dc59893) (leaf 0x17def42a6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1ea354698c5)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xd216424809) (leaf 0x116201)) (.fork (leaf 0x1762bc5582b) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1f63ac718cb)) (.fork (leaf 0x16e2644b887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xbad6e238)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 18, 34] (by decide)),(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨(up h 51 [49, 55, 59] (by decide)),(prev h 6 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 13 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(prev h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 106 [105, 98, 122] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(bitC h 63 1 4 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(inc h 3 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x2023045f841)) (.fork (leaf 0xd219431825) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1e23bc76871)) (.fork (leaf 0x1762744d88b) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x15a2944682d) (leaf 0x157ea854e))))) (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x16e2a453887) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1ce38c51863)) (.fork (leaf 0x15a23445885) (leaf 0x107607262))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ee2dc59897) (leaf 0x2bd)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1d21c434829) (leaf 0xd159b244))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1c62ac538a3) (leaf 0x128649490)))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x18a29444885) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xea15429815) (leaf 0xe21a428849)) (.fork (leaf 0x16e2d4598a3) (leaf 0x176ee62a2))))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1b635c69853)) (.fork (leaf 0xf21dc3a859) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xd216424847) (leaf 0x2023fc788e1)) (.fork (leaf 0x1762b4558a3) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1a62cc49883) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x10415f) (leaf 0xb8569236)) (leaf 0x1822f45d8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 96 [95, 128, 32] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 91 [89, 75, 123] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 52 [56, 20, 116] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(up h 128 [127, 120, 112] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(bitC h 46 0 1 (by decide)),(inc h 2 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1aa32462885)) (.fork (leaf 0xe21a433849) (leaf 0xca58d240))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1e23a468871)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f636c6989b)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xe214426811) (leaf 0x15e23c1780f)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14d8ea))))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1a233464891)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xca13422805) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x1d22a453829) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1e23a4738c9)) (.fork (leaf 0x15a2744680d) (leaf 0x1338b6))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a04406805) (leaf 0x19e3346584b)) (.fork (leaf 0x1de1c437867) (leaf 0xd65a5246))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x1f23dc748d9)) (.fork (leaf 0x16a2a452885) (leaf 0x12ce524a2)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x2023846f8d9)) (.fork (leaf 0x13222442809) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2d452835) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1ee35c698c7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x5d03a)) (.fork (leaf 0x15a2ac5288d) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1e23b4728ad)) (.fork (leaf 0x10d197) (leaf 0x13683c))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xbd5732e4)) (leaf 0x1fe3045f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 98 [100, 106, 66] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 104, 56] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 104 [102, 100, 72] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 38] (by decide)),(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 55 [56, 51, 119] (by decide)),(inc h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(prev h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 90 [94, 82, 26] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 3 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1c61ac33863) (leaf 0x11e88c))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x1b627c4e89b) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x1c23646a859)) (.fork (leaf 0x10c17b) (leaf 0xf15db3b4))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1622b44682d) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ba3446684d)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xdadae24a))) (.fork (.fork (leaf 0x10413f) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x15229c51827) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ce39471863)) (.fork (leaf 0x19623c45883) (leaf 0x106605262))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x1ee2fc5b8b3) (leaf 0x2b5)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x3883906a0cc19031461044)) (.fork (leaf 0xf21c434829) (leaf 0x122814))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x1be27c4b88f) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x12621441803) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xb215429815) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x1e2304588a9) (leaf 0x1736df2a0))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1131d1)) (.fork (leaf 0x105177) (leaf 0xe55c3250))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1a625c49883) (leaf 0x134838))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11b806)) (leaf 0x3e85f0bc1762c85503a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 18 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 22] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 102 [104, 110, 38] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 12 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 91 [89, 95, 123] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩,⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(bitC h 39 1 3 (by decide))⟩,⟨(bitC h 58 0 2 (by decide)),(inc h 15 2 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1ca334648c5)) (.fork (leaf 0xee19c31827) (leaf 0x120810))) (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x2023c476871)) (.fork (leaf 0x17a2744d81d) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x1be36c698cb)) (.fork (leaf 0xfe1ec2f83f) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xd212414809)) (.fork (leaf 0x15e2ac5388f) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c2344678c9)) (.fork (leaf 0x105175) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x2023fc778df)) (.fork (leaf 0x1622a453889) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1de39c718a7)) (.fork (leaf 0x13a2344280d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xb0d5a2b2)) (leaf 0x3d85f0b816e2c84b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3a06c0c918c31044048)) (.fork (leaf 0x1de1c43786b) (leaf 0xd4da2246))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x16a2b4548a5) (leaf 0x12be5049e)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x1c237c6e8d1)) (.fork (leaf 0x15226444887) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x19a31446885)) (.fork (leaf 0x1ea2d4598a5) (leaf 0x1816fb2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1b235c69897)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x54028)) (.fork (leaf 0x1622b4558a5) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b817) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc217428821) (leaf 0xbbd702de)) (leaf 0x1fe3045f8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 91] (by decide)),(up h 120 [118, 128, 56] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(bitC h 57 0 2 (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 0 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 119] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(up h 112 [111, 110, 104] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 90 [89, 82, 122] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 3 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x20230458841)) (.fork (leaf 0xde1a433863) (leaf 0xc4581300))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1b62744d81b) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1c23644c859)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0xf3de03be))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x5209404805)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1ea1f43c875) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16e29c51827) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19a2b44688b) (leaf 0x108609264))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x2023e4708d9)) (leaf 0x1ee2fc5b8a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce32463847)) (.fork (leaf 0xde1ac3184b) (leaf 0xd259d338))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1c62cc51883) (leaf 0x12964b494)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1fe3846f89f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762d459893) (leaf 0x17a6ed2a4))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b2354698c5)) (.fork (leaf 0x1f21e43a869) (leaf 0x1298a2))) (.fork (.fork (leaf 0xd216424845) (leaf 0x2023e4788c1)) (.fork (leaf 0x1d62ec568ab) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1da3ac718cb)) (.fork (leaf 0x16e2644b893) (leaf 0x1358ba))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xb9d6c2d6)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 96 [88, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 55] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(up h 108 [112, 76, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(prev h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 99 [100, 115, 35] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 111 [112, 127, 79] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(prev h 2 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1ca354668c5)) (.fork (leaf 0xd219c24829) (leaf 0x121812))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xe214424811) (leaf 0x16e25c1b817)) (.fork (leaf 0x1822c4578a9) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1e43b837) (leaf 0x12789e))) (.fork (.fork (leaf 0x107145) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x15229444829) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x760ac1180b) (leaf 0x1d239c648a9)) (.fork (leaf 0x15e2444780f) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xb3d60234)) (leaf 0x1f62ec5989b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1d63346588b)) (.fork (leaf 0x1de1c43782f) (leaf 0xd75a7248))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x2023e47a8d9)) (.fork (leaf 0x16a2b452885) (leaf 0x12de544a6)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x2023846c8d1)) (.fork (leaf 0x1922a448889) (leaf 0x103e00260))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f23846c8d7)) (.fork (leaf 0x1f61f43d83b) (leaf 0x12b826))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x64048)) (.fork (leaf 0x1da2b45582d) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1e23bc758cf)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xbe57523a)) (leaf 0x1fe3045f83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 5] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 1 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 11 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(prev h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [107, 112, 124] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 4 1 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fe2fc5d8b7)) (.fork (leaf 0x380400610bc1702c050) (leaf 0xbfd7823a))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1fe3c4778af)) (.fork (leaf 0x3605009912c25044018) (leaf 0x13783e)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x1b235c64899)) (.fork (leaf 0x10317b) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x73)) (.fork (leaf 0x1622b45282d) (leaf 0x153ea053e))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1da344668cb)) (.fork (leaf 0x10716f) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1f23d46c879)) (.fork (leaf 0x1ca2b452885) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x400708de1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x104e02262))) (.fork (.fork (leaf 0x104159) (leaf 0x1e23b4588ad)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x18c7112ae)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1ca33462885)) (.fork (leaf 0xe21a432829) (leaf 0xcd593242))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x124e42482)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1c23744e85d)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x1c628c31823)) (.fork (leaf 0x1622b454891) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1c234464891)) (.fork (leaf 0x1ee1fc3b867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d22c454829) (leaf 0x13e6754e8)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x12223c46889) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xb4d622c2)) (leaf 0x1762ac4d83b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 95 [93, 91, 127] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 4 4 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(up h 108 [107, 100, 76] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(prev h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(bitC h 54 0 3 (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 98 [102, 114, 66] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 110 [112, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 88 [86, 84, 72] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 104 [100, 112, 72] (by decide))⟩,⟨(up h 59 [63, 51, 123] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(prev h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 1 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x400608be1782e050040)) (.fork (leaf 0xd219c31827) (leaf 0xc6585308))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0x2023c4768e9)) (.fork (leaf 0x17626c4581b) (leaf 0x11ee3646a)))) (.fork (.fork (.fork (leaf 0x2402802002103c0700c010) (leaf 0x1f23644c859)) (.fork (leaf 0xfe1ec3b83f) (leaf 0xf4de2258))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x3a05406805)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1be3446788f)) (.fork (leaf 0xfa1d432855) (leaf 0x12689c))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1131a7) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x15a2744888d) (leaf 0x10960b264))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x2023fc788ef)) (leaf 0x1ee2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d2364648c5)) (.fork (leaf 0xf61ac3182b) (leaf 0x123816))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x16a2a4528a3) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x12e23c43883) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762dc598a3) (leaf 0x1538f6))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd214424809) (leaf 0x4004047f0fc1f03c070080)) (.fork (leaf 0x1d62b45582b) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1ae27c4c897) (leaf 0x11361f43c))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x11c888)) (leaf 0x1822f45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(prev h 6 3 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(prev h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 12, 8, 32, 80] (by decide)),(up h 108 [124, 76, 44] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(bitC h 18 1 3 (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 100 [98, 108, 116] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(low h 128 [127, 126, 124, 120, 112, 64] (by decide))⟩,⟨(up h 85 [86, 117, 21] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x2023045f8b1)) (.fork (leaf 0xea1a432863) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a26c4981b) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23646a899)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf25dd3b8))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1da2b45288d) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1da3746688d)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0x10ca17) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x15e2a453827) (leaf 0x13165b4b4)))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1d639c71863)) (.fork (leaf 0x13a23445885) (leaf 0x106e0640a))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x1c2364688c9)) (.fork (leaf 0x1ee2dc598a7) (leaf 0x2bb)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1151c5)) (.fork (leaf 0x1d21c434849) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1c62cc528a3) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1c237c6d85f)) (.fork (leaf 0x18a23444885) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc216428849)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x151872))))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1aa34c49853)) (.fork (leaf 0xf21dc3a869) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x1762bc568ab) (leaf 0x143856)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e23a454869)) (.fork (leaf 0x1a62cc4d893) (leaf 0x110619268))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0xb7d68236)) (leaf 0x1822f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(up h 50 [49, 52, 58] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 19] (by decide)),(prev h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 91 [89, 83, 123] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(bitC h 33 1 4 (by decide))⟩,⟨(up h 52 [56, 36, 116] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 42 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 116 [120, 84, 52] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 2 2 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1ca354648c5)) (.fork (leaf 0xf21c434867) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1e23a4688b1)) (.fork (leaf 0x1ba2744681d) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c6589b)) (.fork (leaf 0xfe1dc2f83f) (leaf 0xf6de625a))) (.fork (.fork (leaf 0xe21842884d) (leaf 0x13e23c0f80f)) (.fork (leaf 0x17e2bc5388f) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e2344668c9)) (.fork (leaf 0xfe1e43b837) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x2023fc5f87f)) (.fork (leaf 0x15229c44829) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1f23c4748e7)) (.fork (leaf 0x19a2b44e88d) (leaf 0x133836))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xb255d2b8)) (leaf 0x17a2ec598ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x1d633c668cb)) (.fork (leaf 0xe21bc3382f) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0x2023e47b8d9)) (.fork (leaf 0x15a2a452825) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1c237c6c8d1)) (.fork (leaf 0x19226444885) (leaf 0x1015fb260))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1be35c69897)) (.fork (leaf 0xfe1f43d83b) (leaf 0xecdd23a2))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x5b036)) (.fork (leaf 0x1622b45582d) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1e23b4728cd)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x115623444))) (.fork (.fork (leaf 0xc216428821) (leaf 0xbcd722e2)) (leaf 0x1822fc5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 52 [51, 56, 60] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 87 [83, 95, 71] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 84 [83, 68, 20] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 82 [84, 86, 18] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 112 [111, 108, 104] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 17 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 86 [85, 88, 22] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 16] (by decide)),(prev h 3 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe2fc5b8af)) (.fork (leaf 0x1c619431823) (leaf 0x11e80c))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1c23646a899)) (.fork (leaf 0x10a17b) (leaf 0xf15db256))) (.fork (.fork (leaf 0xba1342280d) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1da2c45688d) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1a23346288d)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12589a))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0x1f23a46c879)) (.fork (leaf 0x16e2a4538a3) (leaf 0x1306594b0)))) (.fork (.fork (.fork (leaf 0x1520a413825) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0x13623c4688b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x17e2dc59897) (leaf 0x2b3)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x388390660c818a30842044)) (.fork (leaf 0xf21c434849) (leaf 0xcf597242))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0x17e27c4b88f) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1151dd)) (.fork (leaf 0x14622c42883) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1822c454891) (leaf 0x1508f0))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x3a03c0688ce19832048050)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x1288a0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1a626c4b893) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xb6d662ca)) (leaf 0x3e85f0bc1762c84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 95 [91, 87, 127] (by decide))⟩,⟨(up h 49 [50, 17, 113] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 84] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨(up h 52 [56, 60, 36] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(bitC h 45 1 4 (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 1 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1aa334648c5)) (.fork (leaf 0xee19c31847) (leaf 0xc8589310))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x2023c4768b1)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x11fe3846e)))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xe214427849) (leaf 0x11e21c07807)) (.fork (leaf 0x1de2c45788f) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1c2344678cd)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x15229c52829) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x19a27446885) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xb0559232)) (leaf 0x3d85c0b71642984b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3a06c0d019231844048)) (.fork (leaf 0xe21bc3582f) (leaf 0xd45a1340))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x16a29451885) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c237c6e8d9)) (.fork (leaf 0x15222443885) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x15a29446885)) (.fork (leaf 0x17a2d459835) (leaf 0x1548f8))))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12a824))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x4e01c)) (.fork (leaf 0x1d62ec5582b) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16e2644b817) (leaf 0x114621440))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xbbd70238)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 84 [83, 82, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 0 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 10 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 112 [111, 110, 108] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(cycle h [66, 70, 82, 86] (by decide))⟩,⟨(up h 90 [89, 94, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 3 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x2023045e841)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0xc458123c))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1e23bc74871)) (.fork (leaf 0x1762744d81b) (leaf 0x11de34466)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1f23846c859)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10a20c02803)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xfa1e43a835) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1ce2a453827) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1d2394718a5)) (.fork (leaf 0x19a2744688b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x2023c4708d1)) (leaf 0x17e2dc53897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ae32463847)) (.fork (leaf 0xf61bc35863) (leaf 0xd259d244))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1c62cc558a3) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1c237c6785f)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x1528f4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x1f21e43b859) (leaf 0x129822))) (.fork (.fork (leaf 0xb214424845) (leaf 0x2023e4788e1)) (.fork (leaf 0x1762b45588b) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225c49887) (leaf 0x13583a))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xb956b2d4)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 96 [94, 128, 32] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 5 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(up h 120 [119, 116, 56] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 99 [100, 107, 35] (by decide))⟩,⟨(up h 53 [55, 49, 61] (by decide)),(inc h 9 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 111 [112, 103, 47] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 106 [105, 108, 110] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 44] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(prev h 2 5 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x19231442845)) (.fork (leaf 0xf21a433829) (leaf 0xcbd90240))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1e234458871)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1ba36c6689d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0xc214424811) (leaf 0x1a624c29813)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1c234466891)) (.fork (leaf 0xf21dc2b837) (leaf 0x12781e))) (.fork (.fork (leaf 0x103145) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1d22a452889) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12223c4380f) (leaf 0x10c611420))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x11a884)) (leaf 0x1762cc5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1b63346584b)) (.fork (leaf 0x1de1fc3886f) (leaf 0x124898))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ca2a452885) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x2023846e861)) (.fork (leaf 0x19226448889) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646b8c9)) (.fork (leaf 0xfa1ec2d83b) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc3)) (.fork (leaf 0x15a2ac4682d) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x11762726c))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x11d88a)) (leaf 0x1fe3045f89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 98 [100, 66, 34] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 7 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 71 [72, 67, 7] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1c619c32863) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x119e2c26e)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1c23646a8c9)) (.fork (leaf 0x10617b) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xba14426845) (leaf 0x7c078)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1546a1540))))) (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ba334658c5)) (.fork (leaf 0x1e21c434851) (leaf 0xd9dac248))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x2023e474879)) (.fork (leaf 0x1ca2d452885) (leaf 0x12fe584ae)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x400708de1b836050060)) (.fork (leaf 0x110189) (leaf 0x105603404))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x158880)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x1ca35462885)) (.fork (leaf 0xf21a432829) (leaf 0xce595242))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x17e27c4d88f) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x12e82c))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1822c456891) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x1e238468891)) (.fork (leaf 0xee19c2b837) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1f23a4728a9)) (.fork (leaf 0x16224447889) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xb5d642c6)) (leaf 0x3e85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 49 [50, 51, 113] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 30 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 60 0 2 (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(prev h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 56 [52, 40, 120] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩,⟨(bitC h 3 1 1 (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(up h 98 [106, 114, 66] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(up h 104 [112, 120, 72] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 1 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xde19c31847) (leaf 0xc758730c))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23b4748b1)) (.fork (leaf 0x17a2744d88d) (leaf 0x11f63746c)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1ec3785f) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x9a11406805)) (.fork (leaf 0x1622bc5588f) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1be33c6588f)) (.fork (leaf 0xfa1d42a835) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x110a1f)) (.fork (leaf 0x15229c52889) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x19a2b44888d) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x119802)) (leaf 0x1ee2dc4b837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a03405805) (leaf 0x19231444849)) (.fork (leaf 0xfe1c43786b) (leaf 0xd3da0246))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1fe37c4f85f)) (.fork (leaf 0x18e25c47887) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x1d638c35863)) (.fork (leaf 0x1762dc59833) (leaf 0x17e6f52a6))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xeadce252))) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x42004)) (.fork (leaf 0x1762ac5182b) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1ae2644b887) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xbb56f238)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 51 [49, 55, 35] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(prev h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(up h 103 [101, 111, 71] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 14] (by decide)),(up h 100 [98, 68, 36] (by decide))⟩,⟨(up h 55 [56, 53, 63] (by decide)),(inc h 10 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(up h 111 [127, 79, 47] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 3 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x2023045e8b1)) (.fork (leaf 0xea19431845) (leaf 0xc3d8023c))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1e23bc748d1)) (.fork (leaf 0x1b62744d88b) (leaf 0x11d633270)))) (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0x1c236464899)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1201c02803)) (.fork (leaf 0x1da2f45682d) (leaf 0x15aeae55a))))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xfa1e43a865) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1d638c51863)) (.fork (leaf 0x19a23445885) (leaf 0x10760740c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e2cc4b837) (leaf 0x2bf)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x19e32463847)) (.fork (leaf 0xf21a424829) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1c62cc538a3) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1c237c6b85f)) (.fork (leaf 0x3105209411822042804) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf21a42c849)) (.fork (leaf 0x16e2d459893) (leaf 0x1776e72a2))))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ae34c49853)) (.fork (leaf 0x1f21e43b875) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc788c1)) (.fork (leaf 0x15a2ac5188b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1f23a464869)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11161b268))) (.fork (.fork (leaf 0x10915f) (leaf 0xb85692d0)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(up h 50 [49, 58, 34] (by decide)),(inc h 5 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 31 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(prev h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 99 [100, 103, 35] (by decide))⟩,⟨(up h 52 [60, 36, 20] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 111 [112, 107, 47] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 85 [86, 81, 69] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(prev h 2 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1aa32462845)) (.fork (leaf 0xe21a433829) (leaf 0xcad8e240))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1e23a458871)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1fe1fc3785f) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc33857) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1622a452889) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x1e23a4738a9)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x10be10266))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xb355f2bc)) (leaf 0x17e2ec5589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1c43784f) (leaf 0xd65a5348))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x1f23dc74879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1c237c6c861)) (.fork (leaf 0x1922a444885) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1ea2f45a835) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ae34c63897)) (.fork (leaf 0xfa1ec3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x60040)) (.fork (leaf 0x15a2ac5282d) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1e23b4668ad)) (.fork (leaf 0x114197) (leaf 0x11662526c))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0xbdd742e6)) (leaf 0x1822fc5b83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 98 [100, 106, 34] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 120 [116, 88, 56] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 116 [115, 120, 84] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 55 [56, 63, 39] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 112 [111, 108, 48] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [94, 122, 26] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 3 7 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1fe2fc5b83f)) (.fork (leaf 0x1c619c31823) (leaf 0xc1d7c23c))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x114a27)) (.fork (leaf 0x13a26c4988b) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1f23646a8c9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1da2f4568a5) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1da374668c5)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0x10613f) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x16e2bc548a7) (leaf 0x130e5a4b2)))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x1d639471863)) (.fork (leaf 0x15626c4788b) (leaf 0x106605408))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x2023fc608bf)) (.fork (leaf 0x17e2dc59837) (leaf 0x2b7)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x10f1c5)) (.fork (leaf 0x1d21e438869) (leaf 0x122894))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1141f5)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x1fe3846f8db)) (.fork (leaf 0x11a22442883) (leaf 0xfadee3da))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xa213424845)) (.fork (leaf 0x1e22c454891) (leaf 0x173ee02a0))))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1ae35469853)) (.fork (leaf 0x106a0b) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1f23c474869)) (.fork (leaf 0x1a62cc4b893) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11b886)) (leaf 0x2f85e0bb1642a84d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 95 [91, 127, 31] (by decide))⟩,⟨(up h 49 [51, 17, 113] (by decide)),(inc h 5 1 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(bitC h 33 1 1 (by decide))⟩,⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(bitC h 57 1 3 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 66 [65, 68, 70] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 88 [84, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x19a32462885)) (.fork (leaf 0xce18c23827) (leaf 0x120890))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23b468871)) (.fork (leaf 0x1ba2744d81d) (leaf 0x120e3a272)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1f637c6d8d3)) (.fork (leaf 0xfe1dc3785f) (leaf 0x12d82a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11e22c0780b)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1e2384688cf)) (.fork (leaf 0xfe1e43b867) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0xca12422805) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d22c4548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ee39c718a7)) (.fork (leaf 0x19a2b446885) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xb155b2b4)) (leaf 0x3d85f0b816e2c853036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfe1c437867) (leaf 0xd4da2342))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1f23dc7a879)) (.fork (leaf 0x15a2a452885) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x2023846f8dd)) (.fork (leaf 0x13224444885) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x1b23244c889)) (.fork (leaf 0x16a2cc52835) (leaf 0x181efc2a8))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1f43d86b) (leaf 0xec5d1254))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x5602c)) (.fork (leaf 0x1622b45588d) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x1e23b4758ad)) (.fork (leaf 0x16e27c4b817) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0xbc571238)) (leaf 0x1822fc5d83f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 98 [100, 102, 66] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 32 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 104 [103, 112, 120] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 0 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 55 [56, 51, 63] (by decide)),(prev h 10 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 90 [89, 82, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 17 2 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 3 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x400608bc1702c050040)) (.fork (leaf 0xee1a433863) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1e23bc68871)) (.fork (leaf 0x17627c4d81b) (leaf 0x11e635468)))) (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0x1f236464899)) (.fork (leaf 0xfe1ec3b86f) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x9211404805)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf21d432835) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1ce2dc53827) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1da394718c5)) (.fork (leaf 0x13a24446885) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x2023fc708df)) (leaf 0x1ee2fc5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x19231c43847)) (.fork (leaf 0xde1ac3182b) (leaf 0xd2d9e244))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1fe3846f85f)) (.fork (leaf 0x12e23c44887) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1b634c2d853)) (.fork (leaf 0x1762d459833) (leaf 0x17aeee2a4))))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1f21e43a859) (leaf 0xe8dca252))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023e4708c1)) (.fork (leaf 0x1762b45582b) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x1da3ac718ab)) (.fork (leaf 0x13225c49817) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xba56d2d8)) (leaf 0x1822f45a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 120 [119, 104, 56] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 99 [100, 67, 35] (by decide))⟩,⟨(up h 53 [55, 49, 21] (by decide)),(inc h 9 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 16 2 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(prev h 2 7 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1aa33462885)) (.fork (leaf 0xf21c434865) (leaf 0x121892))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x124641274)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1c23746a89d)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e2304588af) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1e234466851)) (.fork (leaf 0xfe1dc33857) (leaf 0xe1dbc24e))) (.fork (.fork (leaf 0x10c145) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1d22c454889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x1f23c4748e5)) (.fork (leaf 0x19e2444780f) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xb4561234)) (leaf 0x1762cc4d83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1d63346584b)) (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xd7da8248))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x2023e47a879)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x2023846c861)) (.fork (leaf 0x1922a44c889) (leaf 0x131832))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x17a2ec568ab)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x6604c)) (.fork (leaf 0x1622b45288d) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x11862926c))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xbed7623a)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 98 [102, 106, 66] (by decide))⟩,⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 33 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 14 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 71 [72, 103, 7] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 4 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbe133802f993a00be017826c84cf0954133c267051500be133802f805e31ca12acc4f04ab095462a426784aa099e1338c58851731c4145cc791905095612a828b84ae311212ac2550517080c61a425584a6095612a8c2484a70a14129c25318250a166058285981a0206040828595d616d2040c081050b2b9c2d8401f84fe007e00f8ce884ff336c13fc21f19b9007e00f827f9996336200fc27d003f007c664427d997609f61088cbc803f007c13ec26704fb00bc13eccb704fb32e413ecca104fb328c13ecc4f04fb315c13ecc7304fb09b413ecc9b04df3224137cb3f191509b663c8c84805f099c017c02f18b9099e133826d84ae311a133c26704db080c61b426784aa099e1338c26803f094c00f425584a6095612a8c1484a7094c136c1ff1801094e129826d821609b6127826d97d609b65f6826d97c209b65f1826d97a609b65df826d977209b65908bba803f007c136c25504db099c136c02f04db095c136c20304db327c136cc7904db3214136cc1504db309c136cc3704db311c136cc5d04db31cc136cc4f18ad00be017826d84ae3122017c02f04db080c61c402f84ce00be0178c2884cf0954133c26d1831095612a826783fe300a12ac25304ab099c5f842538216094e12a8bd482172f34085c1fd179d007e00f810b98f2321a00fc01f021709b4085c02f0217095c085c203021707fc085cc75021731dc085cc650217042c129cc0304a73064129cc2904a730e4129cc4904a7313c62d410b84ce042e12a810b97de042e5f8810b97c6042e5ea810b82162f3a00fc253003f095c00fc203003f00bc00fc26d003f07fc00fc267003f095400fc24f003f317c00fcc61003f313400fcc49003f30e400fcc29003f305c00fcc19003f302c00fcc03003f2fbc00fcbf1003f2f8400fcbd7003f007c137cbb9177d09b60ff826d84de30120ffcbf903ff07fc5fd425384ae094e1298c4a84af30f412bc003187d094e101825384a630ea101cc2d0407080c6174253805e094e1298c2a805f09fc017c26f005f306c017cc1d005f302c017cc05005f2fe4017c02f17f5094e129825784fe307a129c25704a7094c604425784da095e12b8bf684db09f4136c26d17bd09f6142827d84fa2f2a142cf97050b3e545db427f84a609fe1378c0684a7095c129c25317e9095e136825784ae2f72136c27d04db09b45e4427d9f2a09f67c98bb484df094c137c26717e5094e12b825384a62f6a12bc26d04af095c5e3426d9f2609b67c88bb284cf094c133c25517b1094e12b825384a62f1212bcf9104af3e3c5d8425584a609561278bc284a73e3c129cf8d175d093e7c6824f9f162eb2124c2491ead09367aa824996063d4a005c00b1c71091e0058e368483002c71a4233801638ca117c00b1c6108b6717800b95f238b2004c00900172d9c00542278012089e5b2800a800f0024003cb6300150016002800796be001a112c005044b2d740034223800a088e5ad8006843f002410fcb430015000e00280039676001a000c00100072cdc00142138002084e59a800284230004108cb330005080e00082039662000a0ffc00103ff2cbc00141fd800207f6595800283f72c140fdcafb162907e658181f995f22c4a0fbcafb03ef2c1458841f395f207ce5818b0e83bf279c00541dd93c6002a0edc9df001507664ee800a83af26bc00541d59356002a0e8c9a90015073e4d3800a839b268400541cb933a002a0e4c9990015071e00581c7932600220e2c00b038b264400441b9801606e64c78008836f002c0dbc98d001106be49a8006835b24cc00341ab9262001a0d3c92f000d06964958006834724a400341a1924a001a0ccc8f9000d064647b8006831f23cc003418b91da001a0c3c8eb000d0606474800682fb2394003416391c6001a0b0c8e1000d04e646f8006826f236c0034135800e04d646c80048267001c099c8d7000904c6003813191aa0012097c007025f234c002412d800e04b646880048257001c095c8cf000904a632d800a824f196400541258caa002a091c5d5000d04862e980068233174400341138b9e001a087c5cd000d04362e580068217157c001410988c60022083c4610011041622f80088207117400440f588b60022079c42f001103c6216800881df10a400440eb884a0022074c4230011039620f80088197107400440c588320022059c415001102c62098008815f0024057c411001502b600480ad881e002a055c0090157103400540a9801202a6205800a814f0024053c4090015029600480a5880e002a051c393000902861c88004813f0e3c002409d870a001204dc36b000902661b38004812f0d94002409586c60012049c361000902461af8004811f0d74002408d86b60012045c359000902261aa8004810f0d2c0024085800a02161a3800680ff001403fc345000d01ee191800080f30c7c00040778632000203ac1db000101ce0ec800080df0754000406d82720022035c137001101a609a800880cb04cc004406382620022030c12f0011017e094800880bb043c000405b8206000202cc0b10009015e057800480ab02ac002404b81520012022c0a7000900fe0508004807b0274000403b8136000201cc099000100de04b8000806b0194000403380c60002017c0610001009602f80008047016c000401180720002006c0350001) (ReplayFast.packedGroup 6 0x15362bf854d923e17ea27fc4fd09ff13fc58444fd954213f627e8af48a972c1c2a5c9cd0a970e3454a4549897a15262598543952a2c1a25ec38d097b12f458340ff81fe2baa2a0c60515d114ee579853b847614ee3af853b83ea2bd229cca8d160d08ee11d8af28a6b1fd429ac7ed0a6b2bcc29acaf50a6b07d411d453189ca2c1a291c66d15d901165798045808a148e01f823a8a4319b438c451384ba2bd20afcaed02bf056c0afc15f0a272b9c286c5710d8d142e3a488288a132c24284cad30a13295c284c7f5159512761d4851086a312741a8c351160d140657f8501865e13de153830c89eb2c1c27ac9cb151903de07b8aea89d7064c275c14d00bd138633584e18eb61e1a174c2e915f9135657584d58c7a13565b9864089a727fc269c9fb03f5134624d84d1893a1dea11cc23915e5132e50384cb941207ea264c39b099313ec28a44c784d20a7a1c9c68b0725131657b84c595c2130e3a4881e897f126c28c419595da0656226819489771d0414b44b795ce12de2d584b1905e155a256cba1095b2754256c9d9095b2bf4255c33109110d86579836195ea0d863a9836186c212ae36e87cc8943052425044a9832a2bb2250c14f0ef5127e2168490891f27dc247c7490e310d86579836186c21eba059caed01670654059c0b3091f10dc0fc44878416121e522877a890b0e6c2184237846e2bca241cb0709072b3c1504481938e12064dd84818d7e12060fd84818e3212060ed872288ff2b9c23fcb27005700ac573446b88d63b5a234c4691e4d11ee2358ed888e711ac76d447188d23ca2236caeb08db24e4236c6190c7511ae769846b844a3b52234cf2308d3089c792446589f6145a231c1f708c71d5c3c243eb8dba0faa230caf708c32b44230cb0908c309c414f445f84e2117e579845f84e2117e134845f84f2117e57a845f8ea61eb220bc4171dd5117620b8eec88b7105c77743c79df60f1e1e38efc88b33d0422cc47b1e8511562448455891a1156058842c888b0e841ab4439841e2bc2219c39708672b4c219cb09086313c428a442f95ee10be568842f961210be134829e8837001c20d442d88de10b623381f888571f2c57a423f847e2bca1d8c94707630ec457f44298e3210a6391842983b60faa178c2f115f9104e58484138a7a104e209842988de07e20cbc19715d9038630d80e181c22bd2213c81f15ed10963a082bc88472914288442195a61086584841f89e6145220ec33307fd106638c84198e4610660ed841993f207ea176c2ed15f9022e584808b81161066047854083071a640c1c18315e5105e7738417800a3ba220ac2710545104e29e841381ea1502208c4590823274c576440f95262c1a206c681081b082c3bd440b9276102e4a281f688132bb4204c141081305ac15e44078332101e2f48407831e101e579840784e20fbe5648b0887d71b540fd43e392320f621edca9107b72e9454643d9923e0f6649183d995fa0f5e19c83fa87ab01c41eac06716150f4e24c8510834f2c240d3cac5034f069c565405f95da017e0c9805f832a017e02f83d181de07e21e7c90f079f24040fb43c987fa0f261fd83c9812e0f2604e81f2875b112c1d643c3820a12421dec94f03ed0ee64fd83b9940e0eb619c848a874f2bcc1d3c755074f1a743d7439f95e60e7e489839f920a0e560fb83958eae0e562ee87ac86c30d841c9c69703f50e464dd8391938e07ea1c7c263071f0a0416d438d94c20e3652c838d95e60e362628b08871713cc28b4389889a0e26227838995da0e1e2bf86c6870b0ea41c2c3a5070b2bac1c2c5b315fd0dce33f83738cce07ea1b6c67106db19840fd436b89ea0dae5508b08836306a40d8c1b103f10da62a18b0886cf089c0fc4365842a2bc2029cae900a7014c2fd43638a822c221b0caf306c31a2c1b0c7550f5d0d7e578835f8cea1dea1aec81f15ed0d6e08e8359903e2bda1aacadd06ab2bdc08e4353960e0d4e549835397422a42179c2f315f90d46522835189522bc21a7c29f15ed0d367c48f9880030004759434b80023ac21a4c0011d5d0d1e0008eac84db09b46b7434584da35b21a1c26d1ad50cfe1368d68867b09b46b3433b84da359200fc01f19f509fe13f8ce6866f09fc672433584fe338a195c27f19c10c9613f8cde84fb09f4663432384fa3312190c27d19850c7e13e8cc0863b09f465f402f805e32d218dc02f1965099e1338c988633099c64b425584aa31ba18bc25518d90c4e6278c52861f313c628425784ae310a185c2571881080e1018c32860f080c618425384a6308a142c28518210c161428c0e83ff07fc5ff430383fe2ff2085c10b17a50bee0858bd0849f093c5e042f7849e2efa17acf8b17550bbe5828a4a85cf2bec42642e396061402170cb0309950b7e58184c885732be415c421984322bc216dc82515ed0b662b882d98b0200c60188ae685af1d4c16bc2d505af12cc57942d58ea60b563af823d847a2bca169caf105a71f94167c66d0ef50b2619c8488858b2bc4162c271058b09a4162caf3058b2bd4162c753058b1f6c3c042c195d20b062bf85fa857f098c11e42bd833a2bb2155c0bd055717ec152c57315cd0a8658382a194ae2a3a149c3fb0527022c1ff429195fa0a461538291865e0ba2145c46d051711d40fc40019d5200060008eaa84db3584136c2131ac5)) (q (ReplayFast.packedGroup 6 0x2ba2394cb070e532904394c9bf0a8513fe44a8afe86d713fc1b5c36b15e9171e11188e6871b0e342e3464f8c6e193e2a7864f826e193e0d2864e8e4f2bb4393c44d03251c961d2872586660fea38bc6dd0e2f27c4392410b82162f9a387cd711ae51c2e6b88d748e0f35c46bb47059b9a374237ccdcd1ba51bd66e68dce8ddf37d46fc46eb9bea37ea374cdf51bed183e3078e088dcf183c70546e58c1e381a306c60d1d99182e3058ef48c13182478f46078c0e3cba2fec5fd1e6d16e62dc8f5c8b7716ec7b245f78bee3dd2371cd711af11b866b88d7a8db737346ea46d99b9a375a36bcdcd1bb11b466fa8dfc8d8737d46ff46b99bea380235bc60f1c191ad63078e0e8d57183476746a58c1a3b42351c60b1ded1a863058ef88d37182479046978c0e3cc234ac5fd1e711a4e6b88d7c8d23183c708468d8bee3dda017c02f19f11a262dc8f5e8d0f16ec7b3401f803e344a33cc74909110e1e1c38aec8cef1b8c33bc6d903f512d609f84b582a607e21c6c4b5071b0e34583466b89e61462332cb070ccb246454946639072198e4fa89a284bb036412e466186a2198624d8a8c8cbf2bc432fc0c106c9139e2738b068cbb245c574465b92422ba232cca570a8516465758591810216462d785908caf0544573465585ee153a329c57115cd194652b8b08857f0afc579464f824207da326caed0c9b064c326c15300bd192e131829e8c932734324c9d9091109ae131826b84d61926584864995e6192652b8ac8824b04940fd43d7823a0f5a0eec1dd03f5191e584864789e62bd2292caf10a4b1d5c3c044bd897a14962928acc8c8b0434322c1130855190633786418b521c6231cc0b903e518d63a987848c671844319c61903ed18c63a987868c5b07a4316c143042d18ae31b8629810218a62d486298b6614062808ae684e709cc314c80f15e5189e583862788ae138a30bc78515e118162b886058aea181657686058292064a2ffc5ff15d10c6e36a872085ef2ba417bc5fb05ef181417bc90505ef244c17b4285939a0a16142831b83262bb217bc10d03ed09fe06e81f284fb161c584424f98f2320200fc01f005f09fc017c02f049f332c66b410b8216093e127827d85ea09f65d4827d974e09f617b827d977209f658d8bba805f09f4017c02f06370c6418dcc8b0637322418dc31b0c2f328430bcb3f1945183e307861795ea185e30b862795ee189e702862784d6380a307c60f0c4f2c24313ce050c4f202470146179c0a185e2b18e028c1f3814307c2791c051836764860d84463b2a305c60b0c1b2bac306cef10c1b0ecc779460b9de6182e1d88ef08c133c6c304c0071e39181e7968607889e3caa2fecf330bfb002479a45f78bee17f657a85fd9ee617f61b58f708bef3dcc2fbc4ff1ee116ee7b085bb9ec616ee2dd85c7897a2c222ddc5bb0b8f171c583421583c208522fac1f90beb10b42fac437091517ce21683688be30d4428845ef8aee17be33a86c68bcf02840f9401180222c2a2f1c17b0bc705cc58545db9c76176e4188e3c8bb339342ecce4f0bb3217c2ecc857161906760ce85d98326173e2218176897712ec2e745d58cda1b1a2e9ca5f081d174652b840e8b9f1d0457b452382ee12a21c4c523071117363d68af28b97165c574429b85362bda290c7410a4116f657a85bd8fce16f22e4c00503ed07d63ac81f583ea2bca2e3cf610b8f12d47b145c58cda1e122e1c78515e117067c08f828b7f12cc27445bd8ea610aa250c1490943128457845bb9ec216ee1c68f628b733d642dcc3511eb5097e12f8af480b301640f9417f8bfe2ba20b4c16d02d305a4585416f82de05fe0bf81f8841f2bc4107c20f0b7308642dcc4a70b7307940f9441188222c222dbcc630b6f17ac63240cb891a032e065848886af030c1ab445399fa114e34c8cfe889f113c229c4530b6f2c1c2dbc9d715f916d657f85b5913216d65c8889687470e641d1c3a303e5155e2ab8ae68b6309a42d8c2630b6309ac2d8cb090b632bcc208ca570b590bce17582f3963e0bca142c9cf050b104458341ff83fe0a122d6cacb1611169e1bd83fa8b4738ec2d1c8451c790b0e72682c39c9e0b0e16185a3859a2c2a2d0c1e104310ff61b783fc8b3f0ffc2cfc3fb0b3f0dd42c3459d875214522ccc0b90b3303042c345978bba165e2f481f68b2b2b345844593958e2c222c8c0f70b2302f457345658bfa2ba22b1c5650ac5163e246858f8912163e07a858f819607e22c6caff0b1b0c442c6cb270629162e3f6858b8fea162e57a858b83c22bca2c4c0c30b1302ec2c3c3b50b0f0eec0f945858f5e2bca10bc21715e115f633a877a8adf0d442b7c4dd07b50e26225838987122bf206cc0d301b303640f9456b960e15ae48c856b871a2a4a0bbc1770ad705ac0fc456990462bda2b3caf10acf078410b4565850215963f78af4850f17ec143c053050f160c57e427984f20a1e143856595ee158e3fb8af28ac32c1c2b0cacf0ac3295454b455f9206157e48881f689cb2484272c91f09c90c3657b830d823a0a5a070c0df01c303840f941f18ffa07c63fa81f195e607c60b581f183e208fa0bacaff02eb0c340bac025062905c60b8817582ea2c2a2adc7d30ab71fb441144bd897a156e5328af28ab327bc0fd4553861a2bfa167c2cf15e106160c281f88a9f1904575454d95d2) (ReplayFast.packedGroup 6 0xcae281832b88f60cae12a832a87b32704331431f92320f6212ac255063d080e3258af68217042c101431782160c5a127c10b049d1b6e08587a08d13042c370468782161b6a116c10b045908be085822e864b042c192460f82161a222fec10b0d0d16ee085860e860b042c18245b9821617f2282c10b0b75140e08585b888f7042c23d432b82160caa18fc10b063d0956085825483ff042c0ff44cf941e2142266c4cf09990aee282850284cf141415d424f849e099a3d0c24f192507fe12781fe862f0c5c3d042038406323a0ffc1ff19291e861018c9484ab080c12a468d8d1a3df2124cf4904911e6e7a382488deb3d2437a47079e8e1bd2234c4691e7d1bbe3778f3e88b7116c38346eb8dd61c1a3ccc45b1e09000674980008dd33a4c37447979d221ba23c8ce651cf51e3e7318e7a8db3399473e400b8016392a352c6d91c950d0e35283428d471a8c1a146b98d4a1ae2387c6a30d711c2e6ca8dae8c1b36546d8426d9a8a09b2239cd450c19007e00f8d2c8647007c695431986320c8a133c26708e507fe0ff8c7e8407080c63f46f99efe3e0a17acbbb05e911ae5dd846a88bb117479e4417882e1be2383c4171e0d1c1620b8f00868b0d1477f46f9868a3c0a101c20318d1093e101824e83ff080c0ff468d9ede1a322fbcf6d0bed09267a882488deb3d3c124424d9e9a0932234cf1508d11bbe789846888b73b0422d46eb9d7e116a000cea700011ba6752800086973a8c1a546e79d420d2a1a4ce9f06911b9674e8348868f3a6c1a346e39d320d1a370c6e11cd91b6e36d8e548dc31b6c728422d845a390a36dc22d1c7d002e715800a8db338a400542479c4e091a36bce25048d090671182408da3388412042339c3e08ca361ce1d046508be361822e84a73864117422d84a608b2361c2531c350d0e6f983428d7337c41a1433f9bde0cfa35bcded067d0cf66f5833c8d6b37a419e433b9bce0cea355cde506750c963558324863b3784192425384a60c72355c2531bc51a966e586d68d47372436b46a19b8e1b6234dcdc50db11a5e6e186da8d2b370436d46939b7e1be2348cdbd0df11a263448704862736e4382425384a60c4a344cdbb04a7094c6ce46879b42094e1298d828c1f094c6c3426d9aba09b2306cd5f04d90c3e6ad830e8c173564187430b9aae0c2a304cd5506150c1e6a983068c0f354418343058c0e0c12181cd4d0609094e12983028c0f353c129c2531a6517f669b825384a634622ddcd1d04a7094c68045b99a0a094e1298cee88f7094c679433799aa0cda19accd306690cae23d832a85f7333c195425384a60bea23dc25319a10c8e658832288e732bc1914321995a0c82238ccab06410c7e238831e84af329c18f425384a6095a238cca904a7094c646425584a63242127c255049d0c5e18b824e84a731f4129c25318cd07fe1298c6a8217042c0ff434d9f0e0d3217acba705e911ae5d482f484930924343424d849a16ea124c2490d11093612685b888d311a434a445d88ba17f2234c4690d2d117622e860688d311ac238445d88ba11a2235cf190d35117678b860888b7116c3504417882e1a8a1a2c3450c15116e239845a882f11ac22e4345868a105a239c4731dc911ae2358ee2868b0d1477044738c1e11ca235c60d08f50d161a2846a8c1f3b1c352460d9d8a1aaa1a2cec30c1908b670b822c86871ae4348433f8d861ad219ec6d10d6d0cee37586e6864b1bbc307431d8dca0c766ef86e8862736dc37a426d84da1a4a187c3450dc10c2e1a186e2860f0cfc3834305867a1c2a181c70f0607352c19d42fb999a0c9212bcca50639080e101831284a7094c18742038406095a129c2fb0615080e129820285f70c1c17dcc2105f70c1417dcbe506050bd617d82f585ea2ef21bec37d0cb7196c57e46bb9f0a1aee7c3834c88c7118c57846638d06198a275c4eb15d90a1e1438ae8816702cc15e44818d7612021abc22306ad16462d98590842b0854578426b84d209aa0afc14902bd156e2ad8af68adf113c2b7457d8afa2bc22b4c11d0ad114d62b1853489fb0a5c57b44e3898e2bda230cadf08c111161118444885f2b7c21744bd89c62c1a23fc4fd097907f623f8030816b000c05a404183fa0102130c26115e9096e12d8af48277087c09d4235846a2bca29ec53d16111e263e78af48f0b208c57b4783904e2bda3bfc82115ed1df63e38af48ef31f2457a42eb85d62bf23bac4e3160d1dc65618b088c7b18f4575402d805a2b9a014c02915cd066e0cd8aec8327064c576476f8f522bca3b4ca8f160d1d9e54b8b068ec31f3457a47598efe2bc23abc7b115e51d563d78af28ea31eac579474f8f022bc216fc38d05bd175e00185d6842321b457e41118422044229fc53f1611096612c8af48a8b151458442e1871a0b823a5c86f15f91d0e00389a285330a6457b429f853e2bda366c6cd15d913a62748b0687b70f6c583473f95222c1a39ec29715ed0a7614e8af68d931b2457646cf8d9e2bb2363c6c715d91b2e3658aec8c7718ec57546378c6e2baa31fc63f15d515762ae8ae681f703ec57547398bf62ba2301c60315d11cde3be8af08e6b1dec57840fd81fa2baa188c31115fd0c5618a8afe81f303e457546018c022ba2013c02715cd1cce4358afc8e6321a457e472f83ce1cbe3b38af28e5b0ccc244472b8aea))) (q (q (ReplayFast.packedGroup 6 0x111c44a48a7828e0862452caeb114b16a431b48a390861d0a450c331091112ae22584aa913f3d0c44fc8211e811e6673087999cee1e6674687998dce1e6637487999d7a1e663cc889f8f2e227e377889f9c8a227e787889f8d86227e382889f8d56227e75d889f8d22227e372889f9b46227e744889f9b12227e739889f8c0e227e72d889f9a72227e727889f9c9a227e42e85ce913b3adc44ec3411d692086410828a9137393c44dcb511c99226671d8899856e38f214ec271053921ae131829c8c37322c30dc61b19110f3635583cd9a720f3634883cd90d6368a1e5cefb07973bf41e5c3cd07970f2c0f948979d02225e5ac8e7e860338ec180c83b1c790bb617582ed969e0bb217cce8105f339fc17cc30105f30be45854895887607e20eac59303ab07541f742c79c9e0b1e1638e4c9127036407d488f9cae39ba445c0f711172cfc080488983d60d9243ec0810c6d0bfe74082ff85fe39fa30ec61d10f9221652b85428f7b0c743dece750f7b3a3c3dec6e70f7b0c943dece710f7b3a2c3de487d81c221f6309887d844a07da0aac15510fb054443ec87d0e311f063e0871a87b3001c1ec488388a212aa440c67711032bd4440c1e104bd21f62d48ae690f70e4c43dca5d0ea91a7e529876684e709cc584469d8d3e1a7243cc44f03350bf674082fd85fa39fa43bc095047521d60898875831607da1dec3bd03ed21ce67f887382de33f2438cefb10e33bf4438c3b710e30efc0f9469d8d3a07ea1dec3bd10e329541f741e783ce21c60f0842a90df2bac437c6330a9d21b630e886d8c2607da435c6071b1121a63b7886982261d52433c7070d19219671d8865855238f20d9cd31036706cc697486393aa1f22430caf310c3297c430c18f0edd217e3f6885f8b16217e57a885f850208f20e5c1cb0a7121662b888598afe2166573885990b22bf2179c2f315f9216657f88598662194a42bcaeb10af16a431b45b58b021ce20d6caff035b24ec0d6c5b3035b190c0d6c1ad0b69215657e88558b5221562d9885595ce215657f8853809a0a423f5c9cd0fd514f6584853d84f214f229ac53b0a6b14d4428c2791611173e69885cf8cee34ba23fc0eb08ff11fc2e7c82103f1148e57e852386620ba2212cb1d084b055c291409b8e82026e212809b8b9e064a01fcaf1007f2bcc01fc4fb007f078401fc567007f086401fc4a5007f129c01fc177007f08fc01fc23d007f00fc04dc09b03e5213e027884f8ae212a2426c2bd109b067c426c54d1097114457e4849809e212609f884982a221260a9884995ce21260bb88498ae202ca423caeb108f1f5c423c6330a9d210657588418fae210631984d4907f114441fc339091120f65f0883d809e2f8a0facd7f03eb07d46c048398672032a41acf43106b0a2c7a047fb9d021fee73f87fb902e1fee43a8b0c8fd7113c3f5c9cb0fd7064c3f5c05315f9191e3f586478ff6191a0bcccff02f305e467e414f8292053e0a78734904f15cc39c43bd92aa0ef2412c601018f0334063c0c703e506161a885108307060c0c2482386a21442410c21f0995207e07581f88fff0ce43ff481b93aa206e3e486488ca72bfc329c08309ed02f605e86538ca61ce206dcc8b01b7036c64448179d02205e4408e7e8597393c165c2cb1c9913de27b8afe8a132c24284cb070a132b74284ca570a13142440bca190a85204e33488138d06134a0b9c17305c520464e58482846f05dc11b480794ae17323ffc3410fff0ccc3ffc7ff15fd20162cb880594be1732401c9f110071b7438e4801843220060cd880180c60f423ffcafd0fff15cc3ffc82f0e611fe64dc87f88ffb078c10c47f9938a07ea3fbca410fef27143f9c82d0e851f3e3e78b068fe31ee457947ef9df61fbe2248efc8fd33d0c3f4c4cb1e8112c62588ae6839f14e40e7c1cf081d178e0fd85e389a6178a3e8cb070fa3247c27a47c986722bf22f1ca530b5912c62b984b0891f16bc247444992ca1f2221ec09b047d106e224841b887a07e21eacf4307ab28147a042bb856a106a157c401055f2d4c1ff428d922607da0bdc2af083505ce15d828c82d305a40b9c5e303f101c6038817382d205ce0fc817382f605ce0b983d48f9f294c3e7c9b90ed11f364dc87cb94ba1cfa3d6caf50f5b0dac3d6c7b90f591f264b181f68f8f03d424847bf9d021efe43d8e7e8f2f39843cbce5d0f2f1e5c3df47c586721f1622884888f7f39dc3dfce730f7f3a343dfce890f7f1b9c3dec6e50f7b3af43decebb0f7b1e643dec7050f7b3c3c37747b98fce1ee63fa86468f4b1e9457647b78f2a0d4a3d9c4ef0f6713e43d8cb090f631fb457a47af8ff21ebe3f486468f5b1d4c3b047ab80c21eae0fc87ab886e1eae07784908f530ce42d347a582ee066a3d0c04d15cd1cae1528afc809f013c395c72b15cd02de05b87a1817e07ca370c45103251a4e1bf869392362c1a344cae90d1315fc2b245a58b4a2c32117c22f1d0d1a1e7358e868cc739ac74143259c82394a18ece411cb108ce192823284a70c74129464b9b3e1a4a189cd9f06250c161828d8486070c0c6c2447b88f634d2307cd1b1a6917f623d8d3a8b77346c69d45b999e2340a17dccf11a11095612a82fa84af095c17d422f8d1208b6343822d845a08be1178325864a141630785058bfa14162dd8305860a140e2dc847b8a0a) (ReplayFast.packedGroup 6 0x12b657584ad836a12b613484ad95ea12b600884ad95da12b625685d795fe175e4a085d78b6609d2236caf108db126c10b432795be0c9e57b832786120c9e568832796120c9e0da832784e20c9e579832784d20c9e008832790620c9e538832794be0c9e3c98327864e11b6386846d8e2a1b32193caf5064f1d94193caeb064f11b4193c1f7064f24fc13a430995be0c2657b830995a20c26584830990620c26575830986c20c26578830986120c9e0da832784e20c9e579832784d20c9e57a832784e60c9e008832795da0c9e5ce83278d160c9e573832782b60c9e0e98327968e0c9e3b0832786d60c9e46883278a2a0c9e25f832787620c9e19385d794e2175e13a85d78e1a175e38a85d78d9a175e3d18600864f0d44193c3270baf1cfc2ebc5b30bad1a2e008868b95da1a2e5ce803c8cc710b445e436195be0d8657b836195a20d865848361836a0d86138836184d20d8657a836184e60d86008836195da0d86418836195d60d863ed836195ea0d8657983618ea60d8633683618f0e0d861a8836194d20d86520836191a20d82193c351064f126c193c3270cc71cfc2ebc4ad15fd118633a878686132b7c184caf706132b44184cb09061306d4184c26906132bd4184c01106132bb4184c83106132e74184442f93f21d0a193caf3064f1d54193c73f064f1abc193c68b064f1aa4193c71707210c26040830995d60c2601e830995ce0c26041830995fe0c264a0827595d609d631f827596ee18da0dacadf053d00f601e8ae882332bd408cc77902332e243be403d8ae21ce2008c011007b10bc57a401195be004614f801186120046418801195d6004656f801195ee004656880119612004600882c4805b113c39f401195a20046584801195be004657b801184d20046139801195b60046184801188c200465798011906200465758011973a0046008802d876200b649c802d927e00b628a802d8a2200b61b5802d8a5200b624d802d892200b6227802d8fba00b6331802d83ee00b6319802d8c8a00b63b2802d8232175a008c83100232bac008c7dd00230c24008c46100232bcc008c83100230044016c753005b18dc016c7150f0d00460a4801195be004657b801195b600465ce801195a20046584801190620046230801195e60046184801184ee004613a80118e7a0046139801184d2004644b8011894a004643280118292004657580118c6e004631e801195d2004604080118b6600462d48011835e00460e9801195fe004617b80118c0200464418011809e00462cb801195fa004642680118b8e00463d5801180c2004641b8011836a004622a8011805a004601e8011864e0042432cadf10cb2bdc432cad110cb2c24432c83110cb09cc432c26910cb0524432c89710cb126c432c30910cb1184432caf310cb2bac432cb9d10cb2b6c432c63710cb16cc432c6fb10cb2bfc432c76110cb1804432c88310cb1e54432cafd10cb1cfc432c44f10c9239e23788e7886e124244bc8d1112f085c44bc1ed112f18dc44bc7610df50c2656f8309853e0c26418830995a20c26584830986a20c2633583098a320c2627783098a220c265ce830995b60c26294830989220c2621b830988860c2609e830983f20c26184889795fe225e57a889795d6225e28888978762225e2d988978fba18da184c8bd06132bf4184c48d06130c2444bc1d3112f153444b483195be20c6473873c88bf165c22fc1f708bf297c22f42b1856220c64188afc91cf2b7c473caf70239239657488e5829623964138ae6912f018444bc2bd112f013c39c487f9d0221fe43f8e7e82f712940bdc44102f517ee57485fb8ae217ea0a6cafd029b00c40a6c029029b013c0a6c8310e6104f609e814d829a07e2432cae910cb247c432c73910cb1534432c583032520ae41585c68cc7297c39f43238dc60c8e1a38319907a198a137c44d091107b60f6826f8e5e2bd200fc02f003f0c8c00fcd17003f345400fc01f04df33f4137cb4519fd093e2c0824f849e09be651826f994209be1378318907b3a5441ec8971d2d19ce76e867386fa3b7a017c02f02b320f40accae702b319cc0accaed02b333b40acc15919d520f6676883d8d0a33aa339cceb0ce719cc676458195d216065f1858197c2160641e85818b022bb200fcd0f003d0c6636d831886032194180c30115f9238e0b0855691c315fc39c48df95da237e2b888df8cde1b1a46ec49b0a21236e0cd88db965a0af246cc7ed1051235e52b866491ab2d5c27448d398c6234e0638c6491a30dac28c48cf9c76233e1588e3c919b040c0fc452395fa148e2c085238ae2148e29188cd854e2b9a12ec25d15e92206214888191021c8a011c0f70047008c07e48cb848a14721d7c3af0a2123263f38828918f137c29c45f38be62c22267c08d1c990bbe26782ef949e0bba0ffcc7903fd231657388c5854e009a461c3a90a2123061d4831e917f0ce424448bd891a22f65aa84909143112c45045e38bc62c22310cc8b0c43188464448bb8ef222ee09087608233046445dc123085505fe2cb817e9173087c21648b795ea22de1f58760916b150c45acb95081d1ff609f87fc81d712d4075c0eb047922ce1d78afe9163050c10c427384f209ca0e5c1c903951d8e1c987638ec61d52457c5770e6122b625c823c91571d743a748a98b5222a633e8718912b)) (q (ReplayFast.packedGroup 6 0x2bd2124c45d04911a1622e86f4805f00bc6944681805e349a127c24f0f55059e342816795ce059e0b386818d022bc200dc003003505ce2968172807f13e401f407180ce01c21e8c3d115d505560a4815490bf1fd442f4425884a2bb223fc0f508fd193e3278aea9297252c57848078e92201a03fc07f15ed1ff63fe8af08a4715fc291462d8c5a2bc2203c273080d13761a884dc91f723ec57b48db91b62bb24abc95715cd23961bd88e591ca2bf24accaf512b309a44acc4f304bd255e2b8895292ab12e40fc495395ce254e2d5855692a313e428c494d889e25364e682c892971f6c31a4923939a0f6a224ce6f089339c4224c9231cd107763bc81dd889207723abcaf30eaf1f9c3ab494995d225262af88e0928f14fc4a3cb4b0a891d5e3a98756898739bc261ce8f0985176e18085db8bb62bfa4a1caf712871f9c3c2493d960e24f64ea8538926f08e449bc38d0ecd24d657489358afe1ce2499cae9126715cc39c4931961224c613c8362925f2bdc497c7f50f09235e46b8b06925b35fc496c1ed1b0108de11b8af28c2f185c57644db871a136e26d840e9257113c495c6730a7124a62218488924f119c246492582a6249609f8925885a1232491ce671247226c19244c39d16130e1a584c390ee130a088c3c502210846108892397221cca32bc57f0cad22761c98616898723b4261c89d09873aec22d41d583aa130e1f784c387d6130e52a84c284ff113c13fc6730ed1035606a827e92430d2c490c45b12433aec43bc6e510ef0d2443bc83d1d09201e3a088078916201e2288aec8efb05443bec1670d990d9e0df83668ef7165c3b743b7877e0eda2e4c80715e50ede1db85c98892172600181f289871de4261c8bb0ef9034633e877a816b025c43b407f95ba130a00dc07f003707bc00dc01b016b034405ac0b50b9317ac2e4c5c915e5214e4298afc86ff2c1c1bfc37f0ee923ce4798b069237012c0f947578eaa1d5e0cc87568bc72c242f1cacf0bc503be07880ef81de0da2483c00903f121763ba885d811e13a200bcb09002f2b9c00bc01710bb0bd442ec46b10bb161c42ec01908250d5e159835681c3322c070cc8901c3186c070c0e115e90d9e2e7836783860d9a404cf0d0eb711747a2401795ce005e17a8017802e11aa19ac33510110ade15b8ae68d9734c4365c6df1a5d116e75e845b88b61b2e3828906836b06d472746178d92185e5bc86ca836b217472641058eb6185a075c13f01d7054c075c10501d706d4075490d923e2ba2173caf305cf119c48642a995fa0aa657f82a985520b9a487c04f0e712436216890d82ee24360f1823c91332bc444cc67d0e690c0644c830186022b9a484c0bb03e5241e78786ee80bf1c9c02fc0c500bd240657889018cfa1cda32bcaed0caf013c32bc5730caf195c39348fd93721a7a47dc271053d07d66bf81f59b0207d60fa88fb8ebe2bd20e1cd31038734bc0e1c6df0387070c57a48f995ea23e652f88f994ba23e631988f987d604623a8caf30ea31d5c3a8cb8b0ea123de2c688f7862223de18a88f7810223de2ab88f790762b9a0eec1d503bb07742c948f58a521232479c44d0ee923c678788ef8dea23be786845c91db3d2c476c4590e0d216e727885b90b63932475caf311d71d4c3ab48e986f6189a459c18319f905160a288b38352074a457c5df0b91225e0f288978b0e104a432c48d109b149c28a4831874a23722e4c5ed0b931724063482f960e20be4ea882f923e14e2413c637104f1e4c2a7463b881618ea40fc06103691ef657587bd90de1ef649f82748f331f4c3cccaf50f3313cc2ce44dd889e137626e85388a1b1434576479784f21e5e13887848ce71d04339c44d15d917f64138ae88b033cec2c0c6730f79141679d85058ce61e5a20bc673082f3cec3cc422d8ce6105a0acc159045b1604116450382b2140e2c0850486571604195c1590a0509b60ac826d8b020caa00fc01f04d911ce00f84728217160408543178b020c5a0ffc58103fd0cde2c0833782b217f217dc15905f509562c08254849f093c19b46db8b021b6a117c159045f160411746eb8ce61baa119c15904671604119445b8ce6116a234cf3b08d116e60ac85b88ddf3cec377445d9e761172382c6730e090d16339834488f7160423dc15908f50c162c0830582b20c12404c15919e91eae0ac8cf6805f00bc6884793821a1df60d281f686ff0dfc32d476582a21d9657687408cbb1a2c32ec65d15f91cbe13c872f96121cbe3fa872f8fda1cbe579872f871e2bd238bc0f5103d1c3657e870d905e22ba357c8090d5f1fb414c46a995d61aa6319863c8d172bb4345c04d0dc1175e58385d7920a175e52f8352895b0ccc137417380ba05ce04f817382e60a221e8c08107a316bc1e8c8b301ed0d861c6836194ae0da2193c74d10510c2624a8309886a07e20dac10507a1004656f801195a2004657b801196120046418801195d600460da801184d2004657a80118fba0046008830995da0c265ce830986120c9e01e8ae686132b44184cb0906132b7c184caf7061306d4184c26906132bd4184c309064f0d84193caf1064f1cbc193c011064f2bb4193cb9d064f2b6c193c15b064f0c9c256c46d095b12b42ebc73f0baf0d442ebc5190baf14a42ebc8bd0baf153457e44ad95be12b657b84ad95a212b658484ad9062) (ReplayFast.packedGroup 6 0x2b9c03dc63900f70ca403dc67d00f71e1c03dc78b00f7201c4144073841601ce3ef80738a1201ce57e8073806e01ce576807386a201ce3a9807380e601ee228819280e70134039cae700e71e1c33e405795da015e26e898e806f142401bcafd006f126c01bc7df006f05c401bc207006f082c01bc4a7006f083401bc4a5006f0d4401bc03700af1f9c02bc8290e8101061d88514806f2c1c01bc0370083295c020c5430083113c020c9cd008312244314037960e00de14a803784be00de2898037806a00de5848037835200de3a680378a9600de4e68037905200de1b48037926200de2a18037903e00de039803780f600de3c680378f3a00de01b80418d9a19b201bc097006f028401bc3bb006f016c01bc1f3006f015c01bc461006f2b9c01bc04d006f067c01bc02b006f00c401bc2d1006f00dc020c0411615025e0508097812e246a0d4cb090353097c0d4caf503532c1c0d4c1a90cc71d04331c9850cc720a4331c663131706fc4c5c72313171c844c5cb7513172bfc4c5c3311317220c4c5c6491317150c4c5c79d0d99198e5848663885a22f20d4c1a90cc514ae1ac87408a13126c284cb070a130d44284c5090a57243449e4509893614265838509921a142657685098936142658385098416142626e8509850e064a0b8c7df02e3126c0b8cb0702e3081c0b8c20b02e312940b8c35102e30dac0b8c50902e32bf40b8c1710a571ee4295c7850a572434295c5390a571374295c1cf0a5713d4295c93d0a57203c295c9c50a571244295c19b0a572c24295c81f0a5713cc295c9590a571d4c45b41718a1205c657e8171893605c658381718fbe05c60b8852b852a14ae103852b841614ae252852b86a214ae579852b8a56262e4c589939326265e576899782ee21424c9c82f15d1262e07a898b8922262e48684dc90a308f4428c19b10a30e34397c44f0a8514ae583852b921a13d2284c8510a13126c284cb070a131f7c284c1710a130d44284c4a50a13082c284c2070a130a54284c52b0a131424397c72f131720a44c5caf313171ecc4c5c995131708344c5c9851317262c4c9c1771327060c4c9c6cd1035262e583898b847a262e1c6898b8a86206a397caf30e5f1d24397c8bd0e5f03d4397c9950e8114261b58509960e14263dc850994ae142641485098a861426284872f889e22fa295c8510a571f7c295c72f0a5714ac4c5c7b9131722f44c5c8290e9121463ef885186a22146584885189e6214657a88518e5e21463dc88518f5a21463a988519052214637687868e5f2bcc397c4ef0e5f126c397cb070e5f1f7c397c1710e5f0a54397c2070e5f082c397c4a50e5f0d44397c9950e5f1cbc428c8bd10a31d34428c9cd10a3152c428c23d10a305dc428c18310a31b34336472f894a1cbe105872f95e61cbe277872f932a1cbe24d872f960e1cbe3ef872f82e21cbe14a872f840e1cbe106872f8a3e1cbe11e872f82ee1cbe0c1872f8e821cbe4c2872f8d9a1cbe227872f939a22fa14ac97b052b0a54428417182e21cbe397898b8936262e583898b9316264e57e8993917a264e29489939612264e07a89938a1e264e1058993894a264e1a889939326265e29c899789ba265e40789978912265e579899790c62656576899582ee236a4c9cb0713270c7c574498b8e5e262e24d898b960e262e0b8898b8416262e252898b86a2262e4c58993923e2ba24c5cb07131713744c5c93d131712444c5caed1317066c4c5c529131703d44c5cb09131705dc4c549918a522c22397c7df0e5f05c4397c7490e5f1cbc414498f80a6064a0b8cae902e3143c0b8c7df02e3126c0b8cb0702e3081c0b8c4a702e30d440b8c27b02e31ee40b8c7b102e30c7c0b8498d865e0fea13dc2a30f0905c62078171871a2622064caf3019305c4064c23d019308e4064c27b01930324585498b95e6203e583880f94ae203e569840e85030a04407c279101f2bcc407c80f161126265798989904a08ea068c0d115e1261e5768987809a257a45cc44f11730e4445cc8b9092526160b389858cda08624c1cae91307247c1434295852a260e56989838ab6260e4bd898395ea260e407898385022bca4c0c7df13030ec44c0c3a913030e1431b497592ea05ba4bfc2950f0525f64828ae892f70a543c2497995d225e648c87388cbf247c574421184222bf2088c0cf0223045408845758aea197e2c1865f95ce197e0268afc8c7315d42a0421d843a066a2d2c5b30c6d14ce583853388ae14c216fc42d05bf17cc16fc0950a7d0856578821583c2085610a82df8cbe18e2147c37b051f2bf4147c57f15d10a26299828980ba0a2616f828985120a3e266828e8b37166c2d243b396120ece1f783b397461dc21d8c3b107670ecc575497795d225de2cb860092eb002434e497382ee25ce0b7875492e319cc0c9496f881618da4b6c3b112d70e144b5c3a90c6d25a64fb896989a62bfa130c26112d3042428949678cba0a1a4b2ce6912cb226c73344d3874a14421d3cb09074f2bcc1d3c5cd074f0e9c269c59709a7134c0d3496195da25862b989618aea258657e895f88ae064a422c84515cd242606189088c9b03d4326495d89e610423d8c4f10f6313ec3d843d18b520f424adc4f3116d1eae1d485168deb2bac37ac3b10d511176574845d920a11762f48600882f176c20b41d583aa)))) (q (q (q (ReplayFast.packedGroup 6 0x11e400dc42d0037006c58541df95fa077e3458ae683b70df40edc40303b70ce40edcafd03b7247c574404b8936012e583804b806a012e569804b9612012e56e804b95be012e02581db83b6077e1d481df86fa077e57481df923e077e57e81df8672077e20181df8a2a077e29388bc83b719b40edc35103b7126c0edcb0703b700d40edcad303b72c240edc04b03b72ba40edc0df030506a627881a9872e14520c1caeb0307247c0c1c90503072bf40c1c787030725b40c1c6290c9d05c6138878281df2c24077c0af01df13bc2f940df8fc2037e3cc8aea812f077c3c44073928a18ca025c7df0097012c039c59d00e71454039c3b100e70e1431b404b806a012e24d804b960e012e106804b840e012e4c2804b8e82012e3ef804b86a2012e02580738e7e01ce1c6807395a601ce5848073894a01ce277807380e6025e579809780ae025e138809784f21e0a039c4f300e72bd4039c7df00e71d4c3c3405795e6015e11e805782ee015e0c186cc8097126c025cb07103500a60188029963e00a201dc7190077076c3914035893600d6583803586a200d601a803b8a7200ee01d804b90c6192201dc49b00772c1c01dc0350077082c01dc03b0097015c57e403b893600ee583803b806a00ee26e803b841600ee576803b9306064a01ac03b006b05c401ac7df006b126c01acb07006b081c01ac4a7006b0d4401acae9006b241401ac37d006b244c01ac919006b00d4025c0730097012c04bc7d1012f2bf404bc09701bf2bac06fc35b0e91025e3a4809786b6025e06f809795fe025e1978097874a025e2018097812e03be28980ef908e18a2025cb070097012c57440df95d6037e42080df89aa037e57a80df8c3a144a01ac49b006b2c1c01ac03b006b0d4401ac7d1006b2bf401ac03501bf2bcc06fc17101bf1f7c06fc20701bf082c06fc4a501bf0ce406fc07301bf08fc06fc23b01bf0e3406fc54b01bf150c06fc72901bf2bb406fc44f01bf26cc06fc17701bf002406fc1fb01bf1a2c06fc49501bf2b9c06fc81f01bf138412f4073893601ce5838073807601ce1a880738fa201ce57e8073923201ce19c807386fa01ce3ef80de80771f7c01dc49b00772c1c01dc03b00e72ba4039c91f00e70df4039c91900e72bf4039c33900e701cc06fc29501bf0fec06fc72501bf230406fc06f01bf2bfc06fc5b315d501ce01a8073893601ce103807386a201ce11d8073871a01ce2a18073889e22fa01dc7df0077126c01dcb07007701cc01dc295007700ec574407b886e066a01dc49b00772c1c01dc4a70077083401dc91f00770df401dc91900772bf401dc03b00f70f8c03dc72500f701bc03dc5b315fd01ce01a807395e601ce24d8073960e01ce1038073841601ce1a8807380e601ee1c6807b846201ee2a1807b90362142039c20700e700d4039c23d00e701cc03dcb0900f705c403dc7df00f7126c03dc4a700f7129403dc07b01bf097c06fc81f01bf2ba406fc49b01bf2c1c06fc91f01bf22f457e407b960e01ee3f6807b95d201ee48f807b920a01ee489807b809601ee57e807b8ad206a2039c03500e72bcc039c17100e71f7c039c49b00e72c1c039c20700e7082c039c4a700e71294039c07300f701ec06fc0df01df2ba4077c22901df03bc194c91f06532414194c91306532bf4194c04b065306a4194c35b06530474194c55b06530da4194c46706531d044ca41a995d606a637a81a9908206a642381a9810206a62d4850081df097c077c51301df207c077c0970a8d012e48f804b95fa012e48c804b8672012e489804b86fa012e482804b9182012e18f804b8792012e1d8804b809603be354851281bf2bcc06fc797047501ee01a807b95e601ee24d807b86a201ee1c6807b8a9201ee02d807b889e01ee57e88be80e700d4039caf300e71f7c039c49b00e7081c039c35100e701cc03dcafd00f701ec06fc54901bf113c45f407b95e601ee3cb823c80e72c1c039c91f15d100d624d8035960e00d61a88035806a01ce57e8073841601ce5748073905e01ce48f807389ba01ce5768073850e064a02dc8b5160d00ee575803b867200ee1d4803b880a00ee04b80fc806f27342a1403595d200d624d8035960e00d63ef8035806e00d61058035840e00d60b88035806a00ee01d805b80b601ce1398073905201ce3a0807380ae01ce18f898080b7097c02dc7e704f500ee105803b894a00ee01d805b903e016e02d807391b61d0202dc03700b700d402dc7df00b720a402dc273054500ee3ef803b894e00ee103803b82e200ee01b803b8076016e414805a80df0ec4037c3a90c6d016e19c8806807709cc01dc7f500771f9c01dc51300772bd401dc369007714fc01dc0950077028401dc0d9007707cc01dcaeb0077037c01dc54f00770e14314403782e200de3ef8037893600de5838037840e00de1058037894a00de1a880378f0a00de4a180378fea00de57a8037850200de12f80378a5600de46d8037903e00de030803786c200de07780378a8600de0fc8037889e00de03f83c2806b05c401ac7df006b126c01acb07006b081c01ac20b006b129401ac351006b0a5401ac509006b2bf401ac037006b2bb401ac8db006b01cc01ac513006b097c01ac05b006b00d401dc81f007701bc01dc4510077064c01dc03b00f7011c03dc04d00f72ba403dcb0b00f7) (ReplayFast.packedGroup 6 0xade10582b7841a0ade25282b786a20ade14382b783260ade15e82b783fa0ade2b782b781d20ade03282b796120ade0fc82b784d20ade00482b795ea0ade1b98630804f00d4013caff004f006c013caf7004f126c013cb07004f082c013c20d004f0d84013c351004f126c013c20d004f082c013c01b004f2bdc013c035004f2bfc013c11b004f2bcc013cb07004f0d4c013ca5f004f295c013cb09004f0a7c013c269004f2bd4013c753004f0474013c637004f0a1c013c739004f1e1c013c6a9004f0204013c551004f171c013c2b7004d0d8608e8361921a0d86452836195fa0d865738361809a0d864628361810218da08dc03502372bfc08dc01b02372bdc08dc49b02372c1c08dc20b02370d4408dc11d02372ba408dc39f02370d8408dc63d02372bdc08dcb0702370a7c08dc203023709c408dcaf502372c2408dc6a902372b3c08dc91302371fac08d439f91f60e7e441839f8e5a0e7e584839f95fa0e7e486856e806b00d41cfc01b06190da627c8514852b2bdc14ac4e3052b0a7c14ac203052b2c2414ac273052b2bcc14ac5cb0b9100d601a87e484632b3c32c4035803600d657b8035893600d6103803586a200d601a823195da08c626a8231852a08c6584823184620da62d9863686c32ba41b0cb0706c324141b0c60106c306641a94329865207da118cb0704631534118cafd04632ba4118c94504632534118c23106c324141b0c40b06c318cc194c61306532bd4194c269065313cc289429589360a565838295806a0a56576829595d20a562a6829595fa0a5626a829580360a561a88295852a0ca649d832985ee0ca64a68328825304a43914329928a0ca65b9832989aa0ca6583832987b60ca648283298bf20ca632783298c660ca63c3832995ea0ca6353832984061d4214ac5b30c6d00d600d803595ee00d624d8035960e00d61a88035806a0a5626a82958b660a5631b8295928a0a5649d829595d20a561188295920a0a56319829584f20a5608d829e84f32bd413cca7304f32bdc13cc29f04f3080c13cc273073d08c630082318e7e08c60cc879282372c1c08dc5390237150c08dc9050237244c08dc63302372bd408ac263022b09a408ac65115e5012e48c8538806b126c01acb07006b082c01ac5b3006b135401ac637006b113c01ac93b006b2ba401ac2f7006b1b1401ac575032500ce57a80338c3a096200dc01b00672bac019c49b00672c1c019c03500672b4c019cb090067037c019c03300971454025c3a500972bfc025c5b300dd00ce24d8033960e00ce01a803395a600ce5848033803600ce5758033809600ce576803395ba00ce1058033841a00ce252803386a200ce019811595fa045619c811588a21222019c4f300672bd4019c4ef00670dac019caed0067037c019c033022b16f408ac753022b184408ac619022b0f3c08ac287022b0af408ac16f022b05dc08ac757022b18cc08ac047022b1e1c08acaff022b19f408ac333022b07f408ac48d022b01942164047881620aa019c4ef00672bb4019caf3006705dc019c9830579006e025801b95da006e24d801b960e006e01a801b95be006e569801b9612006e105801b894e006e106801b894a006e1a8801b8752006e00d8033847e00ce02380338066045608a811b878a046e157811b883a046e57e811b95fe046e28a811b8842046e08d823195e608c60bb823193060af208dcaf502372c1c08dcad302372c2408dc0df0237077c08dc7ad02371b7408dc3eb02370dcc08dc9f90235011e24d8047960e011e01a804795a6011e56e8047865a011a019c20b0067012c019c49b00672c1c019c03304630af4118c23104f32bf413cc98315d908c62528231841a08c62538231841608c624d8231960e08c601a8231809608c600d823083bf1f34583411b8daa046e583811b8ff2046e3fb811b8e7e046e52e83ea8067126c019cb07006700d4019cad300672c24019c3a9006708fc019c4a500670834019c4a70067082c019c04b0067006c019caed006709e4019c295006703dc019c0f90067046c019c1df006705a4019cafd006700cc194c5fd06530a1c018429589360a565838295806a0a561d4829588420a5624d8295960e0a562528295841a0a562538295806a0a56025829595da0a561a8829584160a5600d82958e720a56143829595a60a56584829587520a5611f829582ee0a56579829588ba0a5606f829595ea0a563a982958f0e0a5614a83298c5e0ca6319832983be0ca62e3832995fa0ca62aa8329906e009a14acad3052b2c2414ac0df052b16f414ac36b0b3909e6025827995da09e624d8279960e09e601a827995a609e65848279875209e611f8279894a09e60bb827986a209e6038827995ce09e65798279875209e65698279961209e606f8279884209e657a82798ea609e63c3867c847f13bc28a423195da08c6228823180a6064a0efc04b03bf2bb40efc49b03bf2c1c0efc03503bf11440efc4a503bf08340efc4a703bf082c0efc01b03bf014c0c940479612011e23b848c80372b7c00dc3a900372b4c00dcb0900370df400dc1db00370f0400dc58700370f1400dc65f00372bf400dc33900370fec00dc11b00372ba400dc9130037077c00dcae900372b7400dcaed0037114400dc33900372b4c00dcb090037064c00dc48b003718e400dc0470037)) (q (ReplayFast.packedGroup 6 0x332c19b42559996095212bcccb04ad002e180800a845f0c04117c1f5045f332c117432586020c92375c4e10dd508ce0fa8233999608ca18ec301063911ee665847a8d4b0c04352430599960c160fa8304860707d4181401f803e1c2e0fa870a8c1b07d4306c01f0c191e760fa8d888f330c04722479789c23ae2017c02f1a81093e1278d0c8f1b00bc6a1477b83ea36323abc1f51b211d461808e468e9b0c04724473789c23aea397c4e11d791afe1278d0a8d0301340cb46699ce619a672b85db9d1e176a331c8d509cd1556645855581b6155232cc1b115e919463ef84c48c4f245c313c91d0c4f189c57e45d58baa2bb2282c1670a0b054439b445b8d06116e33481fa86531384194ce6106533974194ce7906533a34194c6e706530004194c45b06531414194cebb065325941944639889a1242318c3330b1d18be2b1877e8ab327d42ac443d887a08f2312c91509e918764598cfe8bfb395c2edce6f0b3f13842cf4105820a2bc2191c6870645167e745892087fb2bd41fec1eb07fb2bd41fec0d30a250e8e1fe83a38746167a1fec3bb07f911ce2db847391a62bca214c42908e72dd439042ed85da2bf200fc02f003f11cc00fc01f0bb72bd4365401f805e007e239801f803e176e0d98d46805f093c017c02f0bb7342c2edc5db0bfb2bcc2fec6810bfb05e468a45db849e176e01785db9a16176e340858388a6345a0fac1f50b0724b457843018bb60c0657e83018602160e2c18afe88e7350423945cb8cfe172e52087348b7b161c15745a58326169620488948b471b042d1c04f0325093e665824e8b07168c2c1c8cf15cd15f6578857d8ea615f63ed874e820302dc08045758f2a1802080c3a9020115a6476868c82ff04ac0bfc13102fd156e57a855b8ea6156e319855b8fb610aa00cc2f50033006423545558c4a2bd22a8c6090aa30c2c2a5cd470a9706cc69c45499cc2152673b85499cf2152673385499136396a0bfcae902ff157c0bf45478abe151e02381f68a571c14295c3450a573c3c404438795da0e1e4e883878e8a0e1e336838680df1f7c037c38500dd142e2ee855e8a1315cc39c44ab89562bfa280c3b707fd13de05784f7814e13de37c84f78d1a13de41a870689c33adc270c3411d6912063ec84818fca120657a848195d6120627987aa88c31cf4230c2a308c31d04230c2731051117e1c6845f94ae14c2202c7e10af90f3e4268492879b086c1e6c01b04310f263ea88c8878b07a445843c395e60f0e52f83c382620f0e095877a878321841e0c86903ed01ce57580738c6e01ce03984d4873f2e341cfc7b9073f2bd41cfc281007d058e31b816382c6209a1aac58315d10ca672b83298dca0ca673a8e88857f13cc28c42918fda142a13cc86b15ed08363a4820d8fbe20a2105c7c70a29081e57a82079bb6081e36583cc80a72bac029c9410b49009e3a7802796f61d6200dc02700372bac00dc01b00a72bdc029c053023904a6138812988be2bca08dc33109ed014e00d873c806b246401ac37d006b247c01acafd006b0e944c64027804e00d600d873c804f00d4013caff004f006c013c49b004f2c1c013c207004f082c013c20d004f0d44013c02700a72bb4029c05302372ba408dc03d023716d408dcae702371ce408dc6010237153408dcafd0237231408dc0810237020c08dc7e50237261408dc787023704a408dc3db02371cfc08dc795023504a624081298d7e04a20c1c36b030713cc215411b95ee046e584811b82362bca029c02700a7006c029c49b00a7081c029c20d00a70d44029caf700a71f94029cb0700a70474029caed00a72614029cae90305009e01a802795fe009e00d802795ee009e24d8027960e009e10380278416009e2538027841a009e252802786a2009e013805380a609e608e8279921a09e609b827995fa09e61b0827984f20a4614882bf857e0ca62a78354857f2bcc15fc1a5057f18cc15fc1f7057f2bd415fc003057f184c15fc263057f144c15fc4f9057f13ec15fc177057f07cc15fc43d057d0a4657982918fb60a461018af484f32bdc13ccb0704f30d8413cc90d04f32bf413cc13704f3047413cc7e504f30d5413cc64f04f31e1c13cc54f04f319f413cc1a504f318cc13cc32904f32b9c13ccb0904f3013413cca5704f32ba413cc37d04f30a4413cc2790e5d0d864828ae886ab02041aac5a906ab1e844624329834a0ca63198328856f0dac4ad40538fca014e01380538036014e57b80538416014e24d805386a2014e14380538c02014e39c805380a60ade0c982b78d8a0ade33682b787b60ade39f82b78f0e0ade58482b78f2a0ade579811b84e20a7a029c3b100a7006c029caf700a7126c029cb0700a70d44029c44f00a715bc029c73f00a72c24029c29f00a71454029c27300a709c4029c26900a70dac029caf300a72974029c79500a722dc029c67f0f0d009e3f28027806a009e57f80278036009e57b80278936009e58380278416009e106802786a2009e013805386c2014e58380538236014e4e680538a72014e1aa80538582014e57e8053807a014e02982b790fa231208dc883023724d457e4027806a009e57f80278036009e24d8027960e009e1a880278236009e5798027804e0ade14f82b791060ade57e82b7921a0ade0ef82b78bfa0ade00d82b795ee0ade24d82b7960e) (ReplayFast.packedGroup 6 0xc3c3ab43358c161d5a185c30b0ef50c86304877a83ab0c8419a40d595d6035606a80fc829b075458440298052053238bc7f50e2d1b463688af2808f04ac0234289812a0a2216fc2df16110a4656b8290912b225457646358c6a2bc243bc87715d9248e4918b068dd31ba457845a18b422bc20bfc13302fd19463288af68b97172c578497189a22bc24b0c29d15ed251e3a08970890f15c44b0440d82ce121a154c351081907360e682a881f303e457546638cc62c1a141c947161104461418110804f009c578497b8ac625ea4adc35111a105ee0b2817a8be30ec42f842c795fa0b1e73482c7858e19a2496cda3125b347c49648af8a8222be39c88af921622ba4a7cefb129f0edc77e494d95d225362a0894d8e7225364858596926b06641d9491b8d8211ca3cece770f3b15247344307860e1e72478c6e311e309342fb48ad8fd222b60fd88ad91e21c1a44ac74511bd1b9e373872e8daf1b5c3a648519cde21422d2c4090b4b169444ac895084921de0a889868a572bcc295c1770a5722b40fc432390ee0c8e191852a8d83088c2efcc630bbf31942efc5ed0bbf177c0fb46218d821ce22aacc890aab18842aa48b391aa183a154c3510551217e27c8176907b1d24459469f92361d32177cb0705df26cc34f42a982fa0aa617782a88e2f054c38bc13f0e2f162c38bcaf30e2f158c38bc0eb0e2f097c38bc71710bd1ba609f86e983d20862000c6e90003000441ec83d1d190bf657f82fd9d2e0bf22a9c0810aa50b3643b82cd82b20b32408cb071023247c408492f81260bc2496cd39100d1b8e18e86e386021b8e73a86e39d161b8e74286e390ee1b8e371852b8e6e14ae3cb852a91fb23f458341d983b224b64f8892d9d0224b674b83289243158c490c1f312431ec412e491d8e3a24765b58720820b2bc4082c6670209246e35b86d691e321fc194479f8f3e2bca476c10b11d923be2528438859b1cdc166c32305990f161a288ee81430f14578409d813a028605080fc86bb2bdc1aec35d11e32e343bf42f995fe0be674b82f985f20ca2238c47106690bf617e832890bf217c478c0f502ed1b460a986d1896a1b460bb86d1898208f2361c94f07dd188e73f83288c3f2bf430fcddb0c3f1afc30fcd230c3f1e3430fcaf50c3f1b2c30fcd3d0c3f0c3c30fc7570c3f36ac30fc69b0c3f1adc30fc6d70c3f1d3430fc3170c3f11c430fc3350c3f341c30fcd1f0c3f34e430fc30b0c3f1dec30fcda70c3f1a5430fc6b50c3f1b4430fc7510c3f152430fc01f0c3f1c3c30fc6a50c3f399c30fc7910c3f07d430fc6c30c3f1e6430fce5d0c3f21ac30fce730c3f094c30fce8f0c3f0c4c30fc0010c3f0c0c30fc60f0c3f16e430fc2570c3f042c30fcc8b0c3f322430fc6230c3f187c27047f78fee16e2312c625160d06fe0df81f891db095c47640ef814e03ba462cb07118b12cc462c8c50f4923ae475825291db094c476c5b911d7160418948e9866a23a623888e9864223a665188d98c36042a372c6e50e6d235612b85b8919f13a4467c0870a61232657b88c995b224ba462c49709d123062c38402916b22bc29d442987d610a2459cad911b122c67bd86ba8aa30df42a8c9190a610b363cb825b8e0a096e1a288f08383096c0e0c0690a2506ee35f81bb9a4606ee3c681bb862e06ee23881bb866a06ee68381bb9a3e06ee69f81bb861e06ee3ab81bb9b5606ee34d81bb8aa206ee3bd81bb9b4e06ee34a81bb867e06ee36b81bb8e9a06ee19b81bb865606ee18381bb8f3a06ee6d181bb8d2206ee19e81bb8da206ee3a881bb9cc206ee73b81bb8d5606ee36181bb8f3206ee72e81bb9ce606ee74781bb8dce06ee39781bb803e06ee1a181bb8d4a06ee3c881bb8dd206ee18181bb862606ee12981bb838206ee18e81bb860206ee74581bb8dca06ee39b81bb8e0a06ee78781bb8d0a06ee78681bb868a06ee3cb81bb864606ee19281bb82b206ee72781bb9c9a06ee16681ba91372adc45b487d8d8621f63cc887d9cba21aa303c79d0c0f181c43ec30710fb351c43ec1b30c1d210657a884181b2210217ac3a9083d004e0f980138b0e004e1b78402801f2b9c007c46b001f0bd4007c00f0027004c585486b863a21ae73a886b86022146747885080330064573486188e2218619a8d06900b2bcc402c80503ed2146000859e909b2e3c3c1484184ba2106034825a8aab15540fb483788962c1a417c4250f4920ae55f8930903f1b8c3cb41d78b9a075e0eb88ea8ad315a42e044178d6a105e2fe841690131ad42fec6d10ea1138657e84e19cce13862ec84e08bb7322c2edc0d51911138673985fc838313840e0c31d038325940e0ce750bb506ee69881bb9a5e06ee0e081ba900f181c3ce47a18d6a1e8635587a18da21e8636187a18ea21e823fbc10b04ad0d9e698836786ce34ba2f6cc630bdb17b463247eb8d861e623e6cb4d0a8906ee0dd8b0a871311341c4c673071103fe23b80ff865a122a07cc0ff01f32d0407c47ab95da1eae0cd87ab963a06523d0c79906511c2e2aa8c888b03183c181402980522b9a299c8e9160d1126583844986f614ca103c249040f11643ad41f583ea081a180c30108910cd6665833489c30c04270c4e10b01105e0fa841789c2105a0acc1f502b3332c0acc30102b1140e0fa85039996140a195cccb065509b6665826c866f))) (q (q (ReplayFast.packedGroup 6 0x35657a80d58faa03562b480d583ca035657980d58ba6035606a82df8fce0b7e1dd82df856e0b7e16f854483cb2bc40f2c1ed03cb129c0f2c4a503cb1ff40f2c1e509eb10b427ac58709e915a655f889a89eb14f427ac2b705050856578821589360856253821586a2085656e821589ea085657e8215855e085610a8569961215a6368856995e615a62d0856995ea15a63ea8290842b16f410ac3bb042b0ed410a44278fc6109a10acaf1042b086410ac20f042b07ac10acaf3042b085457a40d58752035657a80d58faa03561f580d58fce03563c480d581aa15a630885698c6615a602385698e5a2bfa27acadd09e90f2621683c8813b2b7404ec9cd0cc1016610c805981fa016604e8058869b15a41a644f789ee0d322e0c5c10699196e37c834c898726ec3e542079cae130a0f0c68703c30d240f0c70503c33c3c0f0c1e1040d174e4be85d28c5f161c2094625923e2bf213ec11d04fb2bc413ec35d04fb1dfc13ecaf504fb162c13ec1eb04f901ee3fe807b82ee01ee03d81f88a571b54295c6ed0a570fac295c7f90fe5131669e830e893f341c12743af960e0ebe57983af875e127e3e5836c875f29c41d7c9bb075f271c1d7448f9cbe123e35a848f8d56123e73b848f8bfa123e3f5848f8002123e72d8668887b2b9c21ec151032500fe01f843d8a220ea21cecb07073b2ba41cec9d5073b196c39f42df88ce200201fcaf1007f126c01fcb07007f00fc16fcadf05bf2bdc16fc73d0239039e57880e79612039e1ce80e7894e039e25280e795ea039e27980e7883e039e1fe80e781ce0b7e0f982df83d20b7a19ac6870669071e57981c7838e21ea1c9c9f1072727e41c9408b8be6022e0458840837f34c40dfcd2f037f070c0df4439838217ca01fcaf1007f00fc21ccb070873126c21cc511075110c60788431909e1ce201fc03f086314441d443c983f20f2621a849281cf039c1e4c50f0a250a7636d886080970a7457b403f95d200fe578803f893600fe01f804b95da012e1a8804b80960f2657e83c992320f2633083c9939a0f2626e88be875f2bcc1d7c76303f500fe01f849c81c72bdc071c8c901c71fd4218403f875e00fe57a803f95d200fe01f80e395e2038e1a880e38936038e25280e38ad6038e46b80e39612038e27980e38792038e13480e38546038e2f980e38382038e07186e887932bc41e4cae9079300fc1e4c3af07930d441e4c49b079315ac1e4c8d707932bd41e4cb09079313cc1e4c4a707932bdc1e4c3c908731e14218cb810efd0f2658483c995e20f262b183c992620f261fe8586875f0ebc1e4c3a90a210ebe01f83af875e0f2608e83c9807e0f2657883c995d20f2648c83c989ba0f261d783c98e7a0f263ea83c9842a0f2623083c9879210c609f8431921e064a1e4c4a5093d0ebe57b83af8faa250a10ac749079100fe01f821595ee085639e811c83c33c340f0c3190689012e4ea804a83131c640c4cb7f0e3d00fe579803f95d200fe48c803f95e200fe0c4803f875e00fe57a803f89f600fe27c803f807e078609f81e182a607860f082158ac60856317821584c608565c0878483c32bcc0f0c17703c32bc40f0c1e1042b14ac10ac23d042b10f410ac56b042b0d4410a403f95e600fe2b3803f807e10c626e84318c5e10c62d18738875f06241d7cae9075f2bcc1d7c919075f2bc41d7c439075f05441d7c13f075f054c1d7cae7075f0ebc218c431091f03d4247c58f091f1244247c44f0ffd10c65788431909225e21d7caf1075f2ba41d7c189075f10e41d7c431075f05241d7c7d5075f05441d7cae7075f059c1d7c48f075f0ebc57f443182a610c65798431923210c61a88431893610c62538431840210c626e84318a1e10c62b584318862131610584c5909213160bb84c5915e08e2218c7d508631d24218c4c5086320f4218c82908632c24218c273086110e6574843995e210e648c84398c4a10e621c872f817a1cbe155872f8e721cbe57e872f809e1cbe22881928c4b0624312cae90c4b2bc4312caf30c4b2464312c4a50c4b1374312c6610c4b143c312c6250e5f1224397c20b0e5f05dc397c19b10c5189624d862586a2189648c86258cc2189625286258c4a1cbe57e872f8faa1cbe3a4872f939a1cbe579872f90521cbe3d9899483130ea428a40b382ee02ca075caf101d7097c075c25d01d703ac0c4c43d0313062424846d186a21b4624d880e893f0d4424fc49b093f137424fc80f093f127c58444318a2210c628a8431840210c627786d0873b0e7421846ef91062bf2180c31d06010a96152873880c72bc4031c13f00c70864031c06303351bae02787388d7f15cc39c45698ad22c2206ec6db01bb0c5c06ecc8b01bb322406ec0dd11a51a4e19286868097012c583462f84c618ba344c0f50921104e5848413885a104e3e684128cb72bb432dc6890cb715fc305c7a30c2d08be117881e866b0d2419ac347066b3c3c19ac22d0633207c18cc3190669122e349865a817b02f457443cb885a0f2e0fc83cb886a122a17ec1f305fb0f2c17e43c5903e0f161e2868c88d31bac23443478dd61bba19ac3470f2d0c3e3c6830e805f00bc19a46098f1a0cd2127c24f1a4916e61278d2285f71afc691425784ae0bea12ac2550b7108ce119879886970d2c397434986921cda123c2470e9909061208750861f) (ReplayFast.packedGroup 6 0x8e10080238292008e0b38023804600e63688039961200e601c80598faa016617a8af480731c6401cc7230073072c01cc3eb007319dc01ccaf50073256401cc4f300730b6c01cc56304bd008e1a8802395e2008e24d8023881e008e1c68023839e008e01480238412008e0a8802395ce008e1e880238402008e253802382a6008e0a4802382ce008e01f80238752008e02c80238fc6008e3ea802381ee008e07e8023804600e657a8039819e00e606c8039852600e601c8063865a032202ccaf300b31c6402cc72300b3072c02cc3eb00b32bd402cc38f00b3220402cc85f047900a6014805987521442014c02900b32bdc02cc11d0e7900a6031802995e200a625380298e8200a60148059823a016605e805980b201c65698071961201c603881b9877606e62c381b9876a06e610781b995e606e603681b98372077e3c181df8faa077e57a81df83d608620dcc563037101c65788071894a01c61d4807180b201c65698071961201c611f8071805201c608e807180c601c605e80718e8201c603881df95e6077e036851480e32c24038c5a100e31ff4038caf500e307e4038c42d00e31f54038c4c100e314f43c1405995e2016603180598052016605e8059823a01663a08059893601661a880598cc20166207805986ba01663bf80598d8a016657a80598aca01662d0879e8053018c014caf1005302f4014c06300530ea4014c07100532b4c014cb0900530164014c2a3005300a40efc52d0a2901b6279806d8f7201b657a806d8faa1e0a02ccaf100b30ea402cc06300b301c402ccad300b32c2402cc74100b3129c02cc21900b300a402cc3bb00b3161c02cc3b500b30164036c20f00db07ac036c7e300db2bcc036caf500db1f9c3c1402995e200a610c8029807e00a61d4802980c600a6038802995a600a6584802995ba00a611f80298e8200a624d8029894a00a61a8802987fe00a61578029883a00a61a0802990c600a657f80298e1a00a62c8802995ce00a628a802989e600a657a80298faa00a6473802983f200a610f802980da00a63fe80298052077e57981df80fa077e26181df8f72077e40181df875e1062038caf100e3126c038c35100e31984038c93d00e32734038c7c515f9018e578806380c601c65748071855601c639c807195fa01c6027807188a2064a031caf100c701c4031c11d00c72bdc031c06303bf2c240efcad303bf1b440efcaf303bf16840efc21903bf2bd40efc58b03bf1f543c241b98fce0ff203fc6831145018e5788063807e018e1d4806380e2018e08e806395ee018e03f8063847e018e63c806395d2018e25280639e16018e03d806395e6018e6d980638b6e018e210806395e2018e10c806383da018e57b806395ba018e11f806395a6018e1e380639c26018e24d8063894a018e1a8806395ea018e3ea80638fce018e3c180638e76018e3a3806380c606e639f81b992e621e2031caf500c72bc4031c21900c707b4031c4a500c708fc031c87300c7126c031cf6900c73de4031c34d00c7345c031c35100c7366c031ca7100c72974031ca5f00c71454031c36b00c70adc031c18300c71d84031c8e700c71bcc031c6f100c71bb4031c1f900c7351c031c74300c7018c0dcc45103732bf40dcc61f037320cc0dcc6331945035649880d58776097203fc35100ff2bc403fc49b00ff103c03fc38d00ff137403fc07100ff047403fcaf700ff129c03fc4a500ff086403fc07f01ab03540dccaf303731b440dcc1b903bf2bd40efc1eb03bf07a431741b995ee06e63ea894281ab2bc406ac4a501ab1ff406ac42d092101fe1c6807f823a01fe57b807f8e9201fe03f80d58efe035613e80d5873e20aa038c73d00e32bc4038c4a700e300fc038c3a900e301c406acafd01ab0abc06ac45101ab0ce406ac29301ab03540dccb0903732b4c0dcc6d103732bcc0dcc219037301640dcc58b03731f8c0dcc21d04f5035601f80d58752035610a80d580e2035657e80d5855e035619c80d588a20f3a038caf100e30ea4038c49b00e30d44038c07101ab2c2406acad301ab1b4406ac3db01ab23f406acaf301ab271406ac5a101ab086406acaf501ab07b406ac58b01ab1f5406ac8b701ab0dac28a4071875201c606a8071884201c65788071807e01c61d48071842a01c611f8071843201c6252807180e206e60f781b983f206e621b81b9885a1242038caf500e32bc4038c4a500e30ea4038c23f00e31f54038c07b00e32bcc038c7e700e3126c038c35100e3077c038c21900e307b4038c071037327140dcc2b70a2901c601f807195e201c61d4807195d201c625380718b0e01c620e807195fe01c61ff8071865a01c61a080718b7a01c657a8071894a01c611f80718faa01c603d807195e601c63f38071893601c61a8807183be01c610c807183da01c63ff807195ce01c628a807186d601c615b8071830601c63b08071837201c64fc8071905a01c644580718a5601c639880718f0601c60278071854601c613b807180e20af206acaf101ab086406ac49b01ab129c06ac4a501ab0d4406ac40f01ab0e3406ac0d503cb07ac0f2c5a103cb1ba40f2c58703cb2bcc0f2c6d1082503561a880d595e2035624d80d5881e03561c680d58cc203564e280d5839e035626e80d5843203560f680d5807e03561d480d5842a035625380d5894a)) (q (ReplayFast.packedGroup 6 0x1662a480598002016673380599cba016619480599ce6016640b80599d1e138201fcb07007f0dc401fc531007f0254200403995d200e62ee8540802b00fc00ac3a9002b005401cc37d007300e402ccb9500b32bf402cc05900c70f5c57b405980b2018e1d4851080b3167402cc03f00b300e402cc01500b32a1402ccb9500b32bf402cc37d00b30ea402cc3d700b30ce402cc3fb00b30164031c36b00c7158c031cae900c7244c031c1db00c729d4031c44f00c72bc4031c4a500c7129c031c06300e32bb4038c67900e30d6c038c35d00e30e7c038c0e700e31c5c24a4063889e018e4e38063939a018e2498063879e018e58480639042018e1db859480b3113c02cc77f00b328dc45f403980b200e600a80398072018e32f806395fa018e3a480638e82018e3e28aec80b3005402cc3a900b32bdc02cc11d00b30c7c5744039802a00e601f8039875200e657880398072016608e805995ee016602c80638182018e05c806383b6018e2cc80639612018e56980638efe018e1ae806384fa018e2b180638fea018e05a892080b30ea402cc51100b3005402cc03f00b30ea402cc1db00b3018c02cc03900b32ba402cc91f00b32bf402cc33900b3047402ccaf700b30164038cad300e32b74038cb0900e3149c2464059807e016601c8059802a01661d4805983b60166031805995e20166253805989360166252805986a2016608e805995ee01663bf805986ba01662a1805984fa01662b180598f7201663d98059871a016602c807195da01c64c2805680b30ea402c40638752145201cc01500730ea401cc31f15d1008e44f802382b2008e19a8706802b0054011caf700470474011c02300732bb401cc4bb007300e4031c3a90a2100e6011803995da00e640d803995e200e624d803986a200e601c806387b62c2201cc03900c72bc4031c49b00c70d44031c01500c7008c031c73f00c700fc031caf700c70474031c04b00c72bcc031caed00c70ea4031c29b00c714b4031cae900c70abc031cafd00c715fc031c6c900c71e8c2ff40398752145200ac01500730ea428840158752005600a80398faa00e657a8039884200e65788039804600e657680399036198200ac0150073351c01ccaf1007300fc01cc3a9007300e4031c02300c72bb4031c74100c70d6c031c09d00c72b4c031cb0900c708fc031c3c700c73de4031c49b00c73da4031c34d00c70474031c78300c7158c031ce1300c731e4031cae900c7129c031c4a500c70d44031cd1500c73c2c031cd9b00c7007c031c42100c7039c031c51500c706a4031cddb00c71b2c031c7e700c711cc031c02f00c72bcc031cdb500c70c5c031c8e900c736ac031c61d00c71c3c031c5b900c71a6c031cd0700c71a94031cd3d00c71adc031cd1f00c70c84031c6d700c707d4031cda700c71fac031c69500c71ad4031c5fd00c73984031ce5d00c71b64031ce7900c721ac031c00100c7094c031c31300c70c0c031c60f00c7018c038c44f00e326ec038c9d500e3271c038c86300e3124c038c3eb00e30b1c038c8b900e3147c038c5db00e30764038c25500e3247400b406395d2018e2398063807e018e5848063878e018e63c806395da018e78580638e7e018e46f8063871a018e39c8063802e018e2bf806384aa018e16385da802b2bc400ac3a9002b00e400ac023002b2bb400ac741002b0d6c00ac09d002b2b4c00acb09002b08fc00ac4a7002b129400ac433002b206c00acb09002b2ba400acaf1002b2bb400ac0bd002b00fc00ac8df002b057c00ac739002b2b9c00ac57f002b01f400acafd002b0b6400ac339002b004c00ac015079100e65788039804600e65768039817a00e6574803995e200e601f8039875200e601c80638046018e5768063813a018e56980639612018e11f8063894a018e3a0806380c601c646f807195ce01c603880c995fa032615780c9867203261d180c9879e03261fd80c9886a032617280c985ba03260fc80c9802a03260a3802a80e32bb4038c57f0e71018e227806390c6018e1e783fe80732bc401cc02300732bb401cc09d0073126c01cc3510073137401cc93d007322fc57e4029885a1232011c02300530ea42884023861a008e57880238052008e09f802382a6008e1d48023804600e6569803995ba00e65848039885a00e611f8039896a00e621b84908047008c01cc11d00732bc401cc0290073080401cc49b00730d4401cc13f0073054c01cc4dd0073103c01cc38d0073018c01ccb81007325ec01cc785007300e4038c6d100e31ee42f9403995e200e63a48039840200e62538039827e00e60a9803995e600e611e8039807201c60bb80718fda01c63d980ea80c70d44031caf100c7126c031c40f00c70e34031c11d00c7129c031c3a900c70d74031c77f00c7158c031c05900c71b44031c7b900c70354584405995ea01665798059847a01660bb805989f21452011caf1004700a4011c13f0047054c011c3a90047008c02ccad300b32b7402ccb0900b310b402cc23f00b312d402cc4370921008e574802389ba008e01180598e920166396805995fe0166578805980520166104805982a20166573805987a201660b380598f8a01662588afc80731d2401ccb09007310b4248402386a2008e57880238936008e0e780238052008e104802382a2008e573802387a2) (q (ReplayFast.packedGroup 6 0x2c2402cc17100b30a8c02cc3a900b3085402ccaed00b3087402ccb0900b30a7402cc05900d70274035c23700d72c1c035cae900d70f8c035c0b900d7059c035c67d00d708fc035c4f100d71f7c035caf300d705c4035c35100d713cc035caf500d7006c035c02700d71d7c035c03100d7351c035c75d00d73664035ce1300d71e0c035c7af00d7191c035c7b5008d0166157805988a2016619c83ce808f3a54023caff008f2c24023c4f3008f376c023cdb5008f0854023cd17008f2bb4023caf3008f05e4023c2fb008f2bd4023c6cb008f1314023cdab008f1a6c023c6b7008f34f4023c321008f369c023c695008f1ad4023c247008f13c4023cae9008f0374023cf79008f1704023c237008f3da4023c68d008f0874023c34d008f0f1c023c0b9008f1f7c023cf0b008f31e4023cafd008f09dc023c207008f039c023cb75008f347c023c059008f341c023cca3008f23a4023c04700d7190c035c93b0bbd00c6574803195da00c6583803195ce00c607c803195e600c603e8031907e00c60e9803195fa00c60c9803191ce00c603b8031923e00c62278031888600c60fc80318e7e00c60bb803180d600c61c68031806202fe11a80bf817e031a14ec3a90a2109de11b8277960e09de574827795fa09de48f82779b6a09de10a82779a2e09de576827795e609de0bc827785f609de584827789e609de57a82778d9609de69e8277864209de6d382778d2a09de6ed8277898a09de6d682778d3609de35b82778dae09de74a827795fe09de278827795d209de06e82779ef209de2e08277846e09de7b482778d1a09de10e8277869a09de1e38277817209de3ef82779e1609de63c827795fa09de103827781ce09de68f827780b209de6838277994609de4748277835a246a11bcb09046f08dc13bc29b15e508de1d4823784f608de05c823795d208de1c48237961208de11f82378cfa08de5738237842a20ba10ec749043b02e410ec7df043b087411bcad7046f0d6c11bc20d046f0d6411bc56305450876584821d8536087613b821d95ba0876584821d817208763a4821d8fbe087610a821d95da08761d4821d8a2a0876583821d95e60876259821d8892087657e821d89de0876278821d82e2087603b821d843a08de24b8237893208de0638236843b2c1c10ecaf3043b12cc10e4277961209de3a48277817209de3ef8277875209de13b829d8422145213bc0b904ef1f7c13bc74904ef2bcc13bc277053b158c14ec27105b50a6e1d4829b81720a6e17a829b8a220a6e0648af484fb0dac4ae40c986a2032600d80c98fa6032213dc4970a2109de1ac827786b60a8a0f8c23703e307c44aa41718ac605c212fc01b0e9d097663c825d95d20976348825d8c9609766da825d860609762db825d8fee183a0f2ce8903cb183c0f2c6e503cb0c0c0f2c34703cb0c4c0f2cf0f03cb094c0f2c1e50459095619785a6840f376c103c01f040f2bd4103c6cb040f00bc103cdab040f1ae4103c6a5040f1ad4103c5fd040f3984103c6d9040f2bf4103c549040f0004103ce67040f19fc103c1f5040f105c103c7eb040f21fc103ce5d040f0dcc103ce73040f06d410340dd98f2037657480dd8db6037606e8255862e095638586c084031fa4100c70704031524100ce5d040339cc100ce8f04030004100c8ad040308042cf421d8b7e0876273821d888e08761be821d86ee0876412823680b30d3402ccddb00b32bd402cc6cb00b300bc02ccdab00b31a6c02cc6b700b31b5c02cc01f00b31ae402cc6a500b30bec02ccd3d00b30c8402ccda700b31a5402cc6b500b317f402cce6100b31b6402ccb0900b30f1c02cce9500b32bfc02ccf0b00b331e402ccae900b3016410ec61f043b1fac10ec5ed043b234c10ec1f5043b088c10ecd1f043b155414e4215842a0872104c3510413006c104421d960e08761d4821d81720876288821d8846087600d8208842b0ea410ac0b9042b1f7c10ac66d042b134428842118f7220a2104c7df059d08060da888e83cb207c0f2c3011d09077e0b781df800e1a720ecc65715f9072e57481cb922e238207ecae901fb2c1c07ec91f01fb1ce407ec92b0b4502de07e80b7964602da0dcc4f30f59057e0c8821082b31a440acc64b02b336d40acc30302b3114c45940599e1601665848059869a01661e3805881f715d420740f995d203e614380f9809a1892075c0eb15d903de0ab82ba81d70a1c39340e795d2039e2bd8738816f03ec05bc0f9016f0e6405b40d995ce036633e80d98b5e12c2067c37d019f0a3c39c4077819e2ba202ec4f30a390156200805587f6015603b805580ba2c2a015c055005503561ca8af2819f1804067cb6f0a8103263a9874e80471b6c011c4710047341c011cd1f00470cdc011c8070047368c011c32b00470c0c011c64b00471aac011c7eb00470c4c011c25300470c04011c5b9004734fc011c3210047369c011c69500471ad4011c5fd00473974011c31d004739d4011ce8b00470c3c011cdab00471a6c011c6b700471b5c011c01f00471c3c011c6a500473984011c6d9004739dc011c00100470d9c011401595e2005600a80c989362c1a060c45f0edd02f634487a4817302e405ec3a90a2102e600a80b9960e02e624d8af0813b0ccc04ec41d013b149c24640718eea01c607284e680c7219c32d405995fa) (ReplayFast.packedGroup 6 0x345c007caed001f0ea4007cf0b001f3de4007cb07001f3dac007c389001f09ec007c20b001f1cb4007c7a5001f21cc007cdb3001f01ac007c517001f0d44007c01b001f0324007c525001f3664007caf5001f3774007c947001f2ba4007c5b7001f02e4007c67d001f2b9c007c04f001f0134007c541001f2bf4007ce67001f1784007c5eb001f1794007cc79001f0c5c007c0db001f042c007c1d5001f341c007cd1f001f34e4007c807001f368c007c691001f1aac007c7eb001f00bc007c2fb001f34f4007c321001f36b4007c69b001f1adc007c6d7001f1834007c343001f1a94007cda7001f1a54007c6b5001f17f4007ce61001f1b64007ce95001f2bfc007cf4b001f02e4007c67d001f2b9c007c667001f19fc007cae9001f0124007c287001f2444007c55f001f1fbc007c1ad001f0804007cca3001f1a34007c00f0cb501ae709806b801a01ae381806b9a8e01ae376806b9a6201ae017806b842a01ae68b806b95da01ae10e806b875201ae05c806b95d201ae583806b871201ae105806b84f601ae439806b85f601ae69e806b864201ae6d6806b8c1a01ae0b3806b8f4a01ae6d9806b8d3601ae1a1806b8d4a01ae7b5806b8e8e01ae39d806b98f201ae02c806b8b6e01ae18b806b8cce01ae33f806b806201ae3f4806b9e9601ae3ef806b9e1601ae7bc806b837201ae3d6806b8cb601ae06d806b8d1a01ae085806b8e0e01ae0ea806b9a0e01ae68f806b9a7201ae403806b9b5201ae34a806b867e01ae36b806b80d601f6574807d871201f6396807d9d2a01f657f807d8a2201f63e2807d91ba01f6244807d819201f657e807d9cce01f66cc807d87ca01f66ee807d80ee01f63c8807d9df601f62f0807d8bca01f63fd841680d70874035c00d00d70ea4035c0b900d72ba4035cb0700d70e24035c20b00d7059c035c21500d709ec035c7a500d736cc035c70300d7351c035c6ed00d734c4035c02f00d7345c035caed00d721cc035c2fb00d734f4035c32100d736b4035c69b00d731e4035c05900d716dc035c31700d71f7c035c7ad00d7036c035c10b00d70754035cd0700d7347c035cd3900d7201c035cda900d71a54035c33f00d71b5c035c66700d719fc035c03100d71fa4035cf4b00d73de4035cf6b00d706e4035c65b00d71a34035c70700d70dac035c60d00d70d0c035c6a500d71cb4035caff00d71d1c035c73b00d719f4035cae700d71ea4035cafd00d7399c035c07700d71e44035c5e100d71794035c7fb00d71774035c5e900d70ea4035c7a900d7399c035cafd00d702e4035c38900d71cb4035ce9500d72bfc035c7f500d73c2c035c51100d70f4c035c8dd00d71244035c35100d70324035cd9900d7009c035c4cb00d73774035c41700d71e54035c77100d73bec035c87100d7258c035c3bf00d7034c035c547016d00361d4800d801a1452007c2fb001f34f4007c321001f369c007c317001f036c007c10b001f0754007cd07001f347c007cd39001f201c007cda3001f1a5c007c6b5001f17f4007ce5d001f39cc007c8d5001f183c007c303001f0c4c007c253001f0c04007ce8b001f1b94007c609001f36ac007c6a1001f1adc007c247001f1524007ce8f001f1b9c007c01f001f1ae4007c00b001f3984007c6d9001f02e4007c667001f19fc007c7e9001f3d2c007c67d001f0f1c007c0ff001f0444007c201001f1c14007c68d001f3c3c007c6bb001f3dec007c5f7001f0934007c6e3001f1d6c007c87f001f1fec007cf0d001f0dcc007c213001f0d14007c1b5001f003c117400d8062003602c800d8fea003610e800d8172003633e800d95ce00363ef800d82ce003610a800d95da00361d4800d95d200361b5800d842200363c1800d95a6003608e800d960e003603e800d87120036393800d81d60036105800d8336003601f800d85460036006806b809201ae1be806b80ea01ae200806b80aa01ae0b9806b813e01ae033806b81ae040202cc05900d72bcc035c03100d70874035c0b900d70854035c3a900d71454035c16700d72bb4035cae900d701ac05fcb07017f2b4c05fc511017f1f1405fc351017f03f457e405995e601660188059843a01660b38059842a01661d4805981720166574805980b202fe08e80bf854602fe2b180bf8a2a01f63ef807d905201f6569807d960e01ae1c4806b84f602f202cc03100b302e402cc7df008f21341ac4031961200c614d80318062011e5798047846e011e58380478752011e5848047847e011e05c80478cfa011e573804782ce011e10a804795da011e07c809a80630ea4018c51500632bcc018c23700632c1c018cb0900630874018c0b900631f7c018c21500632bb4018c3a9006313cc018c4f1006305c4018caf500630a74018c3510063006c018c02700631d7c018c05900630474018c78300631ebc018c64700631ed4018c031008f1144023c339008f0f3c023c48d008f076c023c403008f147c0354031823a00c67098031817200c65748031842a00c60b380318cfa00c610e8031961200c61d48031847e00c611b803189e200c61a8803189e600c657a8031803600c601380318ebe00c601880479a8e011e3ae80479b32011e583804795fa011e48f8047808e01f6199807d891a01f628f807d8a4e01f6201806b810e262202cc0b900b31f7c02ccaf300b3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6e61d2851482ff05fc57541b5960e06d629c81b590c619220c7c00d031f2bac0c7c741084d062e57f818b874a194a070c31701c311c4070c5b901c334f4070c32101c3369c070c69501c31ad4070c5fd01c3341c070cd1f01c334e4070c80701c3368c070c69101c31aac070c7eb01c33974070c02f01c336ac070c69b01c31adc070c6d701c3007c070c6b901c31a94070ce6101c31b64070c0bd01c30004070c2c701c321ac070c0e111d9060609280e282ff18cc31d41738ce22272092c00d024b2bac092c49b024b25b428841018c6e0406080854e818b2bac062cae7018b16ac062c0c5024b040426a403b83a200ee38c803b8e4600ee01d81258392049207fc54101ff03fc39c411195d20446006811195d6044642b81118b5204462b88111807a04462a781118a8203fe09b80fe82031504080c7390203238c07fc18b0f2503f632b80fd95fa03f619c848881d72ca41b240e38fc6038e3ef80dd81722baa06dcaad1df9035e339848881932bcc064cb090193032411d40d58ac603562c380d5961203563fa80d58b1603563f680d5816a03562f3851281a70ccc24a40c983c6225a062caeb018b16ac31b40bf8b52153a05ece610f3902de1cb8464811713e425f407d819601f6466848c80eb003457b406b830201ae0c7860280cf13bc28d4059944216b202aca43153101262b8804980a22b9a021c3510087006c013400d801a010e1d48514801b0124006c0b9001b2ba4006c00d0087010c02ac97900ab015402ccaed00b3013c02cc91900b32b7c02cc05900cf1274033c35100cf143c033c4dd00cf0324033c49100cf082c033caf500cf13cc033cb0900cf017c2e84059809201663dc8059817201665748059801a016602180599232016656f805987520166461805988460166064805995ea0166279805984fa0166584805994ae016650d8a9880930154024caed00932bcc024cae900930034024c043009325e4024c04f00932464024cadf00930164024c49d00931374024c19300930314024405980aa0166576805995e6016605c805995d201660068059808601664bc8059809e016648c805995be01661d480599186016621180598036016626e80598fbe01661068059804e016620680598f6601663d88059832e01660bb8059892e016625180598ad60166412853480ab02e402ac209093901265768049850e0126254804982ee012610583a88087010c024c5150751010e00680438086012656c8049960e01265748049817201261b5804980aa0126576804980b20126226804980ce012657980498fea0126035804989160126485804991fe01262a8804988be012624880498a3e0122035caed00d72c1c035c44d00d70a1c035c49d00d7143c035c49100d7082c02f406780aa019e5768067960e019e02c8067889a019e006806795d2019e05c806780ce01ae313806b892e01ae05e806b85521f7a033caed00cf1134033c28700cf18e4033c49d00cf03d402f4059801a0166021805995b2016605c805980b2019e3fa820c80b32c1c02cc05500b32bb402cc00d00b3010c02ccad900b32ba402cc0b900b32bcc02cc8c300b30d4402cc01b00b3125c02cc05900cf245c033cafd00cf115c033c7df00cf0834033c2a900cf0344033c7b300cf2b9c033c1770d01016658380599186016624c8059892e0166579805980aa01665768059801a0166021805995b2016605c80598fbe01661068059852201662b180598f6601663d8805995ea016641281f080ab02e402ac8c30411010e58480438536010e021805595e6015602a805995da01665848059960e0166259805984e2016605c805981de01662268059918a01662df80598a620166467805985520166062805980b2019e3e9808a80b3125c02cc01b00b30d4402cc4ef00b313cc02cc17700b32bd402cc2d700b31f4c3a74055960e01565798055961201562598055801a01560e5805595fa015633180548087010c2ce405581720822021c00d008702e4021c04300ab230c02ac0c900ab2bd402ac4f300ab2c2402acad901c5012636180d480872c1c021cae900870034021c0b900872bcc021c7df00871944021c3890087010c024c49700930824024c4d10093059c05e4043960e010e05c804395d2010e00680438ca2010e1c48043897a010e24483f4807f1694018c7c70a35003605c800d801a00c63ef8031801e00c61d48510801f0d44007c01b0e6900361d4800d81720036574800d8062003602c800d801a003e007803f823a00fe40e803f807e010e5838043863e010e21185d0807f003401fc00f007f047401fc701007f00c401fc059007f1fd401fc21d007f02e401fc67d007f2b9c01fc7df007f059c01fc215007f2bb401fc3a9007f2ba401fc389007f09ec01fc727007f1ea401fc20b007f1cb401fc2a3007f066c01fc04f007f012401fc043007f03e401fc287007f2bf401fc7a5007f01d401fc17f007f00fc02ac37d00ab244402ac4e500ab100402ac8f300ab117c02ac05500cf0354033c0f100cf1264033c06700d706b4035c8930511003e018800f80b2003e3fa800f8172003e3ef800f801e01ae5698784801f384c007c00d001f1bb4007cd31001f1c0c007cd47001f1c04007c747001f2ba4007c059001f00c4007c21d001f02e4007c7df001f059c007c215001f) (ReplayFast.packedGroup 6 0xa67098029805201964938065924a01961e3806580320196032809b874a026e1a6809b83fa026e439809b813607460ff81d18176074606181d18b12074621081d180c2074617d81d195e607466d981d188e2074620181d195ea07466ed81d19a5e07462db81d19a0e074630d81d1898a074669e81d1860a074668f81d18656074619b81d18c1a074618381d18616074638781d19b5207466d281d19b5a074635281d18d42074634a81d18d22074635b81d18d6a074635581d18dae07462fe81d18fd607463c881d185fa074672e81d1846a07462678236815f2ba4057caed015f247c057cafd015f1144396402d95d200b6006802d8e8200b6576802d8e9200b6071802d805a02be57980af815e074614181d19612074656981d183a20a2606882898e6a0a26573828982ce0a220e8c74903a31d040e8caed03a300b40e8caf303a302bc0e8caf103a30d440e8c1d10537110c14dc58f0537146c037402d818a00b6016829b86a2134a016c45d005b0314016c00d005b1d24016c0e3005b1cd4016c74f005b1bfc016c64f005b1804016c795005b1cb4016c0d700590a2607c82898dfe0a260c982898c6e0a262a7828988a20a26495828981fe0a265b78afc815f038c057c749015f1d04057caed015f0034057c0c5015f2ba4057c289015f02bc14dc88305372bf414dc91f05370a1c04d42918e820a46576829188ba0a460cc829184fe065e569819685132bac144cae90513059c144c14105132b9c144c5a905130404144c5730ddd07f657681fd827e0af2032c1fd00cb019415e4283924e0a0a13ec0c504fb003413ec74104fb2bb413ec74904fb038c13e4283925217d213ecaeb04fb16cc13ecae904fb18dc13ec94504fb224413ec88d04fb1cb413ec44f04fb114413ecafd04fb01dc13ec91f04fb209c13ec1910e9503163a480c595fe031600680c595d203163a080c595da031607180c58506031657880c584fa03160b380c58eca031657380c5818a0a262b9828995fa0a26228848884fb2ba413ecaff04fb003413ecaeb04fb0a2413ec28304fb2bc413ec18104fb2c1c13ec93b04fb251413ec5b304fb1d0413ecaed04fb038c13ec4d504fb0bdc13ec04f04fb064c13ec45104fb2bf413ec57304fb01dc13ec91f04fb2b9c13ec59704fb209c13ec19904fb2bcc13ec27f04fb102413ecad304f90a26006828995d60a2657f82898b660a26071863684fb2c2413ec74904fb09f401442838e820a0e5768283801a0a0e575828381c60a0e574828389aa0a0e2d982838c6e0a0e07f8283809e0a0e49d8283928a0a0e3a4828389120a0e339828388860a0e2288283960e0a0e57e8283923e0a0e03b828381b20a0e4bb8283904e0a0e0cc828395e60a0e13f828388120a0e569828380522c2213ec74104fb2bb413ec4430cf106be0fb81ab835606be0d783ee84f712fc13dc1c9002909de1de8b0881c3114c070cd1501c100de01b8b06849b366c126c01b1b310926645824990da322211dc317047711c411dcd070477347c11dcd39047716ec11dc1b30477235411dc8d915e908de72f82379cae08de73b8850846b39d411ace73046b259472b421d940a164a106c3c7041b253c58441d18e9212220cbc067161103de1cd851c81bf0ec406fc36b0a2d019e579806780ce037e03a80df823a1052033cae900cf2bcc033c21d00cf0834033c23500cf2b74033caeb00cf0744033cad300cf019c06fc0df01ef16cc07bc5a901ef0e1407bcaff01ef2b9c07bc62901ef03dc0cbcafd032f03e40cbc54d032f05dc0cb41d18a22074611a81d18a32074627981d195ea07461d881d195d607463eb863680cf019c0e8c4ef03a3119c0e8c28303a30f7424640df846a037e0b380df95e6037e10e80df841a037e56e80df846e037e57880df81be074639a81d194f6074653e81d183a208ee244823b867208ee3ff823b95fa08ee573823b8a9a109211bcaeb046f059c11bc151046f2b9c11bc5a9046f038c11bc96d046f040411bc067109108d647d8af2845f16cc27f421d843a08be2268b06843b2bcc10ec21d045f2bdc117c271053d0896575822583ee089649c86a8843b2bcc10ec443043b2b4c10ecadd043b114410ec437043b0874112cafd044b2bcc112cae9044b247c112c509044b2b9c112c54d044b03e4204421d885a08760fc821d80520876033821d89de08761ee8282841b16fc58341f183da085a00ac01503e3038c0f8c3a903e325b45754015960e005656980159612005611f801595fe005621080158352005628880158a2a005657a80158036005600a81f1894e07c625281f195d607c63eb81f195d207c610e81f1845e07c657381f182b607c60f8820d8b6608320f8cb0703e304cc0f8c12b03e304c40f8c22503e324240f8c21903e3083c0f8c1ed03e108be574822f95d608be01e822f8b5608be4828072843b2bac10ec7d7043b1d0410ec111043b16cc10ecae7043b071410ec227043b07e410ec1ef043b089410641ef83e607be48481ee838b200c0e2c36d038b10a40e2c1c5083107be0f788a6842b094c10ac33b10f9084e253821387420e2a106caeb041b1f5c039420788de081e21a849283172bfc0c5c32f031508063428201849208067a5820187aa1d6a0f8c7f11009076e48f850883ab0e1428841d188ce12420e4c3a50a29)) (q (ReplayFast.packedGroup 6 0x23cc036c37d00db033c036c2870e4d00c60718031804a00c65788031855200c6006803195d600c6018806d8c6e01b62d9806d89a62bfa018c0e300630094018c167006317c439a402580160096583818080170034005caeb0017038c005c0290017002c012c167004b2ba4012c02500631cd4018c15100632b9c018c5a90063215c018c10100630ec4018c515006300c4036c82900db0844036c7b300db21245794031801600c6574803181c600c60b38031804a00c639a803182a200c65738031801a00c657580318b5200c608080318ae600c657e803188a200c6027803190ae00c61d88031822200c656e8030804b0d44012c00d004b038c012c5f1004b18dc0ea400b801a002e575800b8016009608d8025804a01b639c806d809e01b606b806d8a7201b60c0806d85a61c9a012c00d004b2bac012c0e3004b2ba4012c96d004b002c012c029004b20a4012c11b004b0df4012c905004b244c012c91f004b00fc012c919004b100c012cafd004b1144012c855004b18dc012c54f004b193c012c1a5004b03fc012c74f004b07dc012c0d9004b013c012c003004b0444012c2e9004b0bac012cae7004b0ab4012c093004b0354012c7b103e5002e08d800b95d2002e006800b95d6002e071800b95be002e569800b9612002e4b6800b801600961be8025920a00964898025923e009601f80258806009657e802588a2009642a80258c6e009642380258a9e00963278025834a009657a80258e9e00960fb802584260096001858680170034005caeb0017038c005cadf00172ba4005c96d00172b4c005cb0900173de4005cf0b00172b74005c11b00171804005c7390017026c005c45d00171774005c02d00172bfc005c3330017029c005c74f00170494005c51500171084005cf6900170274005c34d00171444005cc7900172ba4005c5b700170034005caeb00172bd4005c61b0017042c005c0e300171ee4005c02900171804005c73900172bfc005c3330017029c005c36b00171d84005c6df00171b4c005c18300171854005c6cb0017376c005c48d001711e4005c4770017249c005cca100170c5c005c47100171784005c04f001725b4005c3c700170934005c01f001724a4005c42d001721cc005cd070017127c005c06d0017047c005c1170017035c005c7c500171314005cd3d00171cfc005cafd0017399c005cdab00172354005c7a700171424005c57f0017039c005c5d900171ae4005cd21001736cc005cae700170064005cd1700170af4005cd3900171a6c005c58d001705b4005c16900170c2c005c6b700170094005cda70017002c062c1d3018b1a54062c78f018b351c062c6b5018b07d4062c247018b090406240a78f2a029e13780a781ae1cfa04dc00d01372bac04dc7390137013c04dc0e3013725b404dcad301372c2404dcadd0137046c04dc02901372bcc04dc197013705c404dc14101372bc404dc2d301371cd404dc2bd0137026c053c0a7033903be2a780ef89aa154a04dc16b01372c2404dc177013710b404dc009013703bc04dc48d01370dcc04dc38d0137135c04dc3390137026c39f414180520506071814195e605060b88141809e05060928141894a050611f814182ee050615e8141802a050636281418666050639f8141891a05061c682e68237003408dcaeb0237038c08dc351023714444b640d988a2036657580d98d1603660c980d995ce036602780d98b52195206bc04f01af113c06bc6c50325031611982f88167046c57f40af86a2146a04dc9b915f900c624880318c9a1452014cae9005300a4018c0310137003404dcaeb0137038c04dc33901370ccc04dcafd01372bfc04dcb6f0137240c04dc911013716cc032c8270a8100fe48f87c880631d04018caed00631ce4018c04f00631804018c031007f2bc401fc029007f003401fcaeb007f2ba401fc0e3007f0ce401fc333007f060401fcafd007f2bfc01fcb07007f142401fc5b3007f135401fcae7007f18dc01fc10d007f054401fc40b007f064c01fc199007f113c01fc291007f0d4439f4031805200c6006803195d600c657480318e8200c657680318e9200c60718031850e00c6300803180ca00c604d803195fe00c62d9803189aa00c631b8031821a00c61d88031881600c619c8031833200c657e803181b200c6018803f807e02be1a880af855202be0c980af889e02be339873e807f2bcc01fcaed007f065c01fcb07007f113401f40318e8200c6576803180ca00c65798031801a00c65758031813600c657f803181c600c657480318b6600c631b8031805200c63a48031867200c657e803181b200c6300803189aa00c60868031881600c60cc8031876200c6143803184fe00c60c98031855200c60ab8031828200c601880af8e8202be0598aec813700a41994065801a019657480658c020196014806581c601962f480658bba0196016806595fe0cca016caeb005b16cc4b740298e9200a6014802d81ae2c1a014c0c5005300a4016c35109a500a63a480298e8200a60068029818a00a6574802995da00a60168029815e00a657580298e7200a60278029891200a6228802995fa00a6284802995ce00a673380298ce600a67b48029888600a6227802984fa00a6650802998f200a668b8029925600a61ed802995be00a640e8029961200a67bc80299e16) (ReplayFast.packedGroup 6 0x138c135c28104d72c24135c1c704d7295c135c9bf04d70a14135c35304d725d4135c04d04d7244c135c76f04d72b9c135c59704d716a4135c1ab04d718fc135c1a104d7068c135421181c6080a0a0c08b02830d440a0c13b02832c1c0a0c9cb0283243429c408b95d2022e09d808b960e022e071808b806e022e576808b8292022e14f808b8406022e271808b8502022e579808b9612022e52b808b959e022e408808b95fa022e46d808b8282022e3b5808b8eee022e108808b8e52022a0a0c1490283085c0a0c2450a3104ee071813b806e04ee576813b829204ee14f813b827605062368141848a12fa09dc0e302772bdc09dc4fd02771f9409dcaeb0239022e48983a6806f038c01bcaf7006f0b6c01bc263006f09a401bcaf3006f2c2401bc08b006f0d4401bc49b006f071c01bc03702772e84583408b81c6022e57b808b95d2022e16d808b84c6022e579808b84d2022e584808b811604ee16e813b960e04ee4e6813b838e04ee241813b8eee04ee269813b95fe04ee05c813b95d604ee09c813b95e604ee584813b94ae04ee567813b850204ee10b813b85ae04ee0f6813b848a04ee347813b8b9204ee28d813b8b2e04ee1d8813b834e04ee0d5813b9402050200ec6cd003b2b9c00ec699003b007409d42dd85b60b7604582dd85ba0b7e23682df848a12fa16ec8dd05b905060a0863e85bb0ea416ecaeb0fc90b6635582d885b7038c14f408b8286022e0ae808b85b6022e583808b8936022e04582dd83f20b7616e82df86fa01c216ec15b05bb17ec57342db82920b6e0ad82db95ce0b6e4e682db95d2225216cc0dd1bb90b5e2b382d7842e0b5e0f6875481d3064c074c0e9057903860708aec859f2b4c167c181160d05a60b48aec84db347c136cd2104db345c136c45311a9093e3c08af0842b206414f40dd8fb203763ee80dc823700bc08dc6db023711c408dc10b0237095c08dc24f023734f408dc321023736b408dc26d0237348408dcd390237201c08dcda902371a8408dc6b702371b5c08dc60d02371ae408dc6a50237183c08dc3030237369408dc69702371ad408dc5fd0237398408dc6d9023702f408dc11b042b0854167c26d059f183c167c303059f0c4c167c503059f114c6da41e1878e078678581e08577059c15dc0770577150415dc25b15f90ae657482b995e20ae63a782b9916a1802146c38d051b12cc1a9428395d60a0e3f28283894a085a130c73904c3142c2a040b58ea607c202bcae900af1174146400d80ae0036005800d801a060202bcaf100af002c02bcaed00af0824148400d95da003615c800d836a0036583800d8a9a003657e800d82220036573800d801a015e575805795d2015e1be80579232015e01f805786c2015e489805792da015e201805795d6015e4b6805782f6015e01480579052015e583805792f6015e32480578c52015e2a180578a9e015e4238057871a015e436805795ea015e02b80b58b1602d61418b0880af00a402bc51300af098402bc7b900af1ec402bc057016b02d415dc90913090ae658382b995da0ae62a682b995fa0ae600682b995d60ae64b682b98be218aa12dc04f04b50ade0058af684bf0d4412f42af95da0abe027819c85572bb4155c57f0ba90a761d8896a84ff0d4413f429b880a2bc2148c06f0a2100ee363803b80761b3a144c01509a50a0e279843884ff0df4463427d89be0f6a092c351024901d603a827d801a09f608e873c846b397411a425b8d7a096e4af8aec81cb039457442478052109a088c0e30221055e096815684832b9c120cafd048320ec15c40e581ca10c203dc07b15d908ce1ce8aec8463273445c419d833a2bb20f7c1ef15e105ce0b98aec838f08c458341b7836e071a108c5d1160d07fe2d28aec83fb0df41c041e58ac625fa0c7c18f15ed011e0238af680ff27e403f41db86a223420e8c37d09b5070e18b88e882af04c40ab41ad88a606b64398aec832f16e40cbc583093d060e13981838fda0a7a0b8cafd02e3399c0b8c85b0d2505b60b3816d82a205b6573816d8b5205b63e0854e82d315cc0b4c355087905660e1815985fe07920abc70b02af092457541418bca05062f0859a824b006c3ac4033806618fa01bcb07006f295c01b411b84ae046e496815882272b9c089c67b0227210c4ab410195da040657481018326040627286ea81fb076c57440e7809e039e2da8aec81b32bdc06cc271053d035657480d595da035648f80d593aa03562bf80d58e7e03563058564818b013c37040a795da029e22680fc813b1a1c04ec349013b0c6412d4097812e10aa04dc1810137134c00a406d8fae01b63e980dc8063110c4ba402788b62b9a005c0e300170034005caeb0017002c013cb07004f0094013c031004f01b4013c351004f0b4c013c0d1004f2b9c013c0270137259c393402780da009e0058027960e009e24b80278932009e006802795d6009e0718027889a009e574802792da009e012802786a2009e068802795ce009e578802792e2009e33f802785a6009e013809b8062026e393809b8d16026e027809b850e026e57e809b8a82026e1be809b9206026e488809b89ca026e089809b904e026e0fb809b8e26026e0d6809b895a026e069809b8666026e201809b8a5e026e28a809b9612026e56b809b876e11fa036c03100db002c036cb0700db))) (q (q (ReplayFast.packedGroup 6 0x3ec127406d802201b6576800a802300440144069876201a61b5851480cb0df4032c35100cb0e34032ca6d09cd018603a80618c6e018638a873480230044030c06d00c306d4030c82900c3026c030c51100c32bc40374011859a004603a801180220186573806182860186578806189360186583806180da01865748061807a01862b88061920a018648980618b520192008c14300232bc4008c15b0023126c008cb070023129c008c199002302c4008c35100230044030c06d00c306d4030c82900c30b94030c27b00c30054030c2cf00c310cc030c50f00c3020c030cb0900c30ccc030c00b00c3074c030c86500c3163c030c48d00c3100c030c06900c30184104c1ef041314a4104c51f04130df4104c23d04130dbc104c23315f9050e166814386a2050e00d82d2802301b4008c1b500230664008c829002300440a1c143160d06d640a81b584e606d603681b5801a0a8a0ccc199036b06d4104cb0704130604104caf104131dd410441b5836a09fe036827f8a9a09fe57e827f859209fe172827f84e609fe00682a2836b2b740dac2c9036b153457e4199833206d614781b5960e06d656e81b5859206d62a68afc833301d40ccc2cd033306d40ccc37d033309fc0cccaff03330a3c0cccb07033327340ccc769033314e40ccc06d033318040ccc19905f3058c2d9427f836a09fe147827f960e09fe4e6827f84fe134a0dac489036b0a3c0dac37d036b06d417cc35105f30f9c28842f5939a0bd6431848885cf0a2c24842e595ba0c9a147c37d051f0a3c39c406d80da0b9657a82e5859a0b963f082df803a2bc216ec4f30a310b6e56b82db96120b6e27981c8827b2bb409ec2bd027b12a409ec43b02790b6603a8ca0859b2bac03a425d85f60976304825d9a7a0976190825d9b5a09766d4825d8d42097635b825d8dae0976306825d8d720976352825d8f1e09766d1825d8d2e097612e848e81830df4060c5f901810a162f78aec8503094c140428381c61482140c70705030274140cf4305033d04140c325050311f4161427d86fa09f2135c0dd04d7199c18d4255871a095652b84e8848f1e54123c78b07650126027804980922bb2092c351024b2bc4092c675024b0d7c092cb87024908ee1d282548437116410dc8350437196c10dc01904370b34346421181ba18d20f0c3c50cb506ce57881b38902171206dc0db1e8506c619081b18a960c2a0aec3770a01050e22681438896050e576814383962bf20a0c3d915cd03de27d80f6817f02fc575413b848e2bda08ecaf7023b09a414f40ed9d1603b61a580ed9e1603b62cf80ed83c203b62288e6681970c2c065c6cb1a7102e601981f681432bf4050c37b0143115c42a408b91322b9a03ec73900fb21d42a04037810200de04180378a9e00de5738037890e03fa019c8ab15e10076071801d84060076579801d89c60076584801d806e0076019801d80fa0076045801d86a2007624d801d803a028646b8ae88117038c045caf701171cf4045c08b01432bac08e408b81c6022e288808b80fa022e39e808b82760fb203ec0e300fb0a7c03ec73d00fb057403ec4a500fb144403ec51900fb091403e403781c600de14f80378e7a00de5838037893600de46e8037897e00de1228037806e022e0ae807d843601f60768282806f2c1c01bc8dd006f126c01bc0e3006f1cf401bc30d006f0fb401bc13b15d500ce07180338e7a00ce0088033861a00ce5758033806600de00e8037893600de46e803787da04ea019c0e300670c34019c29f00670574019c4a500671464019c24505050076071801d9c2a00760d9801d806e0076101801d95e60076186801d9942007663c801d95d200762db801d862e0076238801d832e0076262801d9a7a0076045801d95da0076229801d95d6007668a801d84760076185801d9b5a0076306801d9b66007634d801d86860076352801d903600767b4801d89c60076584801d94ae007614f801d8172007639f801d921a00761b0801d9226007601f801d9cd20076124801d81960076085801d8362007646a801d8c0e00766d4801d8d2a007619f801d8dae00763c8801d8276007600d801d849a00766d1801d8d22007619e801d85b200762fe801d8fd60076019801d86d2007628a801d83f20076122801d82860076050801d8e120076388801d91be007600e81d28067038c019c03700670c34019caeb006704ec019c0cb006706c4019cf0b0067138c019c73d00673d2c019cf7900670ec4019c3a500670f7c019c3a100672bfc019ce9500673bec019c50f006700cc03ec1f900fb01f40a0c62309ed00ce575803383d200ce2d9803381ba00ca09dc0370277146409dc58f02771f9431640b9806e02e607180b981721cf2045c0e301171cf4045c08b027700dc09dc4a50277110c09dc51102770fb4244408b81c6022e01b808b8e7a022e3e2808b95fa022e486808b8292022e101808b95e6022e271808b9612022e52b808b811604ee39f80b986a202e63bb80b9830a02e628c80b98c5a02e61f6858e8117035c39c403781c600de09d8037960e00de01b808b959e022e2718b08806f022c01bc0e3006f2bdc01bc03701732bb405cc01b017302e40a0caeb028312940a0c351028304ec0a0cb07028305240a0c14104232bf4108c8db04230844135caf304d72ba4135c29f04d7) (ReplayFast.packedGroup 6 0xb3218cc55b05990c562d982cc80a701d4029416380ea058a039c07500e50c3e03a8636861b254c166430b80ea1bd2183c94b05990c1647c82cc85fb01d43de42f980ea1aa213ac07504e90bb630d82cc82ab055416642e791520b32169c07510dd0b3e03a88568593215416642c585b20caa15dc2d908f50a9603a864e851f0b4c16642618c820b3212dc6290599090e31982cc848301d426a420b896e0b320ffc945059907c603a863c83a7102c16641b58b660b320cfc93f0599061e49c82cc82df2504166415b85a60b320a7c5a90599052e16282cc827b2dc416641378fb60b32092c7e50599042630982cc81ff186416640f18c220b32074c0750a9d039603a8636813b01d431f408b8dce0272035cae900d7165c2a0406583e22bc2020c37f0e7100de300803780ca1732007c2cd001f01d4007c00f006f113401bc491006f00dc020c04100d72bfc035c06b01170ec4045c945011724ec045c5110117082c045c83f011703c4045cafd01171354045c25f011701f4045c0ff0117013c02f406b80ea01ae0ad806b8c6e03c2020c44d0e5900de0368037853e00de139803795e200de1738037893600de0a4803788da00de0f68037827a00de074806a801f01d4007c16f001f003c01bc4d5006f022c01bc351006f039401bc0370083053c020c49b008304945784037859a00de007803781ca00de5b9803795d200de57e8037806e01060b38041829612c201bc075006f003c01bc0e5006f01b401bc16f006f135401bcafd006f03fc01bc29f006f00dc020c04f0e4d00de166803780ea00de49d803796e600de574803784e600de130803795e600de138803784c600de57a803780e600de020803786d600da07fcae901ff15fc07f40e580ea03960b780e5801e03960ad8636811701d4045c16f0117003c045c08b01cb056c31b408b87621442007c16f001f01b4007c29f001f09cc007c00f01172bc4045c2e70117126c045c149011711b4045c1ed011701ac045c3b10a2101ae03a806b8c6e01ae09b806b8df61d82007caff001f134c007caff001f067c007c3b1001f1454007c497001f0d44007c16f001f0394007c08b001f2bcc007c14f001d00de01b806b80d6042649a8602806f01ac01bc1870765003e03a800f95d2003e01b800f801e04260e981098e2a04263368109821206d62a781b5836a03fa0d1c2bb001d067e24d819f86a2067e030816f859a05be09e816f95e21f9209ec01d027b2bd406e4125801e049612d80fe81e71634079c2410629022e166808b89a6022e418808b86a2022e154808b8afa022e32c808a81e30b343f240e580ea039607980e58876039605680e5814a039603680e5853e039613980e595d2039607280f186fa03c60ff80f18eea03c61c680f1895e03c625c80f1951203c648980f1961203c609e80f1835603c607881258c7e0496269812582b62bfa078c0df01e3068414740e987621442072c0f301cb10ec072c0e901cb052c072cae701cb0394078c8e509d903a621d80e981d203c607882ce81d310ec074c4ed01d30a1c074c0cf01d103ce24d80f395e203ce0b780f395ce03ce09280f395ea03ce079819f859a067e03a819f8fca2292092c2cd024b126c092caf1024b05bc092cae7024b0d44092c7db024b1284092c2cd024b126c092caf1024b1f6c092c0ab024b0294092c125033f05dc0cfcaf3033f1d4c12f41258936049621d8125824a066a0b7c49b02df2bc40b7c43b02df02ac0b7c0a502df052c0b7c16f033f2bd40cfc1a3033f2bcc0cfc177033f12e40cfc19f04870134121cae904872bf4121c4e5059d068e16681a38fb6068e3a9825e82df126c0b7c0f302df0d440b7c2cd02df2bc40b7c7e500c104de5788137893604de0a48137842e04de121813785ca04de04081d281e701b4079c29f01e70ec4079c0f3026f2bc409bc49b026f052409bc8cb042d03ce0b780f395fe03ce2f880f3876203ce03680f3853e03ce13180f384e603ce21d80f3834603ce17c80f3859203ce09b80f3849603ce46e80f3811603ce0a580f395d203ce39c80f395ce03ce02780f3909e03ce2b980f381e60a9657e82a586f60bb20d1c0a5034710ec0d1c06d034704740d1cb09034705bc0d1caff034717c40d1c3b103470a7c0d1c26303472bcc0d1c273034702b40d1c1a3054b0684152c8dd054b1454152c28f054b092c152c38d054b117c152ca57054b022c152c449054b0df4152cae9054b052c152c2a515f90be608e82f9827a2c22045c2cd0117074c045c08301171f94045416f859a05be036816f853e05be131816f84e605be08e816f961205be4a2816f927604f6579813d95d204f62cb813d887604f6055813d814a04f64bb813d8a8204f6027813d818204f6359813d82de04f2173c36b05cf2bc4173c49b0a310b9603a82e584ea0b9631b82e5803a2bd2167c287033d0b261d88514851f1dc4147c3b305cd08be166822f95fe08be4fb822e84ff01b414f427b81b22bca11ec307047b1b2c307400d81c60032119c0e3046708f4119c00d046508f6166813a8467038c119c46104672bb4005420980162bb20ffc37d03ff13b40ffc4e703ff115c31241b5890e06d602781b583fe2b9a0ccc37d03330d440ccc44d03332a0c3ba415b8b660b320a1c3a10287129c288410d8242043608685c88163)) (q (ReplayFast.packedGroup 6 0x24343ba42a580260032018c0310579078638281e19e1e07867a581e18602078604881e19d0a078622c81e0847b1b3c11ec23d0ba905564b4815481f72c1c07dc45d01f70a9407d41b3824a06ce00d83348237035c1ed41119226090a025cd1f1a7d00560d280e88023012c008c0150023004439e404b809604460678111960e04461f4811188460a3a025c0cf00970df4025c2f500970b34025c3db00972c24025c0150097006c025c66d00970494025c01100971444025c2dd00970fa4025caf50097012c088caf302231d4c3c340118022003200ac0cf002b2c1c00ac0150223153457e4015819e005657b8015801a00565838015846600565698015961200560098015802a0446573811181c604460c5811184820446147811186a20446088811b95ea046e08d81b285eb033c17acb0705eb113c17a42ab95fa0aae1bd82aa86bb2e0c38d435b820616321a6c6d9069b1e441a6c9651cbd0d2612180e881871a54061c697018736cc061cda5018705e406142b18bbe2ba2155cafd0557115c429428983162bf20bfc0dd02ff06d40bf418196120606134818085071a34141c0e10e0d09ae1588844838b06d40e2c0dd0389097e12f826b8f6a0902130c6cf047b206c11ecb07047b089c11ec6b1047b113c11ec775047b0df439c422786a2089e24d828e841f07cc107c9091111081e252851080d72ba4035c06b040f244c39c418f95e2063e18d818f9486063e22e818f8be20be20c6c4c715ed0606279836280c30ec4030411b81c6046e3da811b8f0600a2088c3510cd503f61e380fd8fde2c2205dc0130019026e0f8809b876203ba012c909041d004e012801380da004e0c08013960e004e071801395da004e0148013808e004e5848012810b113c042c18d126d005605d826c80270604009c0fd002708cc009c09b00270054009cadd00272b7c009c4a700271294009c01b002710cc009c33300270724009c3a50027081c009c4ef0027004c042c1f9010b0214088c1ef02232b9c08840fd8a9a2bf2064cf4b01930d34064c7e9019314dc03140bb95ba02ee53e80bb81fa02ee2fd80bb95fa02ee3e28aec816716ec11e4091860208b2006c00b0019005e57880178cfa1cd2006caed001b003400bcaf1002f19b400bc0e3002f1cd400bc06f002f0d44288400d95da00360068017831e005e0c0801795da005e00a80178666005e0598017945a005e246801795da005e05d80178302005e00a8017874a005e583801795a6005e58480178166005e28a80178222005e63c801795d2005e28f80178a52005e210801795ea005e365801785da005e27880179bb6005e1e380179ef2005e7b48017945a005e1a68017801a005e70980179e16005e68a80179a8e005e0a180178512005e2398017849a005e2528017802e046a006c181001b2c1c006c0bb001b2bb4006c0b3001b050c006c00d012328b4048c01501232b4c048c28901230ccc048c3a501231454048cb0901230d44048c01b01231294048c48d01232194048c4f101231154048c5290123147c048c40301230444048cae7012307bc048c09101930dbc064c0c9044f035457e400d95da0036071800d801a11820e5c35104f902ee05d81cb95be08ca05dcaed017702cc05dc0e301772c1c05dc233017728b40e540b3817602ce05982278016089e57682278506089e0da822795fe089e1a884d2836f0e1412d40b3816606de00581b782b62bb2061c3270b0102ce05980c3804a2bb2059c025016702ec059c283016706d4059c0290167038c059c66d01671c84059c08101670604059cb0701670b9c059cae70167030c059c26b01671b74059c39101670e14059c029016702cc0dbcafd036f0aac57440c38302030e58380c395ea030e1c280c3884208ca05dcaf10177060405dcb07017708cc05dc02501772bb405dc01501770e9405dc42101772bd405dcaf10177009405dcaed01772bc405dc18101772c1c05dc23301772b4c05dcb0901772b7c05dc0290177038c05dc0150177098405dc3a501770ccc05dcae70177145405dc4f1017713bc05dc34901771c7405dc71901771b7405dc16701770db405dc22701770d6c05dc1f9017706dc05dc2190177153405dc0bb0187030c1aec01315f906de0c081b7960e06de0f681b783c606da1adc4a509a50d26578834983020d26583834984b60d262a68afc836f2bcc0dbc7b9036d0d1e4298ae685a7053c169c0dd05a50cf63328ae8867727dc45f422180ca088610b822184421d52116ce85045b207c116c22d06773c3c19dc46906771c1c19dc68d0677196c19dc8b106770f1c47843378f6a03a20e5c1cb066f014c19bc4ab15f9082e2bb820a866b0a74288412981fe04a60788129848604a6094833594aa2c2216ccae905b30df416cc0cf05b3136416cc73905b3039c0c942cd8eee0b3616682d98be20392166c1b5059b2bfc166c35109a50a6e14e8510836f06dc1b6425d85b20972136c29b059904ee09d82cc82370b6408d40e1859a038616c80e084370b6413640a181420b3205fc2d9043501d603a80be865b16a4166411382260b32077c07501dd00b603a802c82db01d40b6c16d05990cae43682cc865316cc166417f80ea05fa112c0750449092612482cc80470b64011432785b2235212bc2d904ad0c7616c847083770b640dd431b8afa) (ReplayFast.packedGroup 6 0x116119804584f2011609280458b960116082804587fe011607f8045826a0116096804585320116138804584e601160ee8b0880570494015c5cb00570414015c0ff00571cd4015c24f00570c6c015c1d10057073c015c0170057059c015c1fb00570fac015cae700572a8c015c77900570a9c015c04d005709cc015c045005700ac29d415d8112057657e815d833a05760eb815d95fe057611d8b06811304ec044c08902bb09c4151408995d202260d28089960e02260108089833a02260eb808995fe02260ae808986660226137808882bb2ba40aec1e702bb28b40aecb0902bb2ba40aec1e702bb00840aec19d02bb020c0aec38702bb06940aecb0702bb2a7c0aec12502bb003c0aec1d702bb2bfc0aec3a502bb04b40aec72502bb0ccc0aec44d02bb28e40aec01102bb05740f8c6af03e312540f8c2e703e30ecc0f8cae703e30e340f8c58d03e31eac0f8c4e903e3040c0f8c49702ed079e04181e79612079e54f81e7834a079e58381e78042079e0ce81e783ae079e57f81e7825a079e0f381f1802207c657681f1895a07c61d281f1961207c619981f1889a07c624a81f182ba07c6357821c83cf06740f3c1d703cf1c9457f41a5833a06960eb81a595fe069639281a5804206960d981a5824a06962e581a58106069608281a5923e069600881a585ba06964b081a58106069604381a585ba06960eb81a595fe069657681a581fe069601081a5824a069658481a5953e069614c81a584c6069613981a58ef2069636e81a587d606962f181a5895a1f3a0cec083033b03fc0cec18700490226392808980222bb2043c021010f06cc043c1d7010f2bfc043c08701132bb4044c28f01130e9421140878042021e0eb808795fe021e1d280878846021e574808783ae021e57f8087874a021e0108087824a021e00a808784b6021e57e8087923e021e09d80878106021e0d98087802e021e57380878636021e1278087825a021e26980878a2a021e0ce8087959e021e58480878296021e2778087851a021e16a80878572021e0bb8087810e022604481a585660c320cec2dd033b0d6414f413b804204ee0eb813b95fe04ee57b813b801a04ee1d2813b95d204ee15b813b95da04ee42c821081070674041caf70107020c09dcb0702772bd409dc1d702772bfc09dc3a50277108409d419d95ea067616e819d84c60a7a00ac01501c901461aa805180a22bf2041caf501070c3c041c0210107075c041caff01072bdc041c029010708cc041c2db01072284041cafd01071cb4041c083033b12b40cec44f033b0a1457341838042060e0d9828e80432bc4010c0210307060c0cecaf5033b03740cec12d033b04c40cec30b11b9060e0d28183801a080a010c1a500430034010caf7004300840c1caf50307098c14f4095812a100a003c5cf000f001c0df40ef95da03be33780ef8a1a03be2b88260804b07c4012c13d013900860eb802195fe0086269802195e200860d28021801a008657b8021863200865848021953e008606e802181fe008601080258306079a010caf100430694010c00d00430d7c010c36500430014010c0dd004303fc010c0e90043053c010cae700430544010c21900432bdc010c025004304c4010c12d004304d4010c2250043075c010caff00430e94010c31900432c24010ca9f00432c1c010c18300431de4010c6d500431b74010c27d00430ccc010c51500431634010c0ef0043041c010c021033909f61a8827d8a9a09f61c8827d95fa09f613e8369865e0da61538369809a0da6497840286cb03741b2c0ff06cb03a41b2cb0706cb2bb41b2c54d06cb06dc57e435f834a0d7e00682028633069418cc00d06332bdc18cc27104fd069657881a5834a0c665848319817603620d2c319034b06941afc1d706bf2bfc1afcaf106bf07241afc36b06bf0a941afcaf706bf0d7c1b2c20306cb060c1b2c0dd06cb1de41b2c6fb01d10d8e06e807486bf080c57a431995e20c66152831986320d7e1018af486332bc418cc0dd06330a9418cc12d063304c418cc20306330be457a430f85ba0c3e131829e861b128c222423d826e08f6096823d82620be20a2c1670619020e006808381060516119814589a6051616d8145892e05160a2823d8c620722012c02515e1075e11e81d795ee075e0eb830f854a2bc211ec23d061f03fc187c2dd061f080c57a423d836a08f6098823d826a08f60e9809c82ff04c40bfc13502ff04b40bf421195da08463368211805208f20ebc13103af06d40ebc13503af074c0ebc125061d04a624d8b06812f2bcc04bc273012f2bc404bc31b012f025c094c3510253290c094c95b025317a4094c5190253094418c409795e2025e57980978636025e52180978ea6025e108809784e6025e06e809783ae025e2e6809786e6025e08a80978252025a1acc3a506b30ccc1acc72d06b314441acc51506b312341acc56f13210cde583833781ba0a4622e807284ff0a7c13fc0dd04ff0a9413fc27f05230a4419bc3510e690a46152829195e20a4213fc29f04ff0a9413fcaf104ff037413fc02904ff003413fc27f066f1e0c19bc7e7066f011c19bcb09066f0d6419bc715066f19b419bcaed066f019c19bc0dd066f03a419bc7b500850cd619b85c285eb003c17acaed05eb037417ac28f05eb237414e42dd80da0032166c37d059b)))) (q (q (q (ReplayFast.packedGroup 6 0x1560088055824a0156005805587d201561be805595e6015630080558bd20156033805586a201560b18055836e015657e805580ba015657a805580aa01be31a806f960e01be0b3806f85b201be226810080cf2bdc033c14b069d0156578805595e601560928055804218d201acaf1006b04dc01a404d809a0156012805587622372026c49b009b2bcc026c44d009b2c24026c255009b003c026c00d009b0a7c026c273009b2ba4026c1ab009b013402ac65700ab2bf402ac06700ab2b9c02ac15100ab21dc02ac0d700ab1acc02ac0c100ab21a402ac76f00ab161402ac22100ab25dc02ac5e900ab07b402ac0b500ab049402ac05500df00b4037c3cd00df2bd4037c85d00df2bfc037c0f71211019e226806795d2019e24d806795e6019e0078067801a019e14f806784e6019e584806784aa019e0d58067809a019e2438067827e019e0a980678cae019e57e80678936019e0078067801a019e14f806784e6019e226806791a2019e2d680678516019e24a8338809b0bdc02040458e36011651887228043059c010c01300430034010caf700432bb4010caf1004319f4010cae700431a2c010cafd00430474010c02b0043290c010c67f00430374010c0f900431c9c010c1930043113c010c04500430134010c02100cf2bcc033ca5f00cf0c14033c30b00cf0dac057404586a2011606e8045831e019a015c01300570034015caf700570c6c015c02b15e500d64828044802700d4009c01300df0adc5764013806a004e15b8013806a004e57b8013802601be578806f8cda01be40d806f805201be06e806f8baa01be574806f80de022642c80898f0602260da8334806b2ba401ac2dd006b037401ac0e7006b026c01ac2f5006b00d4044caf301130364044c08902372c2408dc81b07b500d601a811b84fe046e04d811b88ba046e1ac811b810e2bfa044caed0113022408dc1490237037408dc2dd0237039c08dc2f50237026c08dc0d9023703cc584410582be021a081c34102070ccc081c73302072bfc081c191010d03ce08d873881130374044c29d01131444044c2dd0113039c044c2f50113026c044caf101130a3c044c08901e71034079caed01e723ec079c73901e7046c58440e786a20a6a04dc91f0137244c04dc90501372bf404dc2430137037404dc087013701d404dc18b15cd02065748081880e020652a80818c06020606b8080812f12241fc4035812e00d6119803595d200d657b803581ba00d614e80358a2200d601a809b801e026e1138aec806b025c01ac0dd006b09fc01ac09b006b2bcc01ac005006b09c401ac29d006b144401ac351006b145401ac36b006b09cc01ac0b9006b021c01ac0e7006b00d402240e795fe039e19980e7853a039e28a80e78a22039e1a880e79612039e49180e781ce0f6a04fc09f01e7028c079c40301e703cc081c1fd0207099c1c140e995da03a602780e9855e03a60c980e9820e03a622880e98b1a1caa073c44f01cf1254073c73901cf03d4073c0e709d502e658480b9920a02e652a80b98ac202e650d85ac8137025c04dc0dd0137063c04dc45d0069025e06e809795ba025e5d08097959e025e57b80979612025e13f809784e6025e138809784d2025e579809795d2025e0448097812e026e57f809b874a026e288809b9062026e0e4809b86a2026e1b5809b813602e637d80b984b602e63bc80b98ec202e645d80b995fa02e607f80b980ae02e63db807681372ba404dc5d70137037404dc015013703a404dc2e5013703c404dc2430137015c04dc1610137180404dc3530137297404dc79501371d8404dc8b701371bdc04dc6fd0e85025e579809781ba025e0da82908113025c13f403595d200d6043803595fe00d62698035906200d61a880358fa200d6044803595fa00d607f8035831600d2044cae901130374044c08701130a74044caff0113134c044c83101131f44044cafd0113062c044c25b01132b9c044c0e901130b4c044c2f70113244c044c4dd0c09021e06e807281070374041c14f05f902061a8808189361d9a039c1b500e5013616e80d8808b244c05c402b85ba00ae138829e80432c1c010c90d0ed100160108005824a00160418005800a00ae015804595ee0116014804583ca09fa015cae900570084015c12500570054015c081005704c4015c083005704b4015c0ff00570d8c015cae700570c2c015c045005700ac026cb07009b075c026caff009b06dc026c333009b2bf4026c09b009b0c44026c387009b0ad4026c44d009b1254026c103009b20bc026c183009b06641604045810601160158045960e01160108045824a01160eb804595fe011609680458262011617c8045895a011657680458be2060a01ac36315cd00ae041802b861e00ae13f802b804200ae043802b810600ae092802b825a00ae138802b84e600ae584802b953e00ae11e802b836600ae0d0802b8b960532002c19d000b020c002c021000b075c002caff000b0224002cafd000b0cbc002c13b000b0574002c087000b0e94002c3fb000b0044002caed000b0dd4002c00500570a4c015c1f3005708ec015c1b300572ba4015c233005700d4015c279005700ac022c045009b0dac057404583ae011657f80458042011604180458112011657e8045827601160ce8045836601160ae8045810e01161978045874a) (ReplayFast.packedGroup 6 0x2dc067caed019f0824067caf7019f2bfc067c1b5019f126c067caf1019f0494067c015019f0394067c1ff019f033c06acaf501ab0c3c06acaf301a3165c0d140cf95da033e10480cf869e033e05b80cf95ee033e00780cf86a2033e04480cf9612033e57f80cf849a033e6a380cf9a2e033e63c80cf8936033e57880cf824a033e0da80cf802a033e07280cf83fe033e15880cf862e033e18e80cf8b72033e30480cf9b56033e24c80cf841a033e02980cf9e16033e02680cf9ed6033e32d80cf9ef2033e34680cf803e033e74a80cf889a033e70a80cf85da033e36580cf8636033e05a80cf8216033e69e80cf95e6033e6da80cf84ae033e19080cf82f2033e18780cf8d36033e68f80cf9b4e033e19380cf9bb6033e1a180cf8d6e033e0fa80cf8d2a033e30780cf8d4a033e36b80cf8fd6033e35a80cf8606033e1a680cf8bfa033e18980cf817a033e72e80cf846a033e12980cf9d1e033e18080cf90d6033e37380cf9d16033e37280cf8e0a033e78780cf8402033e78680cf868a033e40f80cf9d0a033e0b880cf9d02033e22480cf910e033e11580cf832a033e3d580cf8336033e0278144811302dc044c2090113033c044caf301130d44044c49b0113047404440cf841223ea065c0b70197032c067c49b15e1032e1b580ca81830a7406040cb824a032e14e851481832bfc060c33301830d6c06940b7809a02de57680b791e602de05b80c187d2144205bc209016f0a5c57b40af86fa0a1a025c5b900971824025cdab00971a6c025c6a1009736d4025cda70097114c025c3210097341c02540a786ba1c8a046c19f0b8d014647a829e802f2bc400bc125002f005c028c15b00a31cd4028cae700a3059c028c72700a31974028c0510e71022618d8af4806b00d457a404d809a2ba2037c3b100490136037804d95e20136026808995120226044808d9472023604680a7814e1ce2044c04d01132a24044c06f01132bc4044c2a50113126c044c08d01132bb4044c73901130224057c0a7015f0374057cacf015f2bd4057c18d16110236026808d95120232026c04d015f2bb4057c06f015f2bc4057c2a5015f2bdc057c0cf015f0234057c54d015f00fc057c361015f29e4057ca8b015f244c057cafd015f06dc057c44b015f02d4057caf5015f0304057c0af016f2b9c05bc0ef016f15c405bc895016f19bc05bc215016f150405bc617016f157405bc72d016f0eb405bc18d016f09cc05bc127016f043c05bcaff016f2c2405bc1f7016f044c05bc4cb034d02be57880af893602be05b80af95fa02be22580af89da02be05780cb85e6032e0f580cb8132032e0a181f28183126c060c29d0a2102d606e8348815f2bc4057c49b015f03ac236408d819e0236037808d95e2023624d808d807a02362da808d8a9a0236573808d95fa023619c808d88960236175808d89da0236174808d81320236156808d811a02be06e80af95ea02be05b820e811b2bc4046c29d11b90136037804d95e20136026808d95ea023606e808c8137037404dc37d0137243404dc3610137244c04dc2c906910136152804d95ee01360c6804d84060132046c06f011b2bc4046c29d011b126c2884089809e0226053808982aa1c9a037c12500df01bc044c29d084501be0d9806f824a01be147806f8e6a01be068806f95da01be0b3806f95ce01be07c872680cf0034033c29104f50176583805d959e0bba00cc2a50e79002e00c800b801601760338af680170174005caf100170044005c00b15d9019e16e873c80bb0a9402ec0190e7900ee576803b829e00ee337803a80330fa400cc5110033006402ecaed00bb004402ecaf100bb0a9402ec05d00cf0364579405d80320176576805d80220176578805d854a017624d805d960e01761be805d86a201761f9805d87d2017606a805d95fa01761b7805d80ba019e0c68af480bb2bc402ec4a700bb126c02ecafd00bb06dc02ec03d00bb2b9c02ec4a500bb0cdc02ecaff00bb2bc402ec2a500bb0a7c02ec23f00bb145402ec48500bb14a402ec1ef061100661f480198a2200661a8801880ab2c1c02ac53303b10066005801980aa006647d801995e6006663c8019831a006657a801985da006657480198b6e006608580198386006612b80198436006606e80199b66006614f80199bb600660d980199b36006670a801987e600661f4801987ee00661e3801986fa006624d8019894a00662538019960e006600980199a8e00660fa80198fd6006600c805d86b2017657f805d836a0a4200cc00b0033385400cc8fb003336cc00ccd9b00331b2c00ccaf3003331e400ccae9003316dc00cc1c30033065c00cc4c5003336ac00cc69b00331adc00cc6d7003334f400cc2ed0033042c00cc2570033086c00cc0cb0033369c00cc69500331ad400cc5fd003302f400cc23500333a3c00ccb07003308fc00cc1ad00333de400cc0130033351c00ccf690033007c00cc70f00331a9400cc34d0033000400cc29f00330df400cc3530033175c00cca570033021c00cc5c100332bfc00cc68d0033145400cc485003314a400cc495003310dc00cc451003307e400ccafd0033399c00cc6bf00332b9c00cc01900bb07bc02ec2bb00bb023402ec30300bb393402ec31300bb395c02ec25300bb39bc02ec32501d90156005805591f60156574805595e2)) (q (ReplayFast.packedGroup 6 0x1a0c44f407b819a01ee04f80c680ef0dac03bcaed00ef082403bcaf700ef2ba403bc03100ef2bcc03bc20300ef2bd403bc19b00ef113c03bc00f00ef2c1c03bc05f00ef0af403bc04f00ef180c03bc8db00ef041403bc10300ef2bf403bc07500ef129403bc35100ef037403bc29d00ef036403bc29f00ef09cc03bc1b300ef07b403bc20500ef078c03bc76100ef01ec03bc58f00ef1b5403bc6dd00ef041c03bc5e300ef16340a04075841201d6018807595e601d6101807595ea01d606e8075853a1442018c2090063005c018caed00630a7c018c00f00632c1c018c07500632bd4018c03100ef01dc03ec90d00fb1f1457e4077841201de00b807795da01de0078077853e01de03a807795ea01de0c68077961201de0d9807781e601de1a88077842e01de122851880eb2ba403acb0700eb117403ac0dd00eb021c03ac29d00eb2bfc03ac33300eb145403ac4d300eb0d4403ac05f00eb03cc03acb0900eb002c03ac52d0805017e486805f9096026a018caed00630824018caf7006300c402fcae900bf003c02fcb0700bf117402fc29f00bf09cc02fc1b300bf063402fc11500bf2c2402fc81100bf2b3c02fcafd00bf114402fc68b00bf06dc02fc19300bf2b9c02fc04f00bf1ce402fc05700bf069c02fc1ab00bf286c02fc81300bf009402fc1c700bf155c02fc1d30399014e0ac84f680632ba4018c135006304bc018c00f00632c1c018caed006325dc018c59700632434018c5410063031457e401795da005e104801795ee005e00b803195e600c60078031960e00c6101803195ea00c60188053833e014e47d80539612014e5688053853e014e1398053800a014e0b7805380d2014e13b80538266014e029805f95d2017e48c805f8762017e28a805f8e7a017e06e805f8c8a017e301805f81d20fe2029c15100a7020c57340318062014e00b805395e6014e10480538406014e57a805381ba014e029805f95ce017e576805f8412017e00b805f95e6017e007805f960e017e0a8805f8d16017e57e805f922a017e47d805f81e62c22029c14f01c900c600b803195e600c61048031840600c657a803186a200c613a81d4802f082400bc01700632bb4018c00f00631cf4018c11d00630a7c018cb090063014c018c03100bf054402fcae700bf24cc02fcafd00bf114402fcb0700bf2b4402fcaf700bf045402fc33d00bf0ce402fc09700bf076c02fc49500bf28142d8403180a600c6007803195da00c61048031802e00c608e803180622c22029c00f00a72c1c029c91915d1005e57a8017801e005e5838017802e014e573805388ba020a00bcae9002f003c00bcb07002f2bb400bc01700a72464029c15100a71a2c029cafd00a7014c02fc19f00bf061c4bb405395ea014e574805381ba014e48c805388ba014e17c8053947e014e419808c802f2bd400bc00f002f2c1c00bc01700a71174041401795da005e0078017960e005e573801782a2005e345801795fa005e48a8017802e014e5848031960e00c65688031854200c606b8738802f003c00bcb07002f2ba400bcaed002f2b9c00bc151002f1a2c00bcafd002f245400bc01700631ce4018caed00630544018c68b00632bf4018c1690063013c018401795ea005e0078017960e005e104801795ee005e576801795ce005e14f801784e6005e06c801782a2005e345801795fa005e48a80178786005e043801795fe005e1ac801789a6005e4e5801795b61982007caed001f0824007caf7001f003c00bcd47002f005c029c6cb00a700bc029cd1700a70bb4029c6db00a70c74029c5b900a734f4029c32100a736b4029c60d00a70374029c0cf00a70224029c65b00a72c24029cc7900a72ba4029c0b700a70d44029c04d00a73dac029c44d00a73854029c49b00a70934029c49700a71cb4029c31b00a7369c029c3d500a72bcc029cdb500a71a84029c69500a705e4029c30f00a70d0c029c33f00a7341c029cddb00a71a94029c6d700a7347c029c6b500a70d34029c1f500a717f4029c7eb00a702f4029ce5d00a708d4029ce8f00a701d4029cae700a70aac029c82f00a7017c029c2ff00a706d4029c24100a7014c03bc08700ef3a2403bc0f100ef3de403bcf0b00ef04ac03bc5ed00ef216c03bc34b00ef03f403bc68d00ef042c03bc32700ef183c03bc30300ef0c4c03bc25300ef0c0403bc86b00ef0c9403bc79b00ef0c8c03bce6700ef261c03bc16700ef01dc282407595e201d606e8075829e01d603a807d920201f633e80778f76029a02fc01700bf02dc02fc35100bf126c02fc31b00bf2bcc02fc49700bf2bb402fc0dd00bf113402fc0c1105d005e067801795d2005e05b801786a2005e5768017889a005e00b805f8936017e578805f824a017e44c805f8552017e573805f8326017e155805f92220a1a00bcaed002f082400bcaf7002f2bd400bc0cf002f0ccc00bc089002f2c2400bc0cb002f02dc00bc351002f113400bc0d1002f053c00bc1b5002f04f400bc0a1002f2b9c00bc49b002f0e9400bc72d002f0c3c00bc0c1002f2bc400bc0d3002f2bcc00bc05f002f010c00bc077002f013c00bc01700fb02bc03ec07d01ab091c06ac9630805034657a80d1816e034657680d18412034657b80d195d2034624d80d1861e034657880d195e6034609280d1802a0342067cae9019f) (ReplayFast.packedGroup 6 0xc5401ac1d301c900c648f80318f8a2bf2017cb07005f2ba4017c005005f03cc017c30f0069009e583802794ae009e058802781f6009e2a1802780b6009e1be8027862a009e1968027889e009e1a38afe802f005c013c02f004f2bfc013caed004f009c018c14900630544018cae70063053c018c153006304fc018c16700630824018c00f00632bdc018c29f006309cc018cae900630e94018cb0900630ccc018cb070063134c018c51500630d44018c36b0063163c018cacf006302e4018c031008b2bd4022c203008b16c4022caf3008b286c0e34031960e00c606e803180be00c613a8031816a00c6022803180ba00c60b080318daa00c61f580318ab200c64df8742802f005c018c02f00632bfc018c33300632bb4018c02700630544018cae700630824018c18d00632bd4018c0dd00630b3c018c3b10063002c018c29f0063100c018c52d0a2900be576802f804e00be0a4802f82a200be104802f801e00be583802f805e00c65848031831a00c657a803181ba00c65738031829e019a017caed005f009c017c151005f2b9c017c14f005f059c017c209005f2bdc017c00f005f2c1c017cae9005f12c4017cafd005f1144017c339005f0a7c017c273005f00bc018caf50063080c018c18d00630454018caf300631174018c031009f074c027c09d009f1224027cb07009f1174027cacf009f06ac027c057009f07dc027c483009f0d4c027c17d009f28d4027c351009f134c117403195da00c6104803195ee00c6017803195ea00c6101803195e600c6013803182a200c6573803195d200c614f8031801e00c65838031822a00c6139803182ce00c60a78031896200c657e8031867200c6228803182a600c60868031807200c64348031804a00c6427803192ea00c61d88031891200c64df8031904601fa017c209005f2bdc017c017005f2bb4017c027005f0524017c151005f2b9c017cae9005f0a7c017c273005f059c017c14f005f12c4017cafd005f1144017c33b005f3de4017cc79005f054c017c13f005f20d4017cd47005f003c017c1b3005f366c017c01f005f3c2c017cf69005f2c1c017ce15005f345c017c2ed005f0374017c6cb005f0624017c363005f09d4017c087005f05b4017c6db005f1c6c017c291005f00bc018c0f1006307fc018c5ed00632954018c31d00631f0c018caf3006336d4018cdab006303f4018c10b006316e4018cddb006305e4018c0d900631ae4018c69b0063095c018c327006334f4018c65b00631a94018c6b70063347c018c0b30063183c018c32100631a34018c6d7006307d4018cda90063030c018c30300630d34018c7eb00631ad4018c313006317f4018c253006302f4018ce5d006321ac018c70700633d2c018cacf00b1009e104802795ee009e0078027802e009e0d980279b36009e00f80279e16009e57680279ed2009e58380279c2a009e68b8027853e009e574802798f2009e018802795e6009e6da802782f2009e101802781b2009e17d802795ea009e6ed80279612009e32d802785da009e009802781ba009e365802780be009e38780278db6009e6a38027898a009e69e80278d4a009e18e80279b56009e19080279a0e009e34d80279b4e009e68f80278d6e009e34a802783ea009e36b80278d6a009e3f58027869a009e2fe8027817a009e72e802780ea009e2528027809e009e0b580278452009e41a802798c6009e0858027864e009e30780278606009e189802784a6009e0138053836a014e039805384ea014e09980538256014e7bc805380d2014e07e80538d1a014e040805390d6014e3838053959e3d2a013c031004f2bcc013c209004f080c013caf5004f0374013c29d004f2ba4013caff004f0ccc013c02700a703a428a402795da009e1048027801e009e58380278062009e57980278406009e57a802781b2009e584802781ba009e14e802780ea009e1a88027894a009e027802782ee009e0b5802795fe009e029802788a2009e57e80278666009e574802780be009e28a80278012009e2c78027820e009e02e80278b1a009e01388f680a7034c029c0f50a29013e104804f8062013e579804f8406013e57a804f81ba013e14e804f8a2a013e104804f9c2a013e576804f802e013e018804f95e6013e101804f9bb6013e6da804f801e013e0d9804f9b36013e68b804f82f2013e17d804f95ea013e365804f898a013e6d5804f8d36013e35b804f8dae013e583804f8026013e6a3804f9a7a013e190804f9b4e013e34a804f8d6a013e2fe804f817a013e176804f8db6013e18e804f9a0e013e68f804f83ea013e3f5804f846a013e747804f95d2013e0cd804f889e013e02f804f857a013e02780538c06014e46d8053820a014e74b80538dce014e57f80538206014e21b805395fa014e03a8053894a014e253805386a2014e00f80538e1e014e3528053869a014e00080539cba014e06e8053853a014e06c80539612014e63c80539e16014e7b4805386d6014e7bc805380ee014e03d805398c6014e11c8053810a014e0858053959e014e19380539e96014e307805380a601f6181807d862601f6129807d860201f6745807d8dca01f603e80838146020e17180838a0e020e266808385c2020e047809480fb0c0403ece9700fb3c2c03ece7f00fb163403ec8f700fb08b403ecae700fb))) (q (q (ReplayFast.packedGroup 6 0x8e34a8023808a008e05e8023825e008e09980238492008e0858023864e008e2dd80238c0e008e6d180238d22008e35580238fd6008e11a80239d1e008e72e802395fa008e02180239e16008e7bc80239cd2008e00f802380b2008e1a680238002008e43480238b9a008e08680238d4e008e0918023804a008e23580238762008e16280238806008e18180238626008e12980238602008e74580238696008e0118079885e01e61358079910e01e6448807985e201e674080799d2a01e603c807d8dca01f60dd807d81b60242036c0050e79001e0158007802e001e7a580078042001e00f800785f6001e30480079b56001e34d800780b2001e0238007869a001e02780079a0e001e68f80079a7e001e0d880079b4e001e34a8007808a001e05e80078002001e09a8007825a001e0ab80078f7e001e07e80078216001e7468007864e001e37380078b76001e30380079b46001e34880078d56001e01980078fd6001e3838007846a001e72e80079e86001e7a080079d12001e504800788ea001e3728007800e01b647581e080cb2ba4032caf300cb01ac032c06500db21a4036c3c3005901960da80658726019635680658d4e1c62029c01100a72bb4029c12500a719b4029c03500a706cc39a404b802e012e72d804b9ce6012e72b804b9cde012e745804b803e012e029804b8f1e012e68a804b95da012e02580658606019602380658626019605e8065846e019612980659d1e0196192808a80ab2bc402ac035051d0136002804d853e0136006804d8082013602a804d95d20136139804d84d2013608a804d80fa01360268065920a019609c8065810201962f8802480ab004402acaed1035010600282028073082c573403186a200c603b8031974a1982008c039002306cc008c01100630d44018c28f001d004601c80118082004601880118eea0046008800e808300c40364039806200e65788039825200e6574803980da00e602a8040806f0d4401bc129051d00c6018803795e200de01a8037851e003a018c005006300dc018c00f006300e4018c06500630474018cb090063206c0184065800a01961018af280c32414030ca5f00ed00e60068039801e00e601c806184d201865848061959e01862a680618f8a2bf201cc005053d00de0028037801a00de574803786a200de0d98037861e00de08e8037853e00de5798037961200de1398037822a00de22e803780c200de09c803794fa00de48f803795fa00de0408037804a00de1d8803781be00de28b803787de00de27c8037834200de0fb80378b2e00de1e08037806e00e6208803980ca00e65748039827e00e60a8803995ce00e620d8039877200e601c808383be213a040c081161101860028061801a018614f8061822a01861398061823a01865848061861e018657980618e720186030808381060216362800e80c30d44030c73900c306cc030ca7b00c3003c030c62100c300f4030c6b300c32b9c030c77d00c101d652b80748107295c03e4081821a06ba017caf1005f2424017c1ef005f00bc0fc404d809a150a03ec04d0ed101ee026853880ef013439f4075809a103a039c379160d01b62268b0680cf10fc583406185ae2bc202fc20f15e1017640d800e80530eac014405b8a46003a02cc01700b31a8c3524053802e014e38786a4809f0c5c18e40498db60c72023c0170d3d011600b880880870124574403586a200d60928035853a1442019c0170f4100c60268884805f0594477402b9ed200ae0268f6a8053129c1ab4027874a009e19784028043366c010c1b31b31005e0028e14801b2bdc002c005001b005c5844005800a0036010800d801a004a002c027000b0014014c0bb00532bc4014c20900530044014cb07005312cc27340278042009e014802781c6009e57980278fce009e16e8782800b0084002c351000b02ec002c209000b0c6c002caf3000b0014013c2dd004f00a4013c0e3004f1e0c013c351004f02ec013c26d004f2b9c013caf1004f0034013c033004f097c013c9490511008657a8021802e0086584802181760086006802181c600863358021883e00861a88060802f00a400bc00d002f038c00bc06d008d003e00b800f95e2003e017800f804e003e0078021960e008601580218086008615f802180422bd2015c01700572bc4015c125005700bc015c0270057003c015cb0700571db4015c02b00632bd4018c41f053900be013802f841200be00b802f91f600be579802f860e00be08e8af4804f005c013caf1004f009c017c02f00631cd4092402f804e00be007802f841200be00b802f960e00be578802f86a200be57b802f805e00c657a8031826e00c6269803195fe00c619480318be20392017c30f005f2bcc017c45d005f2bc4017ca43005f0d44017c125005f118c017c01503a9009e5848027802e009e5788027801e009e104802795ee009e576802782ce009e013802f95e600be01780318ee600c6104803195ee00c65768031801e00c65838031802e00c65788031805e00c614e8422804f005c013caf1004f009c018c35100631dcc018c031006b2bfc2694031862a00c62f880e4804f2c24013c00f004f005c013caf1004f2bb4013c125004f2ba4013cb07004f1174013c74f004f1494013c02700632b3c018c031006b0f6c01ac44f006b1cb401acaff006b) (ReplayFast.packedGroup 6 0x1c4028c06700a325440fc404f95d2013e008804f95da013e2bf87388073004401ccaed0073013c01c403d802200f6576803d800200f6019803d825200f601a803d906e00f63ba803d90ba00f61be803d80e600f601e805195ce014602f805189f61462027c1e9009f051c10b4035836600ce008803395da00ce1478033806a2bc2016c919005b2b4403a400180220006576800180aa00060da8001808200065798001800200b6027802d80a200b6172802d88ba00b60168033848200ce0ff8033824200ca027c001009f013c028c12505bd013e0da801480030044000caed00030104000c001009f0374027c27f009f00ac027c04d009f05fc032400180220006576800190360002002c00500a100360c0800c809b04540064047800a036200bc0170fd500ce0028294805709cc006402980561a32013c2650019009608f800c8047045c006401f84c60032003c005053d000600680018056000600b800180220006576800180820006579800180a60006578800195d200062db800198f200066ee80019a8e000602680018042000622980019b66000668a800180da000608f8001822e000600080078046001e5688007959e001e78580079e96001e7bc80078a9a001e22e800795fa001e00f800786a2001e53e800789a6001e01e80079d2a001e573800782f6001e012800789e6001e32d80078d1a001e003802783ee009e1118027947e009e1b38027913e009e383802781c2009e77d802787be0612012c3510a31007e00b801f8056007e000801f8022007e576801f8082007e579801f88ba007e0e9801f804a007e026801f959e007e2a6801f95fa007e19c801f9cd2007e7bc801f9e96007e568801f9e16007e52b801f9b66007e010801f9a2a007e229801f85f6007e304801f9b56007e34d801f9bba007e023801f98f2007e574801f8b6e007e027801f9a0e007e68f801f9a7e007e0d8801f9b4e007e34a801f808a007e05e801f803e009e02c8027869a009e03b802786fa009e489802780ae009e07e80278492009e19580278f7e009e08580279d1a009e19380278b76009e30380279b46009e34880278d56009e3f58027846a009e74480278696009e0138029805200ce0198063814a018e05580638596018e41a80638796018e11b8062806700ac019c01700672bf4019c33900673de4019cf4b00670044019c04100672bcc019cae9006716dc019cc7900670084019cdb30067050c019c48900671464019c45500671104019c65b006720d4019c1bf050500a60068029805600a600b80299bba00a66d98029802200a668a802995da00a6579802988a600a663c802995d200a62db8029809e00a668380299a3e00a60858029864e00a62dd80298c0e00a66d180298d2200a635580298fd600a60548029815a00a60f48029838200a60df802984b200a6132802984d200a63078029837a00a616180298cb600a6181802984ba00a672b80298d1a00a618980299cde0a02013c017004f00ac013c011004f2bb4013c041004f36cc013c021004f3454013caf3004f114c013c2fb004f1824013cdab004f1a6c013c047004f31e4013cae9004f16dc013c04f004f341c013cd1f004f34fc013c1b1004f369c013c695004f0114013c0bd004f1efc013ce8d004f042c013c327004f16ec013c607004f368c013c691004f1aac013c7eb004f08d4013ce89004f0d2c013cafd004f0ce4013ce69004f3de4013cf4b004f3c2c013c4f3004f196c013c68d004f001c013ce95004f0e94013c0270053134c014c2070053129c014c839005322f4014c58f005306fc014c21f0053183c014c0e100530c0c014c70700530324014c313005301fc014c25300530c0405f4023800a008e08e8b0880030034000cddd00030044000caed00030104000caf300032ba4000c12f000304d4000c003000325dc000c06b00031534000c57100032bf4000cae700030004011cb09004709a4011c4f30047084c011c587004714fc011c91900470df4011c003004700fc011c17b004710b4011c8c100470704011c3b10047042401240018056000657480019ef2000609a8001808200065798001825e00064bb8001923200061be8001800600060268001807e000600080238d1a008e32d80239566008e10980239182008e086806e8003005c000c01100032bb4000cae900030104000caf3000304d4000c06b000315c4000cae700031534000cafd00030134000cacf000305ec000c12f000325dc000c03f00033d2c000cdb300030084000cd150003114c000c2fb000331e4000c5b70003013c000cd070003347c000cd3f000306c4000cda700031a54000c045000304cc000c2490003042c000c327000316ec000c6070003368c000c69100031aac000c7eb00033974000c91900033c2c000c56d000315e4000ca73000329f4000c37d00031774000c0030003007c000c609000336ac000c69b00030164000c04700030d34000c0bd00030004011c02300532ac4014caaf0053202c014c80d00533bf4014cf4300531fec014c707005300cc014c2c700533a54014c4c9005300a40f94023802e008e0158023959e008e7a580239b66008e01080239a2a008e576802395e6008e229802385f6008e30480239b56008e34d8023808e008e02780239a0e008e68f80239a7e008e0d880239b4e)) (q (ReplayFast.packedGroup 5 0x1c001c02b00070134001c01f0007009c001c24b00070ecc001caf3000736cc001cd2f00071224001cf4b0007114c001c003001f1a54007cd39001f0004007c1b7001f0c9c007c045001f3a5c007c607001f183c007cda3001f1a44007c6ab001f005c007c00f0027012c009cd470027007400a400f9c9a003e161800f85a205d2001c00d00070014001caf50007107c001cb0900071444001c01100072bb4001c009000700c4001c00b0007072c001c03f0007100c001c91f00072bf4001c91300072414001c515000713ec001c143000701ac001c1f7000715c4001c0430007000c007cae7001f07cc007c093001f0bc4007c2a7001f2bfc000400d800a003657a800d874a003657f800080170174005c00500172bd4005c919001701ec005c07700172b44005c38d00172c24005c00d00170f8420f4009800a002657a8009802200265768054800b0374002c29d000b1444002c00f000b0014004cb0900130d44004c28f001304a4004c81b001300240184005808e0012004c0dd0013247c004c9050013244c004cafd001302d4004c29d04b500160d48005801600161a88005851e001600c800595e600161a880058026001614780058252001601c8005805a00162528005894e001600d800581ba00160028009889e00264e68009938e00264ea8009937600261f5800995fa00260198009838a002657f800980b6002619880099106002601d800984620026249800995ce0026004802f88de00be179802f805e00d64a68035813200d6049803581fe00d65518035801a0462002c351000b0a3c002c129000b00e4002c035000b0fc4002c3f9000b001428a403995e600e61a88039851e00e60948039903600e60308039810e00e657f8039866600e61d280398a2a00e620180398a5a001a01ac919006b2b6c03d4013806a004e0948012806b0d441474033806600d60348035806a00e657f803986d600e61d28514806b06d413a4033806600d61a88035806a00e6147800e806b00cc01ac007006b00ac01ac0dd006b00d401cc7790073000401cc251007306e457f4035825200d60078035903600d63a28035805600d601a8039806200e61ac8039961200e639c803995fe00e602380398d5a00e61e18086806b2414088403381ba00ce14e8510800300f4000cafd000300d4000c001006700cc01cc1290073004401ccaed0073010401ccaf300732ba401cc57f007300e4027c167009f085c027c1e9009f013c028c37d0e71013e3ba804f80e2013e227804f80ce013e4838172807300f401ccafd007300d401cc001007300cc01cc129007300e4027c04f00a30df4028c2cd00a3) (q (ReplayFast.packedGroup 3 0x6000800395fe000e0018007874a1442001c003000f0014003caf5000f0044003c03715d9000e002800395ea000e001800786a2001e000800789a62bfa001c05d00070014001caf500070024001c14300070034001c515000713ec001c47300073de4001c41f0007196c001c02900070dac001cb0900071444001c00b00073c2c001c02100070044001caed00073454001cddd000700c4001c1cb0007247c001c9050007244c001c03f00070c7c001cafd000739a4001c24900070834001c4030007008c001c025000731e4001c0490007042c001c3b7000716e4001c2570007347c001cd3f000706c4001cda70007) (ReplayFast.packedGroup 0 0x15d20006002800195ea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000010020010010000120021002000000001101000001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000010020010010000120021002000000001101000001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000010020010010000120021002000000001101000001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 48, 56, 60, 97, 108, 113, 125, 128, 148, 160, 173, 184, 252] 0x1000000000000000010020010010000120021002000000001101000001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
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
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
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
    exact (j7.mp hpred)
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

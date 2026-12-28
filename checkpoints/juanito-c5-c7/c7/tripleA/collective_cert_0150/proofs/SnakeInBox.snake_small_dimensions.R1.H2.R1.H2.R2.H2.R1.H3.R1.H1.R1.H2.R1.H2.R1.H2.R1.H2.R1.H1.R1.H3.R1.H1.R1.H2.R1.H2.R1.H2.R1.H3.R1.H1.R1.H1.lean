import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023fc708c1)) (.fork (leaf 0x1de1fc3886f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x6e0d419813) (leaf 0xeddd4254)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xc057923a)) (leaf 0x13e23c4380f)) (.fork (.fork (leaf 0xb215429845) (leaf 0x11862926c)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ca38c32863)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x1578fe))) (.fork (.fork (leaf 0xca12422805) (leaf 0x1025fd260)) (leaf 0x1ae32463847))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0xd85a9248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0x13d8ca)) (leaf 0x1d239c648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x5a09406805)) (.fork (leaf 0xfe1e43b857) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xf7de825a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xcdd94242)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x124e42274)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xb4d622c2)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ce12422)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xe0dba24c)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x13be704de)) (leaf 0x1fe3e47b8e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 55 [56, 63, 119] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 4 5 (by decide))⟩,(up h 71 [67, 79, 7] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 23 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(inc h 11 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(prev h 1 3 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 13 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 39 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xf3)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x14b866))) (.fork (.fork (leaf 0xea0d412815) (leaf 0xf35df258)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xc6d8630a)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x11ee36270)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1c237c6e8db)) (leaf 0xfe1ec2f83f)) (.fork (.fork (leaf 0xd216424845) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xdc5b1360)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13466127c)) (leaf 0x1131ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x16e25c1b817)) (.fork (leaf 0x1f21e43a859) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfc5f125c)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x123896)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x129e4c496)) (leaf 0x400708de1b8360680a0)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x11c888)) (leaf 0x15226444809)) (.fork (.fork (leaf 0xe214426849) (leaf 0x112e1e26a)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xe75c7250)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x148e8a288)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(forced h 56 1 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 19 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 6 4 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 63 [61, 47, 31] (by decide))⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 21 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(prev h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 68 [76, 84, 4] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 2 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 15 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 43 5 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x5b036)) (.fork (leaf 0x1e21c437869) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf0dda256)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc357f2fc)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11be3026e)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1d232454889)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2b9))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x105603404)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12581a)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x13165b27a)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x15e23c1780f)) (.fork (leaf 0xfe1dc2b837) (leaf 0x151872))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x12e8ac)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xd159b244)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x127e48276)) (leaf 0x2023846c861)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0xb7d68236)) (leaf 0x1922a444887)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x10f617268)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xe3dc024e)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x142e7e284)) (leaf 0x1fe3dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 56 [55, 52, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 18 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 5 4 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 34 2 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 68 [67, 84, 100] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 27 2 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 41 7 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x3906a0cc19021022)) (.fork (leaf 0xfa1d432855) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf55e33c4)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xca58d240)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x12163b272)) (leaf 0x1c237c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xb255d2b8)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x10ae0e264)) (leaf 0x1a233464891))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xdedb624c)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x137e6827e)) (leaf 0x1e23a468871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x19231c24847)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xfedf625e)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xd5da4246)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x12c6514a0)) (leaf 0x1ea394718a5)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xbd5732e4)) (leaf 0x19a2744888d)) (.fork (.fork (leaf 0xe218428811) (leaf 0x114e22442)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xeadce252)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x14685c)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 19 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 0 5 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 13 3 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 22 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 10 6 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 35 4 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 3 6 (by decide))⟩,(up h 70 [72, 78, 102] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 16 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x2023c4708c1)) (.fork (leaf 0x1de1fc37867) (leaf 0x148860))) (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12b8a6)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x11e88c)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x119e2c26e)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x19231444885)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x18a13422805) (leaf 0x131832)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xd95ab248)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x13065927a)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1322240c809)) (.fork (leaf 0xf21dc2b837) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf8dea25a)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x122814)) (leaf 0x114197)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x126645274)) (leaf 0x2023846f861)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb6d662ca)) (leaf 0x12e23c43883)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10de14426)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xe1dbc24e)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x142854)) (leaf 0x1f23dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 30 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 11 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 20 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 10 1 3 (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 1 7 (by decide))⟩,(up h 67 [65, 71, 75] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 14 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2702e03c04005006)) (.fork (leaf 0xfa1e43a835) (leaf 0x14c868))) (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xf45e13c0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x120810)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11fe38270)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb0559232)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x109e0c264)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xdd5b3364)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13f84e)) (leaf 0x1fe3bc6786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1c628c31823)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12f82e)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xd4da2246)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13c8c8)) (leaf 0x1d638c51863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xbbd702de)) (leaf 0x13623c45883)) (.fork (.fork (leaf 0xe218428849) (leaf 0x113e2043e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xe8dca252)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x1458da)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 19 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 0 1 (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 25 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 12 7 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 3 3 (by decide))⟩,(up h 69 [71, 65, 77] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 16 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xc3)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x14a864))) (.fork (.fork (leaf 0x1660ec19823) (leaf 0xf1ddc256)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xc4581300)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11de34270)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1a2334648c5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x63e))) (.fork (.fork (leaf 0xce12423807) (leaf 0x107607262)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xdb5af35c)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x13365f27c)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x420740c815)) (.fork (leaf 0x1f21e43b875) (leaf 0x1528f4))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xfb5ef25c)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xd259d338)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128e4a492)) (leaf 0x400708de1b834050060)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb956b2d4)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11161b268)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xe5dc4250)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x145e84286)) (leaf 0x1f23d474879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 18 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 5 6 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(finish h)⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 37 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 21 4 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 34 4 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 2 5 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 42 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x10a20c02803)) (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x14e86c))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x12d8aa)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x121812)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf216424819) (leaf 0x12363f272)) (leaf 0x1fe3846f89f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x11a884)) (leaf 0x12621441803)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10be10266)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xdfdb824c)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13a66d280)) (leaf 0x1f23d45a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1aa34c2a853)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x130830)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x124898)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x12d6534a4)) (leaf 0x1ee39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbe57523a)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11662526c)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xec5d1254)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 65 [66, 73, 1] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 39 4 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 35 6 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 4 1 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 17 2 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023e4788c1)) (.fork (leaf 0x1de1c43782f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x760d419823) (leaf 0xeedd63aa)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0xc157b2f4)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xba15429845) (leaf 0x13783e)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1d638c35863)) (.fork (leaf 0x10c17b) (leaf 0x18c711620))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1035ff260)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xd8daa248)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x12fe5827a)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x11e21c07807)) (.fork (leaf 0x1ee1fc3c877) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xf85e925a)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xced96242)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125643274)) (leaf 0x2023846f8d9)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb5d642c6)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x10d613424)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12781e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x13ee764ea)) (leaf 0x1fe3e47b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 55 [56, 23, 119] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 17 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(prev h 4 7 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 23 6 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 11 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 8 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 1 5 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 40 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0x7e07c)) (.fork (leaf 0xfa1e43a865) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xf3de03be)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc7d8830e)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11f637270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x119802)) (leaf 0x1fe1fc3b86f)) (.fork (.fork (leaf 0xd216424809) (leaf 0x10960b264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xdcdb2362)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x134e6227c)) (leaf 0x1fe3bc7586f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xfcdf225c)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xd45a1246)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12a64d498)) (leaf 0x1ca38c51863)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c815) (leaf 0xbb56f238)) (leaf 0x13623c4688b)) (.fork (.fork (leaf 0xe214426811) (leaf 0x11361f43c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x129822)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x149e8c288)) (leaf 0x4007c8f61e83a05c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 58 [60, 62, 50] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 6 6 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 63 [59, 55, 127] (by decide))⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 34 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 44, 76] (by decide)),(inc h 3 2 (by decide))⟩,(up h 69 [70, 71, 77] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 28 3 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 43 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x60040)) (.fork (leaf 0x1e21c437831) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0x1660dc19813) (leaf 0xf15db256)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc3d802fe)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x138840)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x2023c4608b1)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x2bd))) (.fork (.fork (leaf 0xae12423807) (leaf 0x106605262)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xdadae24a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13e84c)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x3205c0a813)) (.fork (leaf 0xf21dc3a869) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xfadee25c)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xd1d9c336)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x128649490)) (leaf 0x400708dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0xb85692d0)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x110619268)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1288a0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x1438d6)) (leaf 0x1f23dc748d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 56 [55, 24, 120] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 9, 89] (by decide)),(inc h 18 5 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 5 5 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 12 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 21 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 34 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(prev h 2 3 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1201c02803)) (.fork (leaf 0xfa1d42a835) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xf5de43c6)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xcb58f240)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12263d272)) (leaf 0x1fe3846f8cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb355f2bc)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x133836)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xdf5b724c)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x140850)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xf21a42c849)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x10b13f) (leaf 0xffdf825e)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0xd65a5246)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x12ce524a2)) (leaf 0x1de39c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x11d80a)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x115623444)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x12a824)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 19 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 7 (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 13 4 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 22 6 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 10 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 35 5 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x4e01c)) (.fork (leaf 0xe21bc34851) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x760dc19823) (leaf 0xf05d9256)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2342682d03a03c0700d80a) (leaf 0xc257d23c)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11ae2e26e)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x19a31446885)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x2b5))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x104e02262)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xd9dac248)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1c21842e859) (leaf 0x130e5a27a)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x12223c0880f)) (.fork (leaf 0xfe1dc33857) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xf95eb25a)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x10b121) (leaf 0xd0599244)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x13b846)) (leaf 0x1c237468861)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x11b886)) (leaf 0x18e29c47887)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615428)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xe2dbe24e)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x141e7c284)) (leaf 0x1fe3dc738b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 56 [55, 52, 40] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 13 [14, 15, 5, 29, 45, 77] (by decide)),(inc h 5 2 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(inc h 24 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 11 7 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 59 [63, 51, 43] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 20 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 5 (by decide)),(inc h 9 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 67 [71, 83, 99] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 41 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x3905a0ac15021012)) (.fork (leaf 0xf21d432835) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf4de23c2)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc958b240)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xb215424819) (leaf 0x139842)) (leaf 0x1c237c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb155b2b4)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x10a60d264)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12689c)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea19431825) (leaf 0x136e6627e)) (leaf 0x114a27))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xfddf425e)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xd55a3246)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x12be5049e)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xbc5712e0)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0xe214424811) (leaf 0x114621440)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xe9dcc252)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x14ce9228a)) (leaf 0x2023fc7d8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 19 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 7 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 0 3 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 25 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 38 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 10 5 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 35 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 3 4 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 16 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [128, 125, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x6604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf25dd3b8)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xc5d84306)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11e635270)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23a46c8c9)) (leaf 0xfe1ec3783f)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x1328b4)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xdbdb035e)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x133e6027c)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x13a2540e815)) (.fork (leaf 0xf21d434859) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xfbdf025c)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xd2d9e33a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x12964b494)) (leaf 0x3846f0dc1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xba56d2d8)) (leaf 0x1922a448889)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x13583a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xe65c5250)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x144858)) (leaf 0x4007c8f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 18 7 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 6 2 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(up h 63 [61, 55, 31] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 12 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 37 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(prev h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 2 7 (by decide))⟩,(up h 68 [72, 84, 100] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 15 4 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x9211404805)) (.fork (leaf 0x10c175) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xf75e725a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0xccd92242)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x13a8c4)) (leaf 0x1c237c4f85f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xb4561234)) (leaf 0x18a23442805)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10c611420)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0xe05b924c)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x13b66f280)) (leaf 0x3e83f07c0f51e43906a074))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1b634c2d853)) (.fork (leaf 0xfe1ec3583b) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x1015fb260)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xd7da8248)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x12de544a6)) (leaf 0x1f23c4748e7)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbf57723a)) (leaf 0x11718d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11762726c)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xecdd23a2)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x1478de)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(inc h 8 2 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 1 2 (by decide))⟩,(up h 66 [70, 98, 2] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 26 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 39 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 23 2 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 11 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 4 3 (by decide))⟩,(bitC h 5 1 5 (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 17 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023e4788e1)) (.fork (leaf 0x1de1c43784f) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xee5d5254)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xc0d7a2f2)) (leaf 0x1622444788d)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x118e2a26c)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ce38c33863)) (.fork (leaf 0x104a07) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x102dfe260)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xd85a9350)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x12f65727a)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x9a11406805)) (.fork (leaf 0xfe1e43b837) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xf7de83ce)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xce595242)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x124e42482)) (leaf 0x1c237c6c8d1)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xb55632c4)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0xba1442680d) (leaf 0x10d613266)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe0dba372)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x13e6754e8)) (leaf 0x1fe3e47b8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 55 [56, 39, 119] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 17 6 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 4 6 (by decide))⟩,(up h 72 [71, 70, 88] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 23 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(prev h 11 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 8 5 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(prev h 1 4 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 13 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(prev h 40 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0x7c078)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf3de0258)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xc758730c)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x11ee3646a)) (leaf 0x1c23744e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x2023fc7c8f7)) (leaf 0xfe1dc3785f)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x108e0a412)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xdcdb224a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1346614c0)) (leaf 0x1fe3c47786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xc216410819)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfc5f13e0)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xd3da0246)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x10c15d) (leaf 0x12a64d276)) (leaf 0x1ce39471863)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xbad6e238)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x11361f26a)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xe7dc8250)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x14968b288)) (leaf 0x4007c8f61e83605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(filled h 59 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 19 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(prev h 6 5 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [112, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 10 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 3 1 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 28 3 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 15 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 43 6 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x5d03a)) (.fork (leaf 0xe21bc28831) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xf0dda3b2)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xc3d8023c)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11c63126e)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xa20840880f) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x2bb))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x105e04262)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12589a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x13165b4b4)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x19e23c2780f)) (.fork (leaf 0x1ee1fc3b837) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xfa5ed25c)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xd1d9c244)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x128649276)) (leaf 0x20238468861)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xb8569236)) (leaf 0x15224444885)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10fe18268)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xe45c124e)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x143856)) (leaf 0x1f23dc7a8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 56 [55, 40, 24] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 18 4 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 5 5 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 16, 40] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 24 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 21 2 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 2 3 (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0xfa1d432835) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf5de4258)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0xcad8e240)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xc216424819) (leaf 0x121e3c272)) (leaf 0x1c237c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb2d5e2ba)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x10ae0e41a)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xdedb636a)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13866927e)) (leaf 0x1e23a458871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xe21a428849)) (.fork (leaf 0xfe1f43d83b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xff5f725e)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbdd742e6)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x11562326a)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xeb5cf252)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x1468dc)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 19 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 0 6 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 13 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 38 7 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 22 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 3 7 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x42004)) (.fork (leaf 0x108a0f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xefdd8256)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xc1d7c23c)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11a62d26e)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x13a25446885)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2b3))) (.fork (.fork (leaf 0xca15422805) (leaf 0x1318b2)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xd95ab354)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xc21742c851) (leaf 0x1306594b0)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11e22c0780b)) (.fork (leaf 0x1ee1e43b837) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf8dea3d2)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x108121) (leaf 0x122894)) (leaf 0x13225c4a819)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x126e46274)) (leaf 0x2023846e8d1)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x11b806)) (leaf 0x18e25c47887)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10e615266)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xe25bd24e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x1428d4)) (leaf 0x1f23dc5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 1 (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 18 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 5 1 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 11 6 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(prev h 36 5 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 20 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 3 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [75, 74, 12] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 33 7 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 67 [71, 75, 99] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 14 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1ea1f43c875) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf4de2258)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x120890)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11fe3846e)) (leaf 0x1c237c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xb0d5a2b2)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x109e0c416)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0x12681c)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xea19431845) (leaf 0x13f8ce)) (leaf 0x1fe3bc5786f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x15229c14827)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12f8ae)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xd4da2342)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x12be50278)) (leaf 0x1ea3a4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xbc571238)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0xc214424811) (leaf 0x11462126a)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xe95cb252)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14c69128a)) (leaf 0x1fe3ec5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 19 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 0 2 (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 25 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 10 4 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 35 3 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 3 4 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 16 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 44 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x64048)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xea0d419825) (leaf 0xf1ddc3b6)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xc4d82302)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11de34466)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1c2364688c9)) (leaf 0xfe1ec3785f)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x132834)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xdbdb024a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13365f4bc)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1322540c815)) (.fork (leaf 0x1f21e43b859) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xfb5ef3dc)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xd2d9e244)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12964b276)) (leaf 0x400708de1b836050060)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xb9d6c2d6)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xe214427849) (leaf 0x111e1c268)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xe5dc4386)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x146685286)) (leaf 0x1f23d46c879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 18 6 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(prev h 5 7 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(up h 63 [61, 55, 47] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 12 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 37 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 21 4 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 9 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 34 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(prev h 2 6 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 27 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 15 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 42 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x3205404805)) (.fork (leaf 0x108175) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf6de625a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x121892)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13a844)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xb3d60234)) (leaf 0x14621441803)) (.fork (.fork (leaf 0xd61342580b) (leaf 0x10c611266)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xdfdb836e)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13ae6e280)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1f61f43d83b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x1308b0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xd75a7248)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x12de54278)) (leaf 0x1ce38c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbed7623a)) (leaf 0x3183305609011a2284200c)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x116e2626c)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xecdd2254)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14785e)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(inc h 20 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 1 1 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 39 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 11 2 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 4 2 (by decide))⟩,(low h 70 [69, 72, 66, 86, 102, 6] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 17 3 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023e4708c1)) (.fork (leaf 0x1de1fc3786b) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x760d419813) (leaf 0x12b826)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x11e80c)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x1378be)) (leaf 0x1f236464859)))) (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0xf21d434865)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x158880))) (.fork (.fork (leaf 0xca13422805) (leaf 0x103e00260)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xd8daa352)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x12fe584ae)) (leaf 0x1d2394648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0xb21240c809)) (.fork (leaf 0xf21dc33837) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xf85e93d0)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0xcf597242)) (leaf 0x32c3585b09e12e24843016)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x125e44274)) (leaf 0x2023846f8d1)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xb65652c8)) (leaf 0x18e23c44887)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10de14266)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x12789e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x13f6774ec)) (leaf 0x1fe3e47b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 55 [53, 63, 119] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 23 7 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 11 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 36 4 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 20 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(inc h 8 7 (by decide))⟩,(low h 75 [73, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 33 5 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 1 6 (by decide))⟩,(up h 67 [68, 71, 99] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 40 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x7f07e)) (.fork (leaf 0xfa1e43a855) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf45e1258)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xc8589310)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11f63746c)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x119882)) (leaf 0xfe1bc2f83f)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10960b414)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xdd5b324a)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xd219431845) (leaf 0x134e624c2)) (leaf 0x1fe3bc7386f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xc21741081d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x154878))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xfcdf23e2)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xd45a1340)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13c848)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xbbd70238)) (leaf 0x15623c4688b)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x113e2026a)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x1298a2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x14585a)) (leaf 0x4007c8f61e83a06c0b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 58 [60, 62, 42] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 19 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 6 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 63 [55, 47, 31] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 12 7 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 21 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(prev h 10 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 3 3 (by decide))⟩,(up h 69 [70, 71, 85] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x43)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x760cc11813) (leaf 0xf15db3b4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xc458123c)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11d633270)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x2023fc608bf)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x2bf))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x106e06262)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xdb5af24a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x13e8cc)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x1a624c29813)) (.fork (leaf 0xf21dc3a859) (leaf 0x152874))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xfadee3da)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xd259d244)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x128e4a276)) (leaf 0x400708de1b034050060)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xb8d6a2d2)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x110e1a268)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xe55c3250)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x145683286)) (leaf 0x2023e47a879))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(forced h 32 0 (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 18 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 5 6 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 31 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 21 3 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 9 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 2 4 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 27 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 15 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 42 5 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x2a04c02803)) (.fork (leaf 0x1ea1f43a835) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xcbd90240)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x122e3e272)) (leaf 0x1c237c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x11a804)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x1338b6)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xdf5b736c)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x1408d0)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x19a32c2684b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1005f925e)) (leaf 0x1181c5))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xd65a5348)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d653278)) (leaf 0x1ee39c718c7)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x11d88a)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0x107151) (leaf 0x13683c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12a8a4)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 58 [62, 26, 122] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 7 7 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 13 4 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 22 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 35 6 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x5a034)) (.fork (leaf 0xe21bc34831) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x760dc19813) (leaf 0xf05d93b0)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x10311b) (leaf 0xc2d7e23c)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11b62f26e)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x16a2944a885)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x2b7))) (.fork (.fork (leaf 0x107145) (leaf 0x105603262)) (leaf 0x3a0680c918c31044048))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xd9dac356)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc217428821) (leaf 0x130e5a4b2)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x13e23c0f80f)) (.fork (leaf 0xfe1dc33837) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xf95eb3d4)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xd0d9a244)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13b8c6)) (leaf 0x2023846e861)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb7567236)) (leaf 0x15222443885)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x134838)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xe35bf24e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14267d284)) (leaf 0x1fe3dc6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 56 [55, 52, 24] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 18 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 12 0 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 11 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(prev h 36 6 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 20 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 2 1 (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 41 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x790da1ac35061092)) (.fork (leaf 0xf21d42a835) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf55e3258)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc9d8c240)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x120e3a272)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb1d5c2b6)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10a60d418)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xde5b524c)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x13766727e)) (leaf 0x1e23bc748b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xfe1dc1f837)) (.fork (leaf 0xfe1f43d86b) (leaf 0x15587a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xfe5f525e)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xd55a3344)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x12c651278)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xbcd722e2)) (leaf 0x19a2744688b)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x114e2226a)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xea5cd252)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14d69328a)) (leaf 0x1fe3dc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 19 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 7 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 0 4 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 25 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(inc h 13 2 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 38 5 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 22 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 10 5 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 35 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 3 5 (by decide))⟩,(up h 70 [69, 78, 102] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 16 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0x73)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12c828)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xc6585308)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x11e635468)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1c2374688cd)) (leaf 0x1fe1fc3d86f)) (.fork (.fork (leaf 0xa212422809) (leaf 0x108609264)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xdc5b124a)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x133e604be)) (leaf 0x3d83f0780ed1d43905606c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x13225c0c817)) (.fork (leaf 0x1f21e43a869) (leaf 0x153876))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfbdf03de)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x123816)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x129e4c276)) (leaf 0x400708de1b836068060)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x11c808)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xc214426849) (leaf 0x1358ba)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xe6dc6250)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x1448d8)) (leaf 0x4007c8f61d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 6 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 63 [61, 55, 127] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 37 5 (by decide))⟩,(low h 118 [117, 120, 114, 126, 86, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 21 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 34 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 15 5 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11221404805)) (.fork (leaf 0xfe1e43b867) (leaf 0x14f86e))) (.fork (.fork (leaf 0xee0dc13817) (leaf 0xf75e73cc)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xcd593242)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x124641274)) (leaf 0x1c237c6e8d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xb45612c0)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10ce12266)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xe05b9370)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13be70280)) (leaf 0x1141f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe37c3f85f)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x15787e))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x101dfc260)) (leaf 0x1ae32463887))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xd7da834e)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x13d84a)) (leaf 0x1f23a4738a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbfd7823a)) (leaf 0x11e22c4380f)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x117e2826c)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xed5d3254)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x15369f28e)) (leaf 0x2023fc788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 1 2 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 13 6 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 39 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [47, 63, 111, 127] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 23 3 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(prev h 11 3 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 4 4 (by decide))⟩,(up h 71 [69, 67, 7] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13dc03e880a9c5338b471489f29c5b27946fc89e69c5338a44ea89e29c53389471489d29c4b27146f889c69c5338a47118e271382270c4d589ad1c4a254c4b98ca7134638ae4c888651325329e65389889c4b26b44d5894910ba252a713ce231c4e2562711ce231c32250a711ce23195a24ca711ce1f1c46248a714ce1b1c51387e70d8e1f1221386e70d8ded11f9386e70d8e211c2e239c47488df11c2234445e88b7107e22e2714ce291c3e388c7138e19195a26a46538989134e264c4c88911124624cc4a1895912e6254c4aa8949129625044988921121e241c48481150aca2032653ce271c3637b470f8e23195a38646ad8ca71c3a255c473897111fa262c488896d1246254c49989429c4f389c70c89449c4f389c65689349c4f388c71389249c47387c71189149c3f387c6f688fe9c3f386c70f88ec9c37388470d88d29c43232c6f588cc9c3b38744bc4e299c5238646568e271c4637b470f898d131e25e46ad8971194e255c4a28935124a245447f88eb1c3b237c42488e0994f25e44a4885b1295356e4bc895f10be2582714ce291c46389c70c8cad1bda386c4ba897712be25846ad88ff122a249449a894512ae25644a489431266248c48888fd194e234c47380d911bd329e4658ca71199356e70f8e1b11d623b447088d31ab62332714ce291c3232b47138e231bda387c70d8e1712b625744a48945126a24944898915120e23fc47588ed11be235401088b71179388e6f68e23120137b647a8ded11ed38a670c8e29128d386649c8df7127538a66568e29126d32b64948def125538a67138e29124d389e7138e23122e2464483890111ea32b447b4e299c52389c48d4e299c5238644824e299c5238744794e299c52388446e4e299c5238944644e29992e325445a4e279c32388c4814e199c3a38644784e1d9c42387446d4e219c4a38844634e25992a324c4594e239c32387c4774e199c3a386446c4e1d9c4238744624e21992632444584e1f9c32386c46b4e199c3a38644614e1d9922323c4574e1b9c32385c4604e19991e32344564e17991a322c4554e139c26315270acc531c27207c6284e079c0e2ce2708ce07166d383e7038b349c1b381c5994e0b9c0e2cc2704cb2f1c0f205c5964e05801222140054e038012220c0054e01801222040054dff800a21f40034dfd800a21ec0034dfb800a21e40034df9801221a40054df7800a215c0034df58002214c0014df3800221440014df18002213c0014def800221340014ded8002212c0014deb800221140014de9904220644194de7903e205c4184de5903220844174de3902e207c4164de18f32002a6efc797001537763ca800a9bb71e4c0054dd98ef6002a6ebc779001537563bb800a9ba71dd40054dd18ee2002a6e7c76f001537363b6800a9b971dac0054dc980161da40044dc780161d9c0044dc580161d940044dc380161d8c0044dc18e2a001a6dfc713000d36f638880069b771c3c0034db98e1a001a6dbc70b000d36d638480069b671b8c0034db18dc2001a6d7c6df000d36b636e80069b571b6c0034da98db2001a6d3c6d7000d369636a80069b471b4c0034da18da2001a6cfc6cd000d367636580069b371b240034d99800e1b1c0024d97800e1b140024d95800e1b0c0024d93800e1b040024d91800e1afc0024d8f800e1af40024d8d8d4e000a6c5c581001536262bf800a9b0f15f40054d858af6000a6c1c579000536062bb80029aff14540034d7d8a26001a6bdc511000d35e628780069aef14340034d758a16001a6b9c509000d35c628380069adf140c0014d6d800614040004d6b800613fc0004d6989d2000a6b3c4e70005359627280029ac713340014d618996000a6afc4c90005357626380029ab713140014d5987d200226abc3e7001135561f280089aa70f8c0044d5187c200226a7c3bf001135361de80089a970eec0044d49877200226a3c3b7001135161da80089a870ecc0044d41875e002269fc3ad001134f61d580089a770ea40044d39874e002269bc3a5001134d600483a3001534ce00483a1001534c6004839f001534be004839d001534b6004839b001534ae0048399001534a61a480049a4f0d1c0024d25868a0012691c343000934861a080049a3f0cfc0024d1d8636001268dc3190009346618b80049a2f0c540024d1586260012689c3110009344618780049a1f0c2c0024d0d86120012685c3070009342618280049a0f0c0c0024d0586020012681c00505fe001a680c00505fa001a67fc00505f6001a67ec00505f2001a67dc2d7000133e616a800099ef0b4c0004cf585a20002679c1ef000133c60f6800099df07ac0004ced83d20002675c1e7000133a60af800899cf05740044ce582b60022671c159001133860ab800899bf05540044cdd82a6002266dc151001133660a7800899af04d40004cd582660002669c09d0009334604d8004999f02640024ccd812e0012665c093000133260488000998f023c0004cc5811a0002661c0010116000a660c0010112000a65fc001010e000a65ec001010a000a65dc0010106000a65cc069000132de0338000996b01940004cb380c60002658c061000132be02f8000995b01740004cab80b60002654c0410001329e01f8000994b00f40004ca380760002650c0390001327e01b8000993b00d40004c9b8066) (q (ReplayFast.packedGroup 6 0x2034094885902553f6e7ed87d110213ff6406807902513fee408821104913fe6163881c9c97392c4074ff799be06ec72888129feb06946f34ff38aea20327f8c4df0e0a15327f7c823019602f46f18427065e119a788c42505023c427f6ce2f00ee01ec7b9881c9fd7028c7f4c0b11bc53f9e7f2847f104d3f963f5882508f6204a7f1c8230f123b543f24fe1859220727efcfdb08863f763f288229fb73b5422588229fb304bc4064fd790223f442f9821110253f563ee88229fa703a441d80ec9fa3091c4084fcf8c92191440888130422091a7e6c467110e11927e5c46510453f262f385ed1f8f097c4094eed9dda20927e2c16f03b13f0e40e8285058d3f061af835506b61d547dfc6b310393ef626a85be9f77209c3fe87c50c921fda752c42b1d4a208a7dcc81d05be3ede13d82c69f6b1bc43728de49f6720342b9888b0ae13ec6093880c9f5f02ac0508de29f5b0a9c40d4fab901a15cc44985749f531d543ab871f0e5e37927d3c4290856181a7d2c24510213e8e3d287a71bd13e862a7855710553e7e4068f431bca154c2b94edf8b2a3b7a7cec825069a11c42158f789f371adc35d84169f33205440485df0cad3d3e7a788249f2f38d4057860e9f2b209421484909f27202c27a8f918cce12fa7c7c2e1082d3e3640882711ef53e06412834d1f013e2e29786069f133d2420f4f219efe3c847928f2910353ab64088ead0c493e1e11187b90c0d3e16412834d1ea53e0e297858b0c1d3e0641284711ef13dfe3838f7d867a206a7bdc2431021391e41187fb1c8d3dde40588431eed3de624988249eef00ac4054f759036199c26c878d0d5e1a227b9c80d0e4215b27b4cf6917ad3d9e7b38c249ee33da45ec4f6f9ed22f6a7b6cf67184d3dae40687190ab615c27b4cbd31bfa2f527b3cc211c06308a77dc5cd1df53c4e7898bea9ecb3c4c5f64f639e262fba7b0c387094e106a7afcbfb06e62ff27aecc3f080231027adc63f0c8a191c40888270886090a7acc417083634dc7a44f5786a20c327aac227101d3d4e238848c9ea320941a5847109253d3e400882708e612427a6cdfd1bc53d2e70083b09e930fd41f68de69e8f191432e4f458c72204a7a1c51f0a6a37927a0c24b10213cfe393882506ba207279ecdfb084e0c3279dc80f0852089a79cc82709523c341fa8de69e6f157408588129e6b195c40a4f338f723cc624488249e5f11cc2464f2d902a201c32b4f2b855a206a794c8070e421abc3aa4f2790360aac43982ae9e4b0cb41928de29e4718fc32e4f2186520c846f14f1f88e6209278ec8271a22344c2564f1b891e209278cc7b91e2f122c4124f158b3a06744084f1397ce37fc5f44eb38ba63aca788c3d107613c3e6ab81e09e1b12a46a884ac9e1707f41184f098fc6208a783c7210e460b1a782c80b015e05dc0134f0382e6088c3034f018e66379277fc71b0e4a379277ec7f5104d3bee2e58de89df3179c3064ef79c6a14a42928ef5824e3bce03b880a9de31f8445187dc9ddf179c3064eed884e1222772ce010f363b92775cd4d1bcd3ba637a86eb1bc93b9e02984db10153b9633887729dc735c46f24dad9b5a3792770c7291bc93ab67568edf8b3637a276ec77f0f0a37a276dc26b1cb53b660fb84169daf1ca438c875a9dab1f2c3e3881108a6209a769c35f06b61d54768c6af10393b3e05482269d9b0f5c1ec8ecb89be16fa764c35d09113b1e1aa8353101a13e440e4ec582fe0762761c0a7024d3b0623a87eb104d3afe0f08ebd83763aee0e18de69d731c0437f86f901ce015c40d4eb79c6a02a43044eb5895e209a759c5d7037e37a47018de69d6308ac4074eaf895a209a756c8110b2a17a43124eab8cae2052754c65710293a9e158881a9d4b1ee421b880e9d47322464c4e399c722eca750ce3917613a7e71c8bae9d3b38e45d64ca7994e29da74dcca714e93a666538a729d2f329c5384e95994e29ba749cca714d938a67148a049c5b38b44f84e919c5a27ba747ce2d13d93a3671689ea9d1738b44f44e259c4a2742744ce25139d3a1e71289cc9d0b38944e54e839c4a2722713ce27137d3a0671389bc9c47388c4d04e7f9c46267a70fce1f12d539f670f89689c6f38dc4a74e7b9c6e253270cce19127d39e670c893c995b32b44974e77995a24b270dce1b123d38c6718890c9ceb38c44854ded9bda23ea739cded11f1388671088d09ce338844674e179c2e22fa737ce17117939b664588a89cd720843de4e69903e1202733c81f0871399640b828c9cc7209c1fa844d095d36766ce87171bc939863aa87571b3a22846f24e5f845e203a72ec80b004e20d40144e5b8cba205272cc4d509c2395e018880a9cab110c4084e53902611cc0dd821904c139462f385f31c9f09244084e4d901e392e2c286069c931e143f24e478f8a1f7a722c8191016207414486749c87165c2d08de89c8309ec1534e3f818a012c0794e3d87e60fec6f34e3b901e02a41154e39975237d45d54ca794d237cc5354e279c4626947138ca69c67033406788111bc615146fd8de49c47387c7118e329c4f388c71389729c3f38dc70f89509c47387c71189549c6f25244a58e35815a203429980b3101538ce4b78985130e356c4b44e1f9c3e38644a04e1f9c3e32b44984e1f9c36387c4904e1b9c62386c4874e31920e2424717c081101a) (ReplayFast.packedGroup 6 0x1824407519f8c4e20428cec6251021466e306880ea333182c40751978ade20328cac6a5103938ce05f8e32a3271a3440d4df19be204da8c8cdfd0639463e2558826a31b096c409518b8962209a8c4c6931035461e114880e9bdf37bc04a518588d6208a8c1c46910453bc67788822a3031244412517f8ae220328bec56d101945ee261880aa2f3181c4075177825a20328bac2cb103945ce6fd830ca2e304a4406516f805e202a8b6c027101545ae6f78504a2d31a4440d51678d16206a8b2c68f1035458e344881a9d67072c7595161840617dc408515f83ba07640e181bb1a76379a8aec815100e456e32d8814a2b30b8c20b515790461ed43c18fdca2ab1a8440e5153815e3b0602880e69fcf3f9c7608812a2a3207416482c705ca389a8a7c7870f0237a28a6c81b0f76373c6f286790d19452e05e80cb1bc545266fd86ce9c83206c19c82e100a239028a3c7ab0f5220aa844c44321c53b5676a9088a1a715b47f98d9b1b6a434a8a2c80f0a4a39328a1ce03078e113c1e04df39be607c28a0c5e71fad388671088e4a16f42dc53e513fa16e29fa89ed0b7150144ee5678ad2a2732b3c56a5137959e2b4289acaf715f544ce57b8afca2632bdc57c50b5a16a2c2a897d0b5161944b685a8b08a16742cc5e650b1a1622fd2857d0af183942b68568c2ca15742ac61a507ba0f6316a83ed07d18c542a68548c72a25742dc5415129a16e2a12893cacf15ad44965678ad8a2472b3c56d512195ee2bfa88fcaf71601447657b8b02a23742d45875119a16a2c4288bd0b3179d44568598bd0a22742c45fb5111a1622fe2887d0af183d44368568c2ea21742ac61b5109a16e2a1a883d0b5162544168548c749c5b38b45015103a0f63172880d07d18c938a67148a1ca1ff203c86d86070a6e379287ec2e3072d43ee68e8d1301d93b562228ed5104543e64128473092143de41186ff0fc543d620384091bcd43ce25b84b5105543c603f81d8a1df204c065823921db409c12f50eb9d4a10a43ee50e99c6a14bc073804f1015439e2c58585101601dc76250e58b16202a871c467104543862e08d870b7d437e3c490dd8bc616fa86dc80f0c1a35d430350bd901e38d429190bd044d43663e28826a1af38bc03f856ca1ab02d46f150d39afa3792868c759219f15b42b88dbb1e8543363c48791082d432e3e287f4a193162c2c2858f101601dc0ed50c7901e183c7c185851d8a202a862c82708e6204a7edcfdb09321fe2861cf3b19ba3ac2860c5e70c1d37b60528deca17f154c2ad8de4a177081485d50bd82ee202a85dc169205d42e6260880a9dbf20446f48edf0bf21892740c5890b0a3d52713c2b5057220a2737c4710959385e307880e9c63202c0138837005937b60b4820b046138960818de29c3b38744c04e299c5238b67168e2513aa278270ece1d1ab639f44c14e1d9c3a38844728ded1c62386c6568e191c6e356c4b24e219c42385c73688a7114a39bc45b8839117138967128e271cfe264c4c88e81135621944d650b794f2413453d50b5902a2c1c80a8b04a1672f246fd8bcaa1632094858880d17e20d7c5f950b197e63cfc5f850af9832380460d50ad985641a461450ab9862381461950a9a152204c4128c711d8231ba854cc711fce31ba83dd07b104941f662f8c6120fa42267ed8826a0fb41f48448822a14f081411450a58a323792851cf491d6942867528488a13f13642c585bea07f105c0f0841b1a7605a481f509d967619a459e509b969a2d3c343867d105542660178013001a20a284bc0c1018a20a2774c8231036379477487df1b5e1a2a84ac8111a36346412050938b0a3b32848c623102141fe409863f20fd423e8249036a11b37fc6f2508b8bda0844408508998be1114630508782d605f47a450858c1e203a841cc81190542062218468a0ff179c7a2507d98be3b54630507b98ae3a9462c50238bce408a83cc261102541ce2f885eb20e6204283bc18b030e20a283ac299105141ce40982690422098277ac60b0c1a38d44478ef4a0e306340cb8de6a0df203c1138e5f086a08046f1506d8836350c20b506b940e16745045037a06e0782834c3d907ba208c3c7881aa0cf12fc405505f904e3f6c82f5065855220f475350639bda38c2830c823066e119a82fc7f7104d417659d86731679416e5a68b4f05260a74414505983fa397a82bc82506aa123282ac813204e378c103825aa0a714e429d8de4a0a31fe4413504f8f863c22826c5e51029412e0fd81dca093175c0e28812a08f1a8c40e50458fe6209a808c0b71015405680a9010a08720941a58488a083106c20b8d51207f350c6f3503d901240ee35b8754a07320741658843059940de42081dca06b1e443c4841ea0671914324881303fa2042818c36506d6378a817c22d101d3e2e2c58f8aa05b01dc0b581d8a0573fa406580e8a053203c0528eb09d9b0f54766881aa04f03e407f8de2a04b208c37f8ed50fc5408e408863f0c494086409825d19a2098280fc1930312379a80ec48d10493fa67e980e710aa3fa280dc44308c940660fe82110c1d405e40781fd0459405613586471025404e13888152023192c408500f80fe049a806c0bd014603c2805c6790cfe3e82804c6ed0dee3792803c1071e6e378a6d0c7591b421d52802c18f032220a2801c6450cb5400612f88129fff))) (q (q (ReplayFast.packedGroup 6 0x485e7cd921585de206a909c4f1105544ae8958b86a4232dac5c3520f96d62e0a704cb4116a538365a08b58a25b44b47064f699ed2382289bd12d1c1144e655091389ec73d8c89b4e1b954244da7b6cf6d151d42de85b8a8ea21b443451e510b944628f2855d10d148542c65118a429cef27ec5064e8b93f6284a881d1031d153a0e7418e8aa25744ac894d1291cee44be8978f699ed23d967b28f639ec642c47b6cf6d215b42b4886ce8d22193bd677a880c9d1b3a3485550d19b424342746ce8d2216440e70e91029c43388470d51f79c4247da70fce211c3d47e671091f8a257388489551299c4244a273bce211ced44be710912e9ed338847b44f659c423d927b1ce211ec542c671090b09edb38847b650ad9c4242b2886ce21221942ae71090aa9d1b3884746510b9c42442a881ce212205418e7109062a0fb388483e4e1d9c4238728fdce2123f539f67108e7ca41b194c33b520b8f5a16a2904c7ad0f41481e13b8484a40b09dc1b1520384ee10f2900c40b05ed47fe2058182a3fb102c1474e238906043a70fce1f1c4547e670f899aa3f7387c8fd4e7d9cfa47e28fbce7d23ed418e8318996a0fb41f44cb4e1b9c36265a8fdd063133947e683e899ca3ef386c4ce4e1d9c363872882d10518f947d68828c7a9c27311c70951f3988a384a73ccc471cf139ce6228e78a21f443c61e4e199c3230f288ad1151ce539ee73d8e72a3e3445460251ef9cf6301271ccb931c7138de5c98e36a3db2e4471b51eb96ca2dea8f4cb6316f544765b28b7c9c0f381c5a55109a2122d2a891d1232239446e891911a9ee33dc488d51e795322ac28f2ca991565329e5268ca6a0f7293c6535113949e444a714ce2914693a267148a329cff39fc7444e239c4641ea831d06312f9386e70d897ca0fb386c83e51e398fe320a738c8b71ce139b645c8e70a20322dc8804cad91724402857d0af1875445e88b8cac9ce7445c6034e75a22e3002859d0b317fd32b68598c029c37386c4b24e1f9c36387a831ce1b20c544166369104a15331ac8544e13989e384a73ccc4d1c2538566258e14a21f304c8874e199822443a88acbc1222939ee5df91149c732e9c71c4e37974a38e2750cba31d413a4e5d08ea09d3f2e7c74f513f973a3a7a74ecb9b1d3944f65cc8e9ca25744ac5b65129a2522d52895d12916a139de73b8b42a25339dc59f4e079656381a884cb291c0d38465938e10a2632c947084e0f9646383a85acb211c1d383658f8e0c9c172c74706512fa25e382a704cb191c1539de73b8e08a25f39dc58d511d95ea447288dcaf32239447e578911ea2332bbc88f512195da4482883caeb224144ce5749132a26b2b9c8994f699ed244d2896cae3226939de73b912c9ed339dc5725123959a448a7b8cacb2245449656491249edf2b1c8925127958a449a789cac3224d44e65609138a2772afc89c4f659eca44ea89bcabb227539de73b91369ecb2af473bce77153d3d8e5518e779cee2a32858ce771521329e5328ca6a227299c6534e9b94c63a6a888ca611d353a6652f8e989ecf297474c4e9794b63a5a74aca591d2d3db67b68e94a16f295474a4e779cee42da7b6ca571cef39dc51d50ad947e39de73b8a20a21b289473bce77141542ae5078e779cee27e2746ce7713f93a464ef8e909d1f2774747510ba2163a32745c9d91d1939de73b8e8aa21739dc4ed4e8993763a2283dc9b91d113a1e4db8e869d0b26d47435103a2063a12741c9b11d0939de73b8e82a20726cc73bce771329387673b89989c3f387c70e4e7d9cfa387273bce7712f541f64bf8e779cee258a831ce7712cd388671090629d47321c7514e71914a39c2880c8a71ce1384e70991009c2b385483e4e139c26440a70ace1520f5443e887910aa15f42bc855510fa21e4432857d0af2159443e8878f6ca15f42bc7b3510f982e443a857cc15215d445688a9110a22f445c88950b3a16642c288ad1151ec5445e88b8f64a16742cc7895115a22a2f9288bd11717c542ce8598be0a22b44547b75117a22e3dc2859d0b31ed144565e39114a22f2f1488b50b3978642ca704cb171c11447688e9106a23f447c88c5121a242446a899d133225d44d689a90b4a25b44b45709130a26f2ae489b4ca7994e442274dce9b22513a6674c912a9d2f3a5c89e4e959d2a44fa85bd0b714a63a4a745c9d71d153a0e4d78e829c37386c71b4e779cee39ea70dce1b1c3139de73b8e789c37386c6564e779cee247473a88e31ce539c67388e6d1175478619a91df8dfa206a8eec4df09c6476e71a80e6a3b33a94412514d990a321c7514ef59dea203a868d0d11019372e6e5914ca1df08d48774fa99dae3ea2769c3551da5475e2448824a17b149485e50e98a4a43a2788ce011e21400e80188149f173e2c4074fcfa02a3f3a7c1cf83101d475632b88149eaf37ec7ab51d39c5e13ea777ceef101d3f6e23188229fcb3f947ed4fcd9f9a208a8e8c65d10293dde7bb8e569e1b3c3441351cf9bee027a8e6cdeb0085472e70283eaa393098c40951c784ba204a8e2cdf902c1470e12c8812a383090440851bf8952209a8dec63d102546ee32d8814a373197c40a51b78cb220528dac635102546ce31b8812a363118c41151af8fe2209a8d6c573101946ae016880aa35300a440551a78c4220428d2c7df1045468e31d8812a343) (ReplayFast.packedGroup 6 0xc9c7e55395864e378a9c9cfdd113a3c229c8c16524b54e3e0b690f0a71b3524727538ba34a1fbc3ad5389a2964e0a9c3c4d922c54e161a7835922954e0e96f80ed0e023dd29c0ced310354dfe83485bea6fb41a49be500f86b6403a9bed0cd2502485e90b8754a6f717c48cc534187a64d029bcc1c303b94dde0bc937582d23d229b9c75911361d6a9b8d06d22bd4cde99b85c4a6df3ad42078fca9ae745f46b9917ea6db41b420d83cb26614bae408837b06ea4baa756c5e71d5949660b49258a6d710fc7e552cf90260834967536985c2105a7c7c3d51f1d38f640684f51c794d9e6209285187d4d9605d8de2a6c72edc35d8bb49c7b4bdc8be4e4190360f547205285a50a38f29b0c1c320f14d7e5a7887116994d7659d828916794d6e05781771ea94d662c190849e6f47e44c989910abe3cda9abc9930aba26429aaca9315494d4e5049315140d4d4651c8eb3146d4d3e5fd8bfd269b0dec1ba8de2a697257c06689609e6f25e48fb8f3712bd4d2602580c701d14d1e5c0887716fd38ce2c585c29e6f25e48fb91f912c2264479b8e32a203440425c8e70a68b2cec3368b3c9ccb207440586731cc94d0e5c08b7f057e0adc41453418792379a99fc80f02da3d52994c05726514cf62248fd09c8728247218a06a67737c44145339969e0a5c5a653379122171a99ad1351776382c89f8b4517162d5c5b74e338a7e38ca999d101097639c26a1cd43266335546f3532fa04e4632996cde3040e3ac2995c33910354ca619c80e6a64f16342c18de8a5a717ac9694ca5818e32946f18d091e4d4b5602a92d49d4f206c16d841d25c233e46a08ea6a64b3b9c02890e50b7d4c8e717917ca6432e0415e8b7ea63f452c076531d92be14fc4b0531ba29649c2989caa526254c66408914b1fa211446f1530d8abe4c3298bcd231bc54bc640e86af25e140a61009028a62b390c7029288a62744ec89a8e0aa3e338345ba8b8f1d2638245b88b8b23e14c467bf86f301da37946ff914aa61f1644405530da00e1554985cdfd1bc94c261ed8f8ea60f015c79280e6a60b01bc03a8828a6072fec39d8bfca603033c6f152ff8efe469297ecee11df94bee8038fc6a11b15148468de2a5e7169497951cd834247328b9c32d22e54be63369162a5ef14742988de49b5b36ec6d652f597f62ff41b4836f1bc54bce2d18de8a5e3199c8aa52ef8d5e1be43aa52eda5521b9c6f24e27903a45d47fc82791c4d4bae6f1914b04023f42713c0c50182389c8a550f5988243d461f52e98a5e202a973c80d1bca42fc28e8ff2a5cb38bc0ec52e3814e43948bc52e187ee0fbc6f352df81da211c07852dd81960c9407652db90461b9c8d28dab0eb54b666be91aca5af157c2aa8de4a5ab012c41452d38a42468275bceb7014e4392968c813040a4b3e0dd9078a59b469c6bd919c9d77204c407902f20f205a40bc8ebaa59715442ac882aa5932cec13e8b3ca58f28e40e28a36a58b09ec03d916ca49b1e349264d71901e17a42c1919a9aeb35d46b852c39b7637926b8cd7121214b06834921721993fee1298e4e9ca339447fd8812a57f203481391769def3bdc292880ca57b20448298de50bea467a95dc6452066204c1358e4ea5733d2471e8fbaa56f175c2e98de8a56b163c0bd880ea5670b8c1738fa8a563135426f880b24f6206a8b9c27922e54abe37f8fc0a0cb419440d527b903a0b8493d52ad878a0b8420e52ab8f6e1c743379148a5533b8493752a78a4645f2952cee10eb54a8e4139013237d4a867eb8fcf253f404c4134fe59a923f949428de6a53b203485f8ff2a537203485f8faaa5330f6c1748ed89de714942948ef310194a5e544908b15154a56174906ca527310471e8c3ea5232e045bf92750d2a20aa947ca09032a281a946c813037608348e45075852241d2933c1c124cd3b863978ee0a517035c0698de2a5133c547fa5095a12a48fc6f15287833620a2942cdf91f4549fe0b4927f250735246f3526185d24982940c78d249a433293fc1691dd6393a93ec0df1fa149ee40e807b1f6d49e641187b50f0a3f5293bc9930202264293acb810d362dfa939cb4f05362d32938cfd11a9e3d02937c75b113e1d5a7dbcfb7103949b666c8ff4a4d715346bc90b8a4d3209c41188050f8a3eec3d78fdc9b5b35dc6d6526780da076a932d01f1ef542e640590b9111a45ea931c7c52121498617982e324ba207292fcce11dd548967179224a4bb206c26b866722c5496e0ff8e5ea4b307fc81750a58a56429292bc3c30796379a92ad0c51021494e3c58ecaa4a331047d18c3ea49f38bc03f8077249d3e467c8880aa49f419c333881ca49b0ba440d4f9189ae3e42925cc410f4630fa772c7b50f063b92924c2871e95491e1408f4aa48b125c24e91c0a487125c24e8fd0a4833d346f2523f99a233348e0523da2ce1a0c33d882aa443204c7f390c5244148ee84a8de2a473354420f4caf995e003c414523790263acc8d1523597021a5c5bf523196c22d748f69230a4670ba41ed8416a4632ddc5b98b8d17123a4c8f8d13f177a2eec8f88e75181a3862917c4491f95431631f8649218948b6276882aa45706cc6f3522988de11dc913c8270c8a204a912c5d903b1488e3268641218948862f391a2a43f337c6f383c71a9a107a90ec44921c5486e3ab8dab1cc1486619d87011045)) (q (ReplayFast.packedGroup 6 0x3c063958f00a943178c754549f8a5e13d48be549d82de202a84ed35d213a2072a4dc52522f9526685f929b22fe1c6c7a1524d8f1a206c92682e105de2074a4bc7210ea9525698281dea92741a422e8fd4a923205431f91baa91f42cc607548d90461e347ea548b904e404c7575489902a521e32491ba9e0f3c1c390881ca90b01ec0ef548390462004412882708524202a40d04d1d5151fe5449161151551f640881fd28a1499693288109dc7519c771919ea61f203c71a80a7261e45e2a3dc4431d6951e676a845b1e1136265b3935f1c114d8e5c58ea128e24d8a6c3cde91b0e36248cf5477a32622648b353b399a24ecaa3ac3cf1e954d8ea169363177650ea712c0fb1c4951ce750943b177651c689f8e9f268e2e12a37c44308d9469e1408de6a0a7414c8d35263a4c62042a36c823066e46c2a35cccd1bc54f369e68822a8d3289c5148a1f251e39da6c3cdd11b0e37a2a33d19d1b66467a6aed1631aba46226a7cd4f1a9a3ad2a32d14b1e4a03a279ccf391a4a428a88ac2e107aa10828f6d1ed171a3a4c5de8b89227e2eec88a8b85227a2ee488b910f181a3d7e6078c091ebe42ca803c99313224d5c8038812a8c7379c1e1843f2305518656e9136a8bf3854a2ecc0b28b742bc6215459901639b400d8caca8af257c05f89609beb37d441554559d1e50329b5c3c326d5514e40688130aba0432a28d14b1fa1480e9018184a89f00648e7544d879610b48c1544b901e1614728919aa893458c97c94478512202aa22c1991bcd4f361ea93cca88728e42e78a36a8772ef488a8e75287550fea1f8b4ea883011c00791aaa87f1a145a6543d8dce1bcc6f252c9901e16442979178a6bb4d74964880aa877303470c52f394124bcc50354398dfa1be47e554379dc2209a94bca8915164a5c2f98812a86b28e451b85cf039e204aa19c5ef233550c66068e79181642baa17cccf1c9d50b66248f5d1ce550ae5a78681169950a640885e7233d509e9448a06a84b05ac0dd81e4a49f01dc405858b249d508e411831f08823f2aa10c3532795507e2a9855b20115076411878d0e0a3f52a0dc8270c922042a0cc63f0c8a20442218826a82f0f2c20b5415902207fc72f8cd91c9d35de8be8d771fe5504e0ec81dd19b64db2a08ceff22fd3bae66f8eeaa5cf3dac40692f725ce1c7c8be52c3a2fe35cc961540f80a203ba748d06908be3f52815c0512055329e413882508de4602894d013237547c6412846f1ef13cde412846f1ef147ee407817723f54d169a28f36a7a330e49e891f0a46330e49e89230a22f4f4488b53cfa79e4d14894512fa79e4d148974f65a79e4d147b250ada68a4f3c8564e8da79e4d147464e899d12329a83dce8920f5444e74491129c434d1471051f7a68a47da831d34520c541f69a2907c9c3b4d1470e4e7da68a39f2855d345279e42aa745d3cf1d15440e9a291029c3f387c74851f9a68a47e2895d3cf268a44aa73dd3d11cf544569e89114a21f30e48874e77a79e39da70ccc391c3142be61c90aea3df4f448f74e75a7a239d2859d3d1216544369a293cf22193d8e9e793451ec53da69a293cf1ed13db69a293cf1ed950369e789fea8174f3c5004e2d9c5a286a8fdd1fb101d40468088585101d502637c8f74a80f346c6928fae9aef35dc6da8de4a80b203c2f38f82a6db4db420b5403904a48a48c052c38eaa36843ac86f32585500680988270c9219144088edb10254a0e6a89282a133202c16c82c1058642629ffc811088e353472753fd9dc237943f48efca7f70d446f153879036199c9c353f983b207846558cef10514fde40690bf23594fd6357875c9c570b8c71553cba79620929f9c07906b63ec29f8d0690f62485a9f7ced50f8a3ad2833c80b0e521cbc852917b20ce15343378d791dc146be41387c5235d4be640d84d925f13bae6aa8eeaa7db201c40a53eb9e924e829f4c52f0b1618429f3d3a1248e3d229f2ce2f09f207629f1c3f5078e107a9f0c2830cd2206a915c1b724554f7e5c0869916fd4f76412845f078646049edc46f1bcd491e1e69246a7b3058c0b88de6a7af198c8a453d5901e2034412919922f2179c912881322fa11cc79f901ca7a744f474e920fa68e483a73fccdb1bcd38ae1eb84169c530d6c7685161841245844094e899c5a3a2450f8e29140e21ac5044e1fa68a387c4d689ab1c5639fa9a3cb95268e2e5a9e8cbdd27a2206c90c8bdea7a32f7437e8bde9c5b38b49e7c9f5256a27da9a2c8e1268a206c27188dea68b238402c88de9c5328647144e7fa3f239fa964d2c9268a206a9e6c3391f954f2e2148f30a6a34b1c9a88812a7931f0c8d253c790ea460a9e2c95f25162582740c8251fce46027dbc2e11f6e2072808c58720223a029e1cb3b05062cf29e0cd531bcd43b68768812a77f034406a8de29f6f01e47db53bd85d20bbc3aa53bb904a0d6c79853b9a04e471a9dbc4611fa9345607380f11a2a4ed66678de2a147428c41351fb816e3d5273ece7d1ab647ea9d9cccd1fa14ec613d916ca4b705a492d53af86b2378a9d6c8251f823cc29d5cce5230d4ea68369331083540fe20d83ed207d4e9e95b81e0a74b0f549d1c2e9082d4e8620d8873083d4e7e1ea9368a42f485c20b539d8e061bec8d8939b87aa206a9ccc9930ac2264292ec81b0d5e497297ec827259a4bf29cbc82321f6) (ReplayFast.packedGroup 6 0x46f2a54c41f19be52a2a28c725217d33564088e4f203e4a242e24fdf9cae20f48d44ea58852208c7528fdf1faa33549268ea9209a433266ac4291fbe3a94a46881b10463f5466a8f091daa51444089501043e088c21a8225086620346778e4f1fa233b48268e5b250a0d3c8a552859f6245dc0e9946b20f219147574ced8f1220346768e5b21de452c322834f250933b69348eeb274133be406900f103a50048738ea924d217742dc8cef03b201dc0368073250233b440585290a9a4aac85c912924de35e4a1b4ceda5be425c16d90cca50b45dca358eae99ab087c752842910463f7c7848ed528a253c47278fd119463354a7f8e911faa088c2198789291a206c94281e103b23bac6558ced198a10747bfc2db10514a162ee8ea89fbf52847ef9285104e514440884291046087c111822508663a94a788f411fa249c476a8fdd2726206c7bf8785262a1bfc07594db1dce0144405858b0b8e49a475e94ea9fbf4a14413945110223f7c11c823d2576456a7efc21f28a24a1441388112a0210d48018fc72296348c2465285a8a22044a80821f044610d421992851fbe455c11c93a71d56400c75a8eeb24d14e9e83c8fc71dd651ac2595157a2523f427efd28528a220442148823044608942198ea51daa08fc7ef939310361bfc7bf94ff29b603ac0288ee70f0a202c98a858b0b8e49a477593a0a50b514440895010852208c10f8223086a08942198ea5250a206c8ab844f0dfe3dfc9d391532622202c2c585210c2241cc2f88ebd10254e9e408886f1e8203040628fdf29fe4e84a7f906907fe3d241fe93a724d23aa29d3c1bd1052332c20b5157a252393a942c6f910454e4e9c98822a8a3514440d842910463a9437c948ca0bf0fd475e5269a09a17740f05451aa02087c21991bb1d525244826881329f6514294fcf3f203951ae6938d1b28d55146a5091bb2922192440990791d7a53dc6a493a0aa03540486291baaa03540440d8429104653c410f84351d4a2044411878d1fba46ec76a94c328a15406214882329fe53c47f3821f044610cc7529501253e49a475485e32742417c32285dd102607849c68ebca0bf208c2ee81e11dd6393c76a905f1fba1e1494252699fce208c86287c51f7619847ee926927421e14942529faa0210a441194ff04463a94239929f093e204c86287c524424e8433091571fba177c3be93a6aa0353fc41384731026524494f54ffa09a3aa294fc81108e210a441194f1043e10d4752929f27423f8c8a58fd0a53f2044238821f086a452c92154f1a37653c494f54f99e123b54a7c531ba6362042a5fc4d520cd52ee8a594bb297d53f608c81daa9f709ac80988110ca2209aa7cc81122963f42a7bc813104e11cca7ad2d1214553ce15282a122d953c63fe90032376204c328826b1021500682694011cb553be8268ea92372225c94f54ed8a5e013c405538d9dd64e32a75d003102551160cf9444a9d31f248d254e7a8ee206aa72c52d27ad51be19b946ea9c7177472d54e189f245f290ac6bb2429537e03f81d8a9bb208c1ef8fcaa9b7015c0754d199e92428c68c918ea42713bc9094d879e92107aa10d42110493e9e7d388249e7f3cfc6c3880ca2d345a44489188a9ab38bca6a54d98c7e2042a6bd0c52301535679f812522f9534e75e81e29d8f3cfc763835522f953468e48d571f8d533e5b4935f16cd53360fb816d03b15326a648824a9972094a64c3531e61531e2f18814a1f743ec19390e2a98b41349f284f502ee202aa61c47108f2489aa60cd4719c2379a6efcddf1df952fe6f1914b019e498aa5ec6f91efe206c02b80e8a97702fc93154b9809e3b9c2df54b7901a3cfc9fb54b5a37e463c22793da9c273d249d053f1a7e21d52857d0af1c2539e68578e789c5b38b4518540b9c5a28ba70fce1f28153f9639687311055361e1af8824a1330b9484c53118dce4c429fed3fd104d329605d8ca4a4ff34fc93f4dd19ba2361aa0ad415101d4e7637f939ca577192495d4d519aa23f9284acd272129434e869880ca9674304407547ba8f6209aa4fd49f1019526ea4d880ca61f02a49875441a882202a767cecf101d5136a268822a7234e4440753f3a7e6203292dd25b101d496692c880ea64b015c99250bba176203a955c6f325554b9627992e4a2870fd48a14e91a3b23a42912d2b524493b962c98ee4a6674ccc40554b1a34a18742e151498f6e4522a57d08b20f152b62248de2a9574fb47ea54a99a8e379a778c7891de136265b78b711b122da2904cc6718ee47d2735c34b06a2452a99ac82308863fbc7e95469a10e107aa06c64529154226411833721113a3e8fc8e851d1e50344088ab726963c4c71091071d0642d47459469168e29045ad8e9516e62a4c5c78aa51d2644ec99a943a9b9b20947528dcd1cd61efc904879e9b4b36947ee4da3902a1ff48015467902218fca335165a2ca368c8b14ead9d5a2042a3dc26928f5529e405852f09b23e4aa52d18f10de462a659ccb310513a2674491e71c3e502c7168a2f1492444454b8aad223644248fc8e851d1e503450b8a2b148a3d9c54a8aa9224a44648988b4923d6418c7418e8b144e290474a8a93154a449c88390b5168e48c45a28e0b226a44ec89c8ab7156a42dc835934b2219528e22a918aa8cf179ca3354a1a94220529b1cb5b16ae2dcc5b78b8f26c5)))) (q (q (ReplayFast.packedGroup 6 0x7dc0f981d703aa0ff47a48caf1cb2471494485c6ab13109c2128811104e5624a3481e5083e5644922ceeb196a49149df88289de720941aa88150a4a38d480a8897104e11cc7798f1b2b0a109c9065521a1da33948e3559d93225674a90930aa8bf3034a2f55a9aa42379294bc077252e563a7e2c1f71f89569e89e9574ab4b42446eb9428aa5b54b484155a3a10e5212ad0d0b52ad9567e51c92b7146d550e40d8b672136550aacec9931c4a2642aa1cb732a855506a6c91b8ab0342d4552956d22762d8489a911d1c1656029e8ce1b226e4f4470694cf16ea5502acdc2e3282d566674a9578ab2f388474154338b0650ca693cd271a52522aac3d587084156461ff844304da5642acac4431f95564e851843f1bcd5646ac38418ab1f40b47c4558d9c1655daac5d037205a355c92b50938bba424aac4c3fd05ba1062ac3c387237d56167ec886722e1560e75e81dcab0355dca1d509d953647dc74294551c3e28acab98a11144e291c74d956f155a444c7b791232212204c56f9277258e446471091311d0655ac73b91eb213955fea908990aafb42c474a9579154a44ec89090b52ada50ecabb8e0b2af744d48998add1c364b1c8f3d10b216d3f7e7ef880a9d1301dc0ec529782fa0762a6ec82306625372a9bd5371ce54d56929881aa13b42749aa5537a13a54daa8bd517213a275494b8e889b1342746c4545593aa5152747d29713aa4274a8b8e8ea3db545c8f653d1a13a545c9e85231aa2e48c29e7d29713aa42749e7512fa52e27548974f65a52e27547b250ad93aa42b2746c9d51d1942ae4ea90aaa20727548814e8393aa3a0a703d09d1c0d44ae84e929713aa44aa704d09d1c1139eea8b8e7a9c1b427470651efaa2e47ba886c9d522193d8e4ea92971ec53da694b89d51ed1442684e91089edb275494b8f6ca16f4a5c85b5113a2264a5c8f351e5a52e444c8f25579a52e2a4aabbd09d168955d6a8b8bb89c5b38b45244e1f9c3e285aab9ce2d149555c694b8a94aadf4a5c54b556da13a2d1aab5d09d169155a6a8b8bbaaacf545c5de55659c3e2852ab1d1d90852466a920c8131a523f9c2139287236a158c920556184aa204aaafc8150bbe3aa2aaecb7316ae55065c79540a85f2044212842724ca407ca178de2aab7059c0ba8de6aab347642148eeea50f20948ec842923363ace2c688251e6243242128eb29a9f0cac6a753c7a78e438aa90c99324ee5482679c42507a20a040be8f4a9a9f09fc79e523f904e3abc1b890311d6a33ec1aa8fb122e2050c90680f7102646e431f8811247e353c67992871bcd36763748d9ca41b209c07c920ca663109421390271bc63f1c8e382172661555e40a880929415556a0c8ebd1025554e2129180aa13336c66e90789ffb0d6c7fe50d5814a4352a1dd51716c22d745bc8b8d1d2638e4a1d92311776533ca8455518886393aaa7c1fd101e02a472f554da91a1be44114f2f9e5e2092aa5c2e32081552677380eaaa8f30249819472aa8b257c4308960a84f509c504554396ae55065b79473aa2e51caa9fc07f03b9417677c880ea7a748449e9535d9c3e275494b909d2a2e28545158a451ece2a545548f1323ee3a14a2a8a11144e290474a8a93154a44ec89090b5168e204c56f9277226a38847058e83168a39dc5ae910b16e642dc5c78e1b1c7244dc7068b6f28e72e2ca39540b9026081c83dc81301f23f1aa3fc87f0965444e716911328fe204c83d944314a151fe71692c7222538b670f8e2d142a51fc408940b251e287aa3fce1f1c5a41ac50a5297a52e51fc407509da13a206c9ae905d1039444e5249112aa7b1ed48bc553b8fb61bf487155399e5e20929e1c1d903ba336c9d44e1f93aa387a777c80f0b0a3bba9aad517101e4a5c54d8a411d322a545548f13220e42d45a39231168a382c89a910b22763a5c9aa505da0ba4f0c40552c5a58a202aa9bd51716c22ddc71b880f252e2a6c9188b8d168a3a4c705943b226a2eec89d913f154a2e245498b731d2a2d6c5208b4f147228dc6ea92b6aa6b29145238a39144e175c7218a109b37366c6f25533a42a1d52a98d0690f124da2a55c8230df252aaa97d1d9230154b6a1691f4aa57468c3e692b6aa530b8ca0954a79016162ca5355279026179c85f8f44aa4b39b400e8cacaa472fec7808bfcaa43158c409551fa58e29029afcb6116ee2de45b3935f16b554765548f12a01340249eb8de4a8bb39d48598c0d28b9483607f90311bc639162208eaea48303ec92051d38d3e474c722920d09f9546e0b481791bce3d241e1841ea88f19b4a2355199a6a34b48f191f5252639caa8bcbb7242a2ed2a8ac815283246e2a89c5dd22bd54461188ea51cbd414e40887c91b2a363c829550f9022452c9325451901a45f4a288faaaa1b20548dd94910c8e393aa85d341084a3d2aa84cb57227e2dd45c4550783ee0fb420f4f7d8dfa3df291cd23920395386406872129c13a967528814aa0b11e480e55039fce11cc7a250738032379a988c8030d661d528a9c7fb25514e9e37c881aa2af1bfc7ea4ea58852208c4038ea4a9d72034a339498a7af3bfc9eb4cc590223d044378fa4a86f11bc80e52858852208c4038ea4999b33347e34ced81d6014440d4cef88e20d2c80e54a99dd652a2a5bd29b296e49eaa80c8271a6a11bc8514de1902618fc2f3907f1bc2) (q (ReplayFast.packedGroup 6 0xf2c958520d86b62054807904d0bc6557a920d27d1de62074412835b102a1774807c8152372431480e5591902a2004a44527d902a49f44088ef3103a20941ad852910161494296851b1c6a56448268ea91002209c221900f1e623ff480e8f2f248248344094fb79f6e2072ac8c81d102a202c6ac835b2b2243c40be92b09ab3205440494a0a5632074a9f902d00f2504c7c792b1242a206c37d8d592b1e3c6a6acc81d20d2495ca248d591fc1564640e9591102a20442c285dd1f323aa44009093104e3e3c20f844310360fb499b88112306508c2129288ab23202cac881f7195d564640a85dd1d5246e41eb95909e37209c4008ee11e3533a62129182a4fb38d42948ef3104a49f48268ce927e6209a674cce91c6a14a428d852d0a4a3bcc412927d209a20741ad880b00f23ff47dc881b22ea494ca9c94c9203a17ec92051759016207403c835b1f72206c26f904d27e63ff44088443102a46e469382e303e63f0c8ba923b196e540491f924520d2103c76692570b8246fc864928919ca4252922c4731026403c09d814310163ff4408844306b64914ac394c9248220a47a485f3277e066c8e05423a3063944ab14ce99c6a14a42928ef3104a49f4826881d19d24fcc4134ce9a09a202c03c8ce927e72054a8a8eaa99d341344058ce927e6508c8dc4ce99022110c40581a7035a06a47278f7b1cae45b46678ce9050a40c47869340a847204422195952846460c1c28f0d291611c4a17527d903a2054405807924fa557c2f1881d06b601e48738fb926a9557e8ac82e32126504a93ec81106b62054405807924fa32bc2f185852abe209c22194dd1036137c3c585c9032a3944727956323e2460c9a081ab035e33a472b555f902a1ffcaaf4caf82de43c287acb97103a34d499090f5195d49f61eb9158a2e328e40df8a36a47720741438ff89e37485417087570df6206aa3bc81328ee43b2678d10b1c1642dcabb8e1b16ba44dc6785285aaee2d746784f2b9a963caa72cc6ff22a53676abc9313a62655daa3bc20f1bc54cc699888129d971c0c37f8fcaab0b2e2c5c2913f227a55a4aba94319cea42cca184ef7890e3f24ab15557a38e33947e352a990024aa2779cef320d22054aab8529101614b428d8e351dee5614765807728ee21cc1e693c321c34134754547790361bec26f86af24de51dc6d48e609d9738d4294851b0a5a20547798ef72b0a17747545585a0d2202c400880710460f5c1ea909310361bec26f86af00ee51dc8b186650cd256148268ecb21c2170495a90c91bb246a46f48ce71c0a495aac2c3d510360f2c413958b205a40748c08f491e7e11548c58f012b093bde412835502823bda8e2c16b0376076a779c51b0a5a555c40a8ef30a52202c8e28ea9209a481c20b8827242a36728e2d557104a3bcc28d852d102a1494294880b1c6a200440388271046481c8dc9015238a18fca0c8e5900ee4a1478d881b2306109c91d8473090e3ec48b892410be649f2a25ce0b2aee2d7491c523b901601dc80a90a3247605ac67281da9e3720547798807104614a440595570a3614b44128801104e481c8dc9015238a506471a863f00ee149437d91831e36512c2438fb122e24904906c5f324f9512ea25901c9e373cbc239944b9e7e503478093f4a50b208c41284252305396640a8ef30a52202caab851b0a5a20944008827240e46e44038823202a471431f94191c6a564429285851cb24a1440d9183084e558c2f980772476121c93e8fb0a477202c03b863f202a4074a0690a3069e05ac7ef8ce3003248ea942d5010b0a204499b928923064764942944a9cb3146c29685291016555c4128ef3102a20044038823104e481c8dc9015238a50642129182a38b209c4098f2f08e63cfc1a78359230210947319297238a206c72c8eb5277310fc2208ebd27714716413881308e646042128f2f1e7e1abc37d91c50eba43247808ebd07ea463a731c425104e204c23985852ac6422c83c90ed1cc63af2ac8d015100e208c4008827101639a42c2946910263cbc23983592302558c84590ed08823c747e55469a02a201c41188010c7e5064408918329064764212944b2a02407a8e2c82710263cbc2398f3f06b246043ae95631e02422ca45844121d9367677092a91b3a1d6272cc827102611cc20983f526621104191948b1e02345c83295858df64fd2ab0d5791d2e4b1c88555219026409ca904ef3904a555c294880b0a4a38d41aa8ef3203a3aa440a904d0bba481c81b882700ee400cab09584aa730d54a9c4cafa87639ca779c8151de6201c4115207a09a177494b4e6980ee3f12678cb79247149161fe82dd084139b64058cad1cda004400b8828a47338345ba8d8928e72e3ca395525aa4a202aac4c26d105151ce71c94729de7555c4128355102a14a440585250a5a146c71a8ef300ee415c77b95851e623bb40a1813b1a521094ac488132482179c2f988112472405444b9419104e561cac78ceb07fa421c92281daa473204482b8d2906aa3f9c03b91b9209a412c8169239252e107c6788eeb196a4a0c9708e691052481c9df827504e64702ac4c81508e60954413904b2a2b225c8dc4ef3aaae20941aa88150a52202c2928e350b0a17748dc9015112e3bcc4138813286e545431f88111e621094ab185f300ee415c77b95852986050c09d95892b0e) (ReplayFast.packedGroup 6 0x44d4705957716ba50ec5bc9239226e386c85b910b1cee3a0c710895f12c215042a19290a5633124739520781fa07048e4558b8f1a1be43f352bfa5ba4afaac2d04b022247227b1d43b1ce631047398c3f24a21e949998e431ec63da48998e0b2aee2d747068b7316de561282fc5bd1fb93736407817908663d52827c8231bca50f48274f4d96ba3d326eec17d248d47763c584d90b7d41e675e8de708fa41e2744c1771d11557e741955ea72f08d40d853f99d263a849a38b889bb741340bb8e88a2ab0b8420e53b180a24ec28cad3992b39429628c852b214a1ba49524cd1903a2e5c9a1943a9deb3a14a2a545fa31222248b35243a486208a8a6d1ed170a50b489e91f52aea4534841911718f24c0ca2f4f7d83ea37ca7a6cf4d24714c6640982691f8e41ec07f9318a8bf42cca2f90a899a7334c83d5597ab2e39da8c6d135144e44eca89ca412b322a927a6cf4d226d42364af8961019e423277bd3b521d94d8623b9360a5e31f0c8d2500fa5be02f49834eb3902a19248dd5549839a379a712cf7b10da3e92918d131216a382cab5956d2aee47ac9185237a02a19147e8820f10254a1e7149590a4871f149c955919e7e0d543af505d9dc24dca846c95f12c24c74a2b908ca86f4d3c6fb9522a8d320544008807104e208c4129469286e3cbc80e8f312796204c86291d920ba56448735437902a2094400882728d250dc40388231022110c921858b0bf6163440580771e5e40747988eed2192204c7f38471084a4a1c91b8fef236a3e342b48eeb19be3ffc95192571c4a34447e55243902a201c4118801104e2044221927d104a51a4a1b8e351e5e4074798881308e21094ab185f31fde3f5c9218fa529de407c944841f20d21174aa485c2a8d3205493e9469027204fc4128807104620044138e350236044c759900f256a16140ed90e7209a53bc8dc90c50c7e4604aab8813084a070cac9500f9c6a49f440a8801100e51a409f81390236044c759882506b63cfc4118827201e0f0c97891d91d4a3bdc82e901529de204ca8991b8a01f208c4128815104e403c8ec8ea5084a121cab18ef720ba17b480a918d2371403e80788269d6720941a788151046209c40884431fde3acc95a858503b6439ca778fd119ca3df48c18ca724ad3df6212848721453ace41288231022209c22193cd103638a41a78fef06b620741ac88151d6641a41e583c31efa121cab1845d25423f5c07591b929de09a413685dd20964f0c40981d9081a17cc66d94a51f4a495c67a8c9d038e20a27bec823088620947f7918121c611bc7be83271bce4e1c6f1880b289f084ca274eb390462044221834f1fde0d647e59183064e109424395631bc651dc2f98fd7239e3e94a778ce31f1154066969500a8ef204c13494769cc734b41f6950129de107aa34c815104a201c4118801104e49f471a94691e5e40747988eed2796204c7f391d91cc617ec7598ef50ad246d2731d1d9104a11c441188152ac63be42f988111cc6110c98f8fef23721174921904d083d51a640a8825100e208c400882724fa51a495a858b0b06439c864904d29de074c8dc8cd10c7e43144099181038606ec212959299a30d6c40e8359069e3cfc4118e351022110c98f8fef279a3df419380f11fa2206c6f18ee719a6334471491a91fb219a42b59163232a45546ed914ea31b204c82685dd083e0fd475e918ca8d338d493e9469102a201c4008827104a4fe41ad8f3f10464e5c83483d507960f0c40d92f123b23a94243956308ba41742f691dd102616fc75e85dd231b412c08c918ca5e3208c1ea881b102a209487c91811026488423790c524ae46e40df904d0bba412c93490371c5e546c40592f120ba14dc6ee8dcca72f20941ac8823102a4e5c80791d91d4a1094243956320ba17b440990ed204e53bc8c6905f083d51a640a88071002209c41293f910460f5c0fb94692a0e4f8c80793d923b23a942128ebf20ba204a9fcc82506b620741ac834f102a208c4088e6308864c7c7f791b9279a3df419380f1209a177440d8de31c524fe4834845d270e4604ac5880aa7f3208c40884432306107c20b84252ac60ff41f683f51992379c10a8fd71f4a09bc64e8cd927f1398e80a882510462044221931f1fde0c9c7eb8fd11bc6558c10991832806495aa34c815104a0d642ee91b9202a201c4118801104e51a44098e6308e64602807c825102a46048c190c5092e46e4826841eab2341348dc520d884a4c52694cd29226d3d3685b8e1aa8d32054403882307ae1774a3491b8aabf39dc694d1e71c353ff69ab8e20a83b44fcab44fb787ae5652920ce831ced3bce41183d728d949f693e88230a52202c779881d248220941ad8fb71e66507440d5241902a49f44038822a127207420b8ff920d2512293ed27d2126205480a91baa127424c4048814a12749f440a90152376205493e852910163bcc40e882506b64074a778801104e127420f90932b1549f693e9241102a2014a504f3d850a3cf2920cef3103a209471a85250a52202c28d927d24823ff41ad901d1a524eec22c845f1dda01e440a8fb710361c14a7f91bb2abe105c862921527663d347305241900e2052a57d4af1025391641384731c89341e8c18d071f9549f693e8ef3103a20941ad88150a52202c03c852d0a36490490695911ab2209c807904d240e))) (q (q (ReplayFast.packedGroup 6 0x26b47424f759e7e205483785dd101e20948268e891016178ca6f881d015243ac7ba8f391c764ef49d588269e73203c41280a9069e0d6440a906f0bba4134744880b29be20749c4881121d63dd479c880f1c8e0ce475880ed27074584a5d4f39902a41bc2ee880f104a4134744880b29be207405485e31eea43ac79f8827277a4eaaa7ac80f2a363cea807cd1b1a3a522a837d06f1e6241bc8078811104a203c8ec84291fba1f1441394f51e5e204aa7ac8150c7e46da837d00f1022209440a906f236e43148c050cb9d0243e48658826a0df41bc8078811104a205440791d9085210cc2438fdd1daa1f14a7a9015236d41be8078811102a18fc8db500f904a205440780a91d9e496c6e6900f2432039c0768ee7019616fc95a8e5f2a9e41bc11b823310263ce432291d0a01f209440780a929be2074875900f10164e0c9c28f30a9bf205440788251e5a41342ee85e329be54fc0b4817927520b8440d86f921d64eeaa07d40f1035417e75e8eaf20b335248c74e398f1a455a767c80f02da3b3a9c8c38929693b3e7679391101e1bfc41290eb0b7a3aa29c8c80f02da2054407882501524e444098e391e763b3c82c91d9086620447558d9d2376192486290a31daa417aa82d14b270a54129c8d39110294e3eaa6881aa723203c05488252722486437c881b29b605b440780a929222044065906f069e4074a6191baa7234e44a488810a723203c0b693909f733cfc9f9ced327e53d4e1a78f52a723362440788251d9e10cc05493911f7207dc0ec938f023640747878de727c63a54413538f901e07dc9c7881d1d12202c0548e5f1d9e3dd47488057272d3ee62f18ea8a7e7206c1ed9216ab1311bc7698494a72f4e5c0784d898bba3aa2706ce0d1b11335ea528eb519ae5622657c5e31d5154b6a968826994b287c52090b1216a509c92053d3a526379c9e98e72a0cf419c93755819552290488c8f132b32517488395809cff0b842115157a2ae208a9dcd3b910253a761e6881a9c333a7c70c8c0d222e483ead3920f1d3947be40e8b95252247baa68c8130892111c81394d11cfe47228efd21507261d5290cd21923bd51569a68df71e0155c64078179085a3d529d5c80f082e40fc1e693a902d24eaaab7c3f526ea3afa853c80f02d2429aab3cf492ace379aa98c78d2a62206aab6c6af270d42969d29216a45b202c916875b0e5242928a6c80b229a14648a94e93a5c220a41fc8e92aad74a0490b556980fe4f0aab3c3c50831444675e81da9d370cbc21790e2a7634ec44055575a3b241a43ec9182a21f409c408881303fa4724a6881d124fe107a8f7d41d170a523e73a95a7291e47ba73dce7b221d47be8f7910e9c3339ec70c4e9d9d3a55d2ab9d5731d3538b67169110aaef55cc8884e1f9c3e28b2745ce1f14555596ab28a2aa207440c7454e839d063a2a73bd1031ced44b689695769d433a84ab34e9f9d3e55a2708ce112ad5383e707956c9d373a6cab75111a22255ba74cce992ae13d9e7b395709d0f3a1ca2a50f59a5a43d298cd319102140ee81d9216a0f341e440954b5a96a209a9eec3cb27b948de91b8810a7af363c9eb550b9a5e542a68ccd19104d52f637f94bca907201ca414c9b9936329293fc21b24fd508e860880e9de33bc44114e399c72203a82cd059101d45563c49154ab2b56544115433a866203aa9dd1d92a7551fea3f8eb4a9cb1bdca72538d9a564e32677ccef10493e9e7d3880ea9d353a441154e3a9c620527c3d2b51f0d3e6695a8180a35f3cfc1b04f63a42a0bd2781d1d91e0538967128810a40f481c40953c7a78e208aa52d4a5104d45a68b4881a9b3b40548dd5493a3b2524a9b5d36b104540a6814880ea55714dc95551438326450a850cf3f2141399e8ec8e669d2b19148dd50b59472072c51b50efa5aa03aa95dd015257643bc7e8554faa9e203aaaec81b16d24ce4aae5285954a289c9424d7f9afe42e2898d1131c5a4444ab78aad2236442470f8a2b148a3d9cab88aa9224a4464898956b1e26441c85a956d16c244745bb8e371a6249cca138b5b14222dcc5138b8f2a8e29045b78e951b3a2d5a9fccb6116ee2d745b98b8f27f2559c7b1514d8dfe48b2749c3f11bcd48b6405854d217249bc6af87390e6a48b4833557996ee4d7c5b44e979d2e55e271dc80f206638ea89fcb89227e55a45c68e932ace3d74624914c9bbf209c3e28ddf235d3f862ee85ab1bb642e2905d20b0b4d519695a816d0b85403e4078177016e3d5295ecd4923814bfe3e092fea1e349446f490f11ce5414e82992bca0fb3a4cab3545da26255aaa39cb6f28e54406880880aa7a74c84a1d5471a8e24f4ca2e55a997f62ff439e873710554e664c893992b51356e920910aa0c7418c6ad907ca67b032c99e5307a60e015c80780a128c94d1e055914a9c7305941028e5e9c6f38dc71c9347171948c688f9107226a48c2983ccfd19fe02ac983531da63a379478dc95f0a8a2582ac7d43d1e114a165209598a27b38346c48b7517162e14a38913d28bb55a4aba945c9c172d84705911d250955f68f5957ca793208c37793c899e3204c56e959f226a33c2878d3df28754556834878d22aa206a742ce2d222255bc55691131ede448c884956523f23a14a2a8a11145a29147b3957115523c4c88390b52ada2d8488e8a2714823a54abc8aa52276) (ReplayFast.packedGroup 6 0x49d45c79542a76b4ad475f533f9a623afa997c813088e112475e932e9cef47dc7108e871422289c5209599154a44ec89a958d16ae2dbc5c29211246a38246f29137220239da921c7fd2485477600a8fdea01337942939008aafb5174abe4dcd892a430e12781e09d473b54a0c91a4aa5b54b4751513fa27e3a8aa8cd5191d45420e8418ea2a3c7478c75151e7a222204a73bce1b1cee479aa46d48d103555265229572a023284470f5463a8c6208a8fdd1fb2022209c4008814a0234044aa4880f104a460423780a91046430c92b9183087e37346f35011a7da47eaaa4c80f104a47ec21493ed104538669088e18a86b28e451b94352a915056aab90a2a3bf48648ef51fba3f650542ee8814a82b203c4129415104610a4798880f104a5054411842923f640448ee9069267e0d3c1ac938121c60f5440d8ed30df602a475885bf1dce03ac68e93b4a3f7203c054880f104a5054411842923f6202c8ee90c31c7255c492e925708ee125292ec823273a4972ab8ce391d564134a0a88232ae2203c4128429218647741e192572b063af423b8495069e0d64a56811b21f6415271cc813295a203c4129415104610a479854ada82a208c41291dd270252b292ec35b103a41a41ea925ca703486443a9380a95b0d641a78823101e10a475890e3295a524440854ad840252b28eec80f015220944079415104610a47989415104655c440788250852430c8ee91b12432460c79f91df08424a0c8c051dd901e02a48ee85e3102947764078825282a208c2148f55256a47ec40591b1267e0ce48ee881aa67f203c054880f104a50544118429267d43ee87d8822a82b203ca0a92b51c7202a47aa5415a82a475498085dd10294c064078825260247548268e390dfe3a2440584d5102a17842ed8f3127763cfc1aa922d1039505641391d5209a38e498086ff101e209440a85dd0bc6376c405941526ee4e84930881b2b12546aa0ac80f015238e47aa5261a06a106c7ea921524c25052875c113090e3f1a71cc8152602203c412842923b238e440d86ff21d61e2474894b523aa41342dc85b50bba17842ed9531274655ac744881d0e3a4532a5ad4b52602203c37f80a9104a10a48ec8e39103643ac3c48e910866209c8ea904d0b5e17749d095312ad655bc7a4881d0e2e1c74409925b203a495482954b59e7e4c0437f880f104a43ac1aa93f1209a4752980d3011e624c04a5a8815028241bc3c488251d5617749f588271c7646ea980c80f104a52d440a906f0f1a206c3c48eab209a17749d09301104e4e0c40991bb202a40cc32495851022355493f954ea707209c40a864523754c0640a85dd209a203c21980a91e9255bc92d881329222042a5ac81520de1e3440d8789101e02a441294b5209a4e8498093831c764dd44135383a6023cc4980906f104a1e3440d880f01520d3c1ac9383104a203c837878d10364c04a5a904d0f124e84054882726eb203c7aa8dcd26e94c06a5a904d20de209486687890f1a206c9d0880f015210d498088272376405481986450c923464903881310221e3440d92bf1c7e48649265301a96a41bc407882508661e3440d904d0f124e840548f4902d249a46728e5ea707203c758938325bd52d6a5a906f104a396c798880f0f1a206ca7b8811218a4602887c0f506f237c2a5ac80f104a10d4837878d10361e2483480a9236e4054a5a86450c92204c408954f25ba443aa5acd19202a203c05494b51022431480e54b5904e203c21a843324b64b7c7a494b52296349480e4d19a02a203c21a8433069e121ca7b88110c9218fc968940b1a32378aa2bc95f12c2515c98054f781524e1496f506f901e02a4412906f02822054755904d0bba178ca7b91bb1c76209c9f58495218a48a440894f524b237347a490412742485440d86f92a9a50568508754a7d741344078f3f06b6046c40e904b03b24bbc66d817927d6206aa7bc8151d56178c826880f015220948ec8429086655347ee881b1daa4e848dd901529ee18fc3228827282a3d22a7bc813202a10a421984351fba3b54a7b86492066204495d94c328f941be40780a9104a2054837904d0bba178ca6f938924321be440d93a1196a38fc4088e9310263cc48ec842908663f74ab790d89d274e2437c881520de1774412880f0152486440d85e3209a4e84a6f8cb51c7e204431f91ba9c7f496c0738e3f1b9a4b7c02a80c11d2532d60368131196a412a9c4d4df101e20948758f30a9bf205483785dd101e20948268e891016178ca6f8b95103a2c540548979069e0d649c48811156a3dd437c86f310364e8476793ab0f8a192479c8813214e43e474090cb1f764bf495c8ee11ba61e947008ede9e73204440a86490f8a178c82686f910364e8437986e7101e3ce49fe8d75259a17d42d692631af23f8279cc49f23014eae4bc8815162a537c40e8b9520de17744078825209a3a24405834f01520d649c48811156a3dd437985e30df2206c9d08ecf2432209c9d583fd07fe0bb44398f39102655bc0bc8f4b230e499c14f820701de378c64d80c310513ce6405881d2712204440a863f23753b3e54e8ecf0bba294450f906b2aca55dc5568f6f104a0d5460483590bb617842f1904d101e3a8c8ec842908663f746338c770f8a54b441394371e9255bc0b4881315ba49a40ec9195223206fc092945d1472)) (q (ReplayFast.packedGroup 6 0x110440088269f234ad40bb8f911015430e8619180a82342fca08508ba61a2642722c3510696209c8188e451bc540e69e090389f23148c7c850e19a4a347c7bc4e03a26a55ec56f8ffd2481329e21488249d1318fc8dc548f9c5e13e488852e590164b948be52f59b5e539a97dd2fb1025551e5c4941d1d42551c5c292f5291d528ea51841e99570ffc9bb882903b232ac0f05395828a04f441452a7901a13d49535053a42645fa6cbc80d1b26365c28b93f69f6f0f5c76c510da3f23bd48089549155a29145088e21248228a45208e991552449488c945d2226448c8849599154a449c88395a116c24474abc910d216e44e489a958d16ba48e489b8e1b1eca2ad47db8a1ea7fb206c805945e9aab35549c68de6a6bf199c3348e5ca2d7178426e86b109e245aa989d59926264d7aa34c2dd07fa106aabccb612af15546aa88810a78341b49e0841aaafb4424abe5381a56e201c8dd92b727021164412842728d241348fd901527fa439c8ec95630c2e414a9fec825270a452ca61901ca70351a482692b7100e209479893bb103a0d641a783551e7e4bbc9c0881b08da110c22488271bc637dc9fe8729287a3f0485253fd86aa3cfc3ac93fd272951a695b88071d5135d641184430c363fbc7bd53b9a02a192432292cf10215306a608fd0a56f47ec95b93b91aea2024a34882523f646e474492fca70348647e093809aeb4adc8dd522f90460c9c91753b9a56e208c41291fb277220244008f31230251a4413834f06b211cc23788131aea3b542208443092e408c6f188112372413420f92570b5637b48604d7590464adc9dc9181104a2004413846f2776207487193c72306486440d906924ae1abc9c391b9101641342ee902ca77346ec95bd2b70bba4adc41291fb27723aac40494691ee94ee680a8823104a3cc48c090c5245220449c28ea91002209c2218f8d230633867e88ce124ad4ade80a8823104a4adc31f90c50c9240741ac9181084a4ee46ba52b7a56e195482688231022329c7018825084e20444099505084a476480a91fb21c24b8c97e956320a649f48458457265e111c07694d12452534a653d2b7194e204c32a904d104a3cc41ac834f06aa3cfc4118d59249e4e048718fdb20de111c08d915ea7030d5479f92192702485a927c823249e4e6c90b4ca78caa208c41294191e62438c9c09182a56f40544118825256e18fc8628649203a0d648c08425277235d295bc823104a4adc21391fb1d4a476465388131d5220244009469104e46642399318a56f329c4098f4f1d5141be41190e3089241ba653c811202a208c41286452832209c7a98fef1f1a3f446538e039046209421291fb1d4a4764a0c8645104e20447a98fef1f1a40547e88ce12542558c8cc92b5111e202c03b81db04a23bac75a8fe72452121c6f38e031a8e163495b93b3236a15a47ff4ca799c2208c6539257230545d6413952d286e48e29cbcfa3208943fe39490fe9d2b485435b84169c8f0cb442383252296391a787c3d7210154fe42c94da9c8f3ebc0784c9b8c7e46e27a3c8011e8d499e9448e509ff745dc1268ffaa68f039c9a380e8a30f050407a836d1f5e45da7f0ced51fb952367ff825503b947868f0833706665232a0dc82508de3de29dcd01528324cbc9dc941aa80f03a4a0380e6a4c704640ee4fb9904a3ee480e52cda11646827dcc3551f7135d640990a3282a06eca84811903b54cbe4098449204e4cba9fecf3f06b63efc3ac4edf9a9641926e9d3d91d7d4bf68ec8ea522f15456a8a8ea8a19747647529300a14f07040f154d39026379ca69811125193ce680a91b8a7573a948cc5597ab2e442a767ca41248228a2aaac4472aa9353e05c8d4e9eeb47647528e4aa1b33afcaa7880aa9bf40548dc507b9026083c83d4f7f85da3dfa9bcd37929bd3a4e30b8ab4996b38d40549178a71317ac2909084a9bf4f640ec547d8a7a37928d3cce7234e45b295dc04d1bdd53d666f8cc49c7f071c0de92569d830ce476050539fae414c7e852e3a3f638d405492e2a40f05f4ac14d19a2b2485a9cad215082d3b366bd9084a19333847e8525b82f2560a9cdc82324321bec9cd8fdaa65f204c223932f1d7a496a870d1fb21c2439a927c3d5103647ec26f927d249e0f2c1e18ebd22be43248268ecc9ab744ec89c8ab7216e41ac6ad528b90224a2c2a352f3962a4bcaaafc17524914bce7168aad1ede44647458a451ece2aa478991071c22444c7b88e072b422d8488e8e83144e2904acc8aa5227644d4ac68b5d28762de491c93df226e4bccaaf4dd18bfa16ac8ce518dab1a28448c655a5ab4a3742a14c5ab28514d662f79358a7d7176c9f54d2790b203aa9d9d015104650643228fcb1a0e4ecc6939394a54733d49515375a8324502aa7c16b02fa379a9c1d2b5210938ee7d780e6a7d7190472d506f9f5e4c7a829c21f2335496e43691c6a67b4cf44085023a0462042ab5c58b1f4d517ea2f881aa96b162c26c90dca81b5064a065589a09a3aa2930c7d520a148b684588129dbb403c77b4d719ae23b7298cd08b263155a6816880aa6d30b849b48d372ad13a2682690e6a603179c8cc50558f124c92a56c63f23714976136826f1cd94a0e7e59283083d43763c590dc9a8b46c46a290e2aae3209c7a490a31ec2462a71cd1f523c54d7e40d935f1c6e2d9c5ae943b16e6) (ReplayFast.packedGroup 6 0x5732af2d54f1d7d578e75e90209a9b1ae43568fa0a5c349f42f39198ab9b44bc9e795cc9f4f49f47d350ef9412068c503551faa3e3a62817c88f275552ee40792e51ea943ee76a84432349572eae58814a65b3d9c74c8a51288629027c9ce35015e4c027c8c0eb10c603c2964d2c910154dee9bd880eab9b3834ae650c3904a11cc8c05043904a3cc41a8918108ee532440e904321f2209c85d90c3256a05e40bb8de72082202c94a838b071e13d440d8f9109b23e4c9968e351d6243ec0769161206652ea861d0c3205d4cb686a932c9d4f3a9c87752b99a924ae49708d4d212e3e92931c25524c557868988e72a0e728a483592409c63202c03d954f1c62395c69c90729cab45042f38e54abbf11cc1fa84b2a8b72024a2d55dda0423912814d0291bc5512e71691f91dea38847418e1f148a3d9c5578e8d14522904acc8aab224a4464a2e91e52236442488590b7154e449c88395a116c24474abc928528963d96746910b216e386c7b2906b156d56de70e9241221642dc70d95b6abb73dec92f8fd09d9b41a41ea8fd49b4b36947ea51c1a42a476441290a11e620e3c3aa4cdd99b233748e04d779aee37949128ecca43720544009002a75747649d54f9b8df23a44ac58f9b2435576641184431fde45029dbd1d9276d575e6538fa6a45b17cc91652d9a5b24a92aeac327088211b2933d2671021574e407927d22f157466678de2a65338d493e9328ab9f10946f353b7a4324eda724c7b51c913ec603b80a71f6157365c59430a34347648d04d4f86b2353aa3ed2190eb947be71a80a9210947b65ca8b8f20fa38dc40e8b8b23da47bc91a947c9b8f20446e48812a84749f4a114e43ab5e439c8268f229b9356bca484f15940e3c545044dc59b8a37247214dc39b86371c7214df596ba53726b4cee700a2458a656ce1d1c4232b473689931ad237d27dfc35b1f7d461e8c3880ca7374e6c40a4f479e8e2052980d301101d572e2ee8f34a183430440753d7a7ae205274dce9b10455726ad791baaaff3644abf51d1902a18fc8e851319a5644c2655c3fd195535d68098d74a5cb02a49724cd799ae209aaddc0772b75461e1b39186a6f307dc9bc5499a93220327d1c7ab1f45481e90381d8a6eb40549ba556b994e55aaac9d593104d521ea438814ab6756cc40a4e6f9cde209a927d24f10494d669ac880ea037406c4114f478bba3d1a99fcd2d267d56269f69588a95b52b440a53d7900e46ea7a9cf5310494bfe97f8822aa6b3a2ca9a4d939b264f5aa85cd2d2a153ade75b91faab8f40548dc4d899b122052aafc3cf2abd5456a8a8814a487490c41155c5a3b23a026edc5dd1bb53be677c880ea8f34864a3c50e7a1ce47eaae1d5af1d55524e90c9492a56f4adc40a557f9b2a55fa791cf2310294b368359010a817012c06280e8ab57152c8d6557faafe56ac40655bda3ee3bd474395bd1359400688f957ca4fb149493e880c9d9f3c4c8938ab7154a41ac767959899a747ec8e38cd3200207442c58fdea00347ec409900128164b328d0cea5234140ee37c903aab8341a47ee4e0b95be204c9638e2d155a47e477a8e8b148a3d9c5549125223251744bc91e5223644244088ab72696509c7898e21220e4a1492095a1226a34a47054e7f87aa39faadfd3cd10354a1674192851ab556f6ad58e20aa8b2adc55a95451c3948ee91d881ca14f01ac8535431a4223a7c9079430ab7738bc03d9411103933360f983ff083d333e6678ccc99cf38d42978f771016339ca424e939d262adaadcd0cb10214fce79895b127e556de89b8f6926ae2b7aadac8011d6546365b391131ee244247459549155a3dbc88c945d23d629147b38aa91e26441cad095791c6e37a4721918d24a556ce3fe8eb2aaa7554c41250f3849a3f5a845d08b13253e8e7d187a921e54e269c4880eab633cfc79855af902a201c95b54a9a3825404a544d0f9c5e13cc0ec4e5f9c6a397a75cceb9297a343c8a555ad953a3a9454d55ab93264b5c4c8523b80f648ea7fed1f71dea28445138a4121624b1c9208ffd1025544e883912115ba44ec9639512a8e72d7c5ab8b7728e54c2e9208b851a523832acac82307ae5652a6ecb7516e6533c5ab5237902202f491b53559e7e4072a17c7e91e89348e69191c6a6833cfc7bc4cb7900232dc41353bf90122004a965587a02a02d486a94c325f54876411832724394b964068e35015e4b928a8d1511bc55276a4e93e4a12b4adc22f9380a103013c0b781b0996f204465b9081100e2052a4ec4f5293939be1b28e6e996f32dc1eb8822a48b11c491fc34d1ef132de4038814aa7320346f2871927ed42068408822a4a7206c5b3943f26c5565e8fc8ef51d1629147b38a11144e2904acc8aab1e26449c55a8aa7216e4d2cacb4fff83fe3352a69d4d310194ece1e68ebca8a3105c1e683c51d7d53468f6952ca62728e451b94430ba229449894d2990262b7c9638d28a89744dc899944aa9a7534c40694d128a1516e3599496a15f05dc03d81d89cf339e48578c492496516a98cd4271c02390a9cdc6452375414e7f681d8a0b34164a4552cb901a4b2c829506f87da107a927c3530919534e2939450a9a3145ca08d41110194cbe4118fd520c349348665361a6c2204aa36cca7104a460482193cb100e51b4830925708de20044135061994e41841a88ded1bc6))))) (q (q (q (ReplayFast.packedGroup 6 0x39cc6fc8de927be42744d681251e5a17748af5319a09a3cb2911c80b102a1d5426a86b5236e488c8a64e7796de2e2ca0e8e75181a39e460590b32b4e2e1473b93df26313f668268f2ca813502440d4eb7904a531c9c69385014e503c75b904d1e59503e90c86f90dfe503a75bc815014e01dca63882506aa4fb41ad881d1d6e206c3c68f29250e46947ec87ef29c6498a75bc82500ee509423b8487102a0d6c40e83551e7e37746f383c51d6e516c90b4eb7902a029c03b8fd924c617747544edd9b46209a9ebc827102a19249eb538da71a4572960d2c12b214e369c688111b8e205441294c7069e0d6480a863f0c92431476e835527da47eca97954d1036460479f8eb724320c944238f25276e524c7d7902721da34548108789242e49f40e98cd29d6f47ec75b86151f9243dc08b80ec9d6f3adc41291fb2bd203cc8d0805121c94e364088815104a47eca638359271a3e54aa9952f2302118422c915b202a18fc324948b282a428c413946b1ca657a48cc515ba7da456a9c6c811102a20949f690c522b5480e73392031f3147868fd85e723dd531ea6392b69dfb531c95b553d8b1a54f2a63d1fb104a3cc480e8f33298e204c2398827102a1ff477e881123c24254aa651e1a03a2094a63881308e6209c40a87fd23c2362409c813f02823bf4408930323c611e423b8f312b5a47ec63b881b16d24e34717807700da01fc405881d0b164aac833915321be03748a58427086234346338f2723ea382ca408dd3203e41d46a58265036a3df28a9d2191e4a37dc8a950dfa3f620944098473104e1ff40a08e2f00ee01fc40e880b0b16419c955806d027221649818fe729b603ac77390df1afe4aa49768ee10e2e1d6490a948d0842105c675904d25aa4c942019260a91b2094409847323c656b463b845f1a6e319c70591f49aff202c41291fb0a4235fc8d0506790161bfc26a9066a71b206c40a901d104a531c4098473104e1ff46c48efd23f63cc47528f33271a5204a46538d904a11cc41387fd1b1211dc7c58f2d29fe36746ac880b20964e840ec954f049e4e32925cc49249651c48f94e0b904a204c23988270ffa362403f8b95162a2b7c55b92c714a238b45568f6f2232517450f927723f220449a589791c423a1c7458a451ece2aa478991072b4255e408e89ad250a44d4ac68df5171e41f45ae91fb00ee202c2c5881d00da05046048139027e11dca138e0b248234a47068b8b1f9e312492585e321be47cc8db84cf09a644f4327922325213f3e7399431188230fc704840520b54786a638813102a3bf4408901d104a11cc41387fd23f63ccc8f08fcf10354786a638813102a3bf480e882508e6209c3fe847923f63ccc8f08f2528f248dc8ad51e1a3c2413479651e1902a3bf44088f31212a439c8f094c71026205477e8811203a209423988270ffa11e48fd8f331e6238949a3927d0dfe455c7788f75265e4b049b4948d0eae3ec440e8e2f297e202a712d0e7298e204c40a8efd203a209423988270ffa47ec7988ea51e6601444058f8b1c4a49f481280e301c2468487991769c4b20548fd8f33104a3cc4752805110163e2c77390e700ae437c9d094c71026407423988270ffa3bf44088fcf16d211dc4bc8e250bba4c3c7ba85bf0b8e4afc29b852123363b6c3c284311dc235449334e25a98e204c40a8efd10222c5456f8ab700ae287c93b91f923f63ccc4128f311d4a01444058f8b135a3bd4745934b1c423a0c5138a472ae6547c5578f6f22325174ad68aa91e26441cad0957922263dc488491eb1dce439c86f8c4918ee407423991e318ce47d48f08c09104e4c0c3fe847714a24da4963881d172a4a1489a958d1bea2e3c83e8e250f0a1dfc8788dc526664d72712cee710223f742e18ed50f82389494485971c0243c2712ce2501b23fea8f0d4c71026205477e8811203a209423988270ffa11e423b91fb1e623a9479991e12b163b547dd90e725023f3c40d82e9072e41549d093a527464a549198cfb22ae34dc6f3902b2816501c1068d8910163b9c02a93c31d7e3e2c2e1806d24da461c7278265105141568fd8f33298e204c40a901d104a11cc41387fd1dfa20448f08fbb1f9e206c87384790bc6415477693469f9f3cc484a954c9f77205480e8825298e204c23988270ffa4134754558b902a407441294c7102611cc41387fd23f63ccc8f08fe71e62562c40d82e9072e1cec8288fbb209a3cb27ddc2e925023f7422f93a50f46108a77ec815104a407486294c7102611cc7f388270ffa1f1477e8fbb23f63cc47528f332b16206c7e7904d0bc617748739369274220741fd92d310163e6e03b9206a5a74aac9698ee09f9f2054412901d218a531c4098473104e1ff43304eeda98e204c80e882508e6209c40a85e30f121ff423c91fb1e663cc493e9157234246dc776845922963f3aa63c815100e3aa4798901d23f63ccca638f9b102a201c97188251d4a41342ee90e72ba63be48cd8811212a553440d93a125ba46ec80a94c30c8a391c71d882700aa125c1ff83fd1ca13e6e40a8807104a47ec7528141027e3aac8dd94ff1b3a368c6e48d892986439c41392fd21b6466c7cd881b2742125c1ff83fd1ca3204441291fb1ca23f5c8a59097086201b4775904aa98f531c40a880523a957a671a927d01d9579e0e19036ab9b0d44776535da6ba) (q (ReplayFast.packedGroup 6 0x3cfc75794550eb13d4ea3b8811104a415c40e901d06aa4cc41ac8f3f230247648fd881b1c523d4c4119243100e4aac37c8eaf28aa1d7a7a9c825203a206c409933106b23d4caa98d031bc654848108f492146070ca3f880124ae50e49434d03904a554c82b91812b5a3aac5289477156a407440d8e2910220d641aa8c0926623cfc8fd8ea523b2340c9a7914f27be3d24851947f10021d629efc8131a66542475f514f962a2b7c40992c71c5a2ab47b7911928ba444c88d910916ce47ac40e881b24ee47e48fd8b9518ee41340fb8a1f296a162c7c5906b2812136499b89ad2aca31a42df85951dea29148a78a111ece4f7c5138aa914823c4cacc9107154a568489d91352b1a50ec9df952d0c9246daa3bc82520ae207480e83591ea647eca3b8df7209a07dc0f981f90b164dfc4129057203a4cc41ac8f5328ee399c4099385221e4b3c83d922f1d5646048ec8f251d96208c79388072a99399e1fe83770965443e09c910e9e4f20948fd8ea510524b5414a8f271a7a399c21d91fd1cca01dc012801f239a4442765c825203a4e141aa93311e7e554c7a490a328fe12cc400837706f23b2a917c813038203f48e34ecb9d9620a29bfc81b281213649bf922e9d970c9c1ea92d51d96349c9a44ecb9d961d6a6fbc825259e40741ac8f5328ee3aac99891fb23023a948ec90951bee32d48cd922d2ba63f1c875811903b234fc7a490791cce12cc21d8d171a2247fc8a180e700463e626fbc82523f64ad444781d9275604649168fc69d571774ad78eaaa66346049988823100e37dc8ec8ed51fba4e4c40d91a1209a1ecc9d051a1a3024cc441188071d554cc622c92b6a0af20941ad848c9bef0fd48fd91811ea637dc2c8905708824cc282bc5dd1046201c7554df7904a40741ad881d07ea37dc8c08f5320ae4684ac7923506b2515c5ca91fb1d4a476460484a317f6129476a8c772b3a344c22884411a3a204455a8dc71046319c4039025272625e440d8b6926f2287c2c58f8b1fc641ac77c89ad2a5a2c5484e5379a6f20484adc559da302567441291fb0b164bf2acec8251ea63ebc9d78a51203a0d6c40e83f51bee460482b91a12b1e48d46ca83592b3a515c5ca95ad222647ec75291d91812128c5fd84a51daa31dc93e888f0a5e25e44d695bd1c423a0c70f9577155a4cc44118c67100e3f749c9947910362da477b938528ee3be48cd8ab71ede448ca6d8a1f1c923f8c3bf8a272a5a567c58a8a47265a4a14979910915522b747899230a5e718b48dd4ef7a3f620948c091d91daa415c41188072726206ca3c8c671f5e294480e835b172a20741ac8ea52b5a302463b8811156a371c77c92c715be408477b8ebd1c0256e450f8fe325e654b2adcc05726f2046c0775331904a47ec75291d908864cc477c8810ab1f20948fd8ea523b23b546f28dfd2b1e110c99895b91022223c77c558f9046201cac755b9904a47ec22195b8a34320948fd92ab0a6e208c22184412b7356e499853af904a3d4c9d7901c9bef47ec41285211bee531c2c5834f06b2378c22888111b8e17ac8d090f8a173209479f90b906720f54221901b1d964abc85250b9a3f649f4405858b09aa42e426a91fb0b1620941aa927d06b20d3c79f88230dfe4abc9be91a524de15349d0921725b6187c6c18d791abe0fb41ed83cd25163ef42e192890a92176c6c58dd724154b0641287d525814b7e41293ed2a9a206c9c2880b014e4b7a7ecd4c7104a4e349c2920310163f6441291fb27ae54bc40a91811d4a3e2c4d6858b298e4e349c2920327da55345b48c7723c6319c8fa882706b620748808eb9156e1f1432492d31fba377c6b85203814e503a880d3ed1b113ae6412834f1d721b9c37f91fb1d4a0d6452891011a5a34d4901933ea7af31dc8f18c6723ea209ca638825271a0d641a7945706aa4fb48fd835b172a207479f93d7156e3b744098adf24ee4b1c23b8eb710164aaca04931925fe1be437f86e712f24c1ca7b8a1f1536498c8815101962a2b7c412835506b62074405940929ee2a6c40992c7069e4c1c50f835928ae25e48fd92ab2b7a3a2caa48aad1ede4464a2e8a4524ee38847418a272a3e2aa478991072b4255e48898f71221247ac9818b9518124a1489a958d1bea2e3c83e91011bca48d4a1d8b89283a39d46068e7918164fe48598e012b4e509c98553f9962a2b7c89a958d104a0d54604930306b62e548898f71221247ac1ac834f102a515c409927712f24b1c9fc8c490bc63cb2880c813258e2b7c6fb91011bc63a34a2593391a5238347048b8b249650c2881cb69162a444c7b891092b7a3a2caa48aad1ede4464a2e91eb148a202ca049303181236243ac8a511dc23d9c6fb91011552378c8818f132672289c8838b5f148256845bb959916b638dc5528b7322762e3c89a907d2b1a2d5caae8e76a4c72094a6386ff2432204c23b8fe7271a4fb490a8fbf0e86105c20d906d1b120f348af92631bce0484036928d01ce53ec132826725aa100c82252ffa3f62094a63835b103a0d5440592ab0b16204c23b881527da3cfc97f875509aa488c35a85db22994bfe8fd8825298e0d549f692ff24f20d6c40e880b28123cfc3aa938d104a531c1a79307143e53dc4bc881306aa4c0c1ac881528ae2c541ad8b95103a302490a8fbf1c52105c8368c4916d20f34a1393671bce) (ReplayFast.packedGroup 6 0x319c19c8d4e9d0f2da440d8b1528f2209c40a900315be3cb42ee8a5110264b1c93b91f91d0e3bf4898864922b94e3641288151b8e3bf49c6881b28121be4794880b1da63b0a9c6c8151e5a4e3482685e31dfa53dc37f8e909d9b3b3437f91fb24fa209479f834f1da64ef420e90e725564524405828300a23cac7cd50e7a3f649f48739479104e49ac8a98edf1f353b3637f91fb24fa439ca3c8827078a3b347cd87b724d53a46a3c94c71e7e485c1ea8e912a0953de4128f2d209a205487385e328f2209ca6393a129ee396493c919527ae54bc8cd90db25be1bcc7ec8ee10c8a18cca199396a5bf51e49eb952f298e439c4138fd51e124b7c3e190ff258149e68fd8e5928f2209c8ca927920063f6272cd479104e400c409526ba4d63962a82d3d72301353e05388251a9e54140754ee59c023b9494992b0a4d7202c37f84d524d544c650f8811156e44c26e3c825103a0d6ca634efd904a0d5477e558582f23af4ac2500f8c92403a761c0771d8551e695b8825298e0d6c40e947908e6371c23788152802570c82693112702465492b94092ad14c46a6395c3209a4c44ad793991e7e4df47ea5311a98e56bc9cc9311102a20941ad881d06aa3cfc0928f2d28b63ca4a4b904d0bba206c90a9217079a4f0a988d311153642e4ac48a512b5e3622a00c8152b5e177475450b9a3f61edc9cc8825298e51e42398dc7102a4e14ad7881308de42e482694011e46396c32290831f7e50b49048443270233847ad4fbf904a531c1ac947908e6371c3c48fbf082a43ecac89455237d46568ca8814a17342e4ad78ea8a1732094a639399102a56bc2f1942d21723b4c40d50b9902a51e441284731b8e4e8424f9083232a4822988c82528f2531c9cc93112b5e20541ad881d06aa3cfc2398dc71d524bbc8268ddb103642e4a7b5589904a531c9cc95af2b123b4c5b45589904a531cad7835b103a56245c08b7f24ea1a546ac8ccf209a3aa2667c82528f211cc40994c706b247ec3db939926220d546e38815270a56bc1ad881d1e7e333c2ee85e10bb6572489492ef0eaa1d6c90b864310364854a2a83cd10564e849e18deb07fa0ffc039806d02324cea667d5af1d5146561ea9380ab132094a3c94c7273256bc2439589232a4eb46675195904a3b4c40d4ccf935a4e64ad7882528f2333ca6393a108e6204c1ac91fb0f6e46548fc8ef506aa50dc3da8b15102a11c46e393c506b62e5440e8c091e7e287c56e8d891b92485c55b83cd28763d24710902d217225e2988d5af104a531c1ad881d06aa3cfc98894ff023647046c492ef242e3a749e15399904a333ca63947908e6371c40a93852b5e2c548fd835b172a0d546048359143e2b7440992190dfe1b9c37c86f312f24e6440d8b69286e4c1c52894db10b204e46ce95c329fe046c08f90031ab2439c9d0904b03b226b484183fd07fe125c9bb908701d6450454d92d5233632c465c81c90fb648247388b7f1472545ca16543b9d1655dc8f28aad223644247418a27148e4cb45549125223251748f58f13220e55f4ad092412876370cac6959f250a44d2a6dc825298e51e42398dc724321bfca6d847106b24c7aa6dd479104a333ca6383550df2206c40a94db0bc641349d0849f2106125c24e849b07fe11cc56e8a1f08e2371c1ac93c50de61bfc4bc86e72b7a3a2c9838a512aee4794a7b8a9b155a446c8fd93852406202c2c5881327323884a1b8b6924322c541ad8b95103a302471a81170246048497191e11f5e47bca9e8df1135a412c0ec87db24122adc8c8922d0be23a0ca9a94a91a7650b47b78295287a289c20b8f6722323dfc91a8aa919623c4c7388e8d2af9536ead78ea8a60f20542ee95c2999f205466785dd2b5e3aa2667c82528f211cc6e38471256e333c90c86ff0df2206c9838859298e4e14a6d4ccf904a51e423988131b8e2054667863f202a4cc4ad792b71cd2202c0fb91fb08e211bc8758ea31faa4ebc8ec8f3327760d6440e950f217205c4983811b03b143ae2de95c2999f56bc8dd53af903652ac8ec93bb28122072998c3d7270151e6ad79479202646eaa3cc81528f2204c998880b23f62094ad793af00ee43e480e952f1d4a333c87594ff245a3b148cd4ccfa56e4ebca979331101651e440990f9199e56bc053940f271a3a4484a8fd50f12562494b53afab5e17747544ccf999e1774ae14ccfa8f2209466795af10264cc44058077275e347468d95df29fe481aa3cc82523f651e48c0901d2a5e3a949c288111c863be2a3cd4792b5e47ec41291812a5e3a948cd94ff21cd51e6998880b23f6450472a95af256e029ca97954d28f24094676522f80a203aa998d1fb104a460480e9331245e40bc2f38811270a4502817c82523f63a948ec902f233548be9178eab104a415c40e901d06aa4cc41ac918123b247eca3b88111ea6490c90a8fbf1c5251fc411880725564fbc1fe83ff29fa34bc69e8d371eb241349c68139236e4b543248fad1d5e4864a2a926ea7df208c21093ef2b8151feaa983d529fa1082921ceab2662490caa994fd1d6a2004412901d26623aac921955329fa51fc1aa8f3f0eb153f6409901d07ea3d2475e950929fa555a921d4771022209482b881d266247ec8c08ea523b2208c40392ab2486340c2c592d29a0720944118807203a0d5479f8758a487209480e835506b2))) (q (q (ReplayFast.packedGroup 6 0x4adc0a351afa56e46ba79ac55d298d49b62ab94c6a963153ca634db38abe531a85ec567298d49362ad94c6a657154ca634ff3a56e3fca8bfd2b722fd45f695b917c9e0f3c1ca634ca38092328c074503ba30611b49f6903b2655572e79f8f30a83f507ca6352c9a98e07940f0807b25914e7695b917c9d774adc7b950cfa56e433ca63544387ae3e2274bd5991d2e2944a21910a9bdf01ac71f81de9e773cec37f8deea4ff34c493f92aca177204c85d906d20823aea6f7cdef1e76208c4078ca727393ceea638f3b2b964764926932eab973cec411924d20c2531cae58def101e3cec41290bd237640549268db31faa46947aa8ed5256a05dc0bc880b09aa15342e194b110be20447bd940324d93cee95b94c71bde203c6538825249a3cec79a91bb202a495485e93cb2806495c79f8d1922fa531440e4f3b8bc63cd26d9c8251bde203c6d98823194e05b479d80e507ae46c26d9cdb31bde203c0b688251bde572c7aa4db39b6620946f7880f02da3cec79a85bd0fce03941eb8ed52a7d36ce6d985bd1e6936ce6f7880f02da572c7ea8def104a3d568ec90a11ea937be6f78824a96f4adca5b4defab9637bc6d9924d24fa3cd48dd94a1202a4e6c9d592fd0b66153442f86131fae115c22a845927694e6e926927d273654a6a6392b503b25354798539ba56e531ca508f351bde36cc926939b2b62526c71794c5103a54a4a999412a73746ec93e908522f24e6c41392b7214246b431590f9102537be6d9924d0dfe572c8dd94a1256e486493e93b507aa0f0c1e5881b0dda37bc87194191026457c75f92e91c5e4ad485090d30c2137be95b927d27564bf491290d2a76b107c8d88fcb283235249da88129b67208c37f94c7256e49344119061234a3b54997939b104e1edc8ec927d1b66137c26a8ee71036202c87c8ddd2b963cd48dd94a1102616cc80a93a10c7e540484388112bb6031406f80c101b64b1440e929b1f5636ac315926f210a37bc6554db3a56e49f42a68db32736209c3db91d921f2204c85093f6a0c34184a63539ba73649368268f34a7374adc8ec95cb27365284409924d10464284a4d8e2f03b2077466d81c326da495c90a8fdb24320cdc3aa524d8dfe4934a6392b70f6e572ca4494a12736204c8dd90151fe2414c40d927d10be3f4494a83c51dae42949e49271206635da7e8d4c724fa4764ae5948929424e6c40991bb202a3fc4829881b10223cd47e8922d206640647c192b51016491c75f4fd1a98e204c93e8fd11d7a412ca6a8f329fa3217c40d83cd214a469476a8fd0a14b42848525053a98e1edc408927d0e0a217c82981d903ba4ad480c9271240e457c75e880b294e05e46a08f83103a35ec8ac92b31e0e4a92829d4c729aa3cca7f8d27d1fe21edc8ec927d20a61bfc2a65053a56e531c40d939b1026528479a95cb24fa13542d9880b206e377475e92950dfe414c0bb8e1725b23cfc390927aa49b531c3fe924d21993e8ea638fa3228e13ac8bd549da93a531a7aad2b71eaa076471a93229e8b4adca63881327ee42fc2ff8f44a5d34adca63915f1d7e38bc42092e922f94f560e581bf24ad355e95b917d244a45e2763d2b7298e3cfc763917d206e4f946ab954e9f0f4adc8ec8f8727a95306408914b2bb548a691494c3218a20448a594c11ef5495692c9255101e4964a6c92d09963531c95b87210d664342a83cfed10154ed68ec8ca7084a575c72593b4a9d31baca744ed9a98e0f5c2ee8ed9209a107c67b9215199a14bc40585bb0b7a541c0b790810a3e53b471a916d1cae077c9f08c9f1962487c2128cf31036458c8b292191dfe43a48d89395100e4bba7d4d4c71dc23ea43ac87210e3220747da8e40a75b329c1184def80e20bac6f755dd9026209c23995dc9b8f1ffc413882508e6493aa9fcca708d951e695b89aaa98f203495bd2b7298e2054a3c8827102219248ae54c7a98e54fc6e393ad28f2209c4129385297a1fec7dc9479104e20943fd9385297a3f02a9fc1f71b8d4eb66e38825298e4e14a5e81f7275952f66e392190df21bfca5e953f10354eb6a3c8827104a0d543fd84871b8e4eb49f94dc7a8f2209c6e388011029371e95b8dc71dfa2054a3c88271e5a41342f185dd2006204ca7886ff1da6206c76694c6a9e353c481686f9103651e44138815271a400c409813f104a3cb42ee85e3209a531c9d0811b03ba07640dd81c1036a47ec54d95ad03fa3c2c0bc8e81257147ee63b947923c62054796904d0bc620942ee938d10b204e481692190df253c49c2811b03b2209c8fd9003102607740dd81c1036a3a9c63391f516d2206c09f905b162a2b7c52892c71c5a287c4bc86e70de64d2cade8e8b148a3d9c55792771c42047c4d68e83144e2904acc8aab224a4464a2e8b5f16ee479488d910923d20d6c5ca8ddb101631246e38efd18124c0c7679285220e44d4ad0958d1bea51cc5ab8b8f16de41f45c58e731dca3f3c928913726663d92753c81b07aa3a9aa78d479104e3acc408502da8f2209c40a938d2006204c79685dd0bc6413477e8ed31036531c816811b078a457a769c8251da6531a785c81310b2177441291fb1d4a3c2c0fe94f12b0940b6a638f3f242d376e40d9479104e2054801881324ee25e49a58e211e5a17742f18c49209a478c63b8ddb205a3e6c0288a9b1a564a4c7438e7323ea) (ReplayFast.packedGroup 6 0x485485d85e31d5142ee6538ec9297605e480a841b26ee209c3229033217549668688ce5242a4db2764d053104a3b2440e546f994e51bc9ee9088aa7f329ca9f9259104954fe2218ca7230654fca3795d524320ce4197881b1e5220747c09028a4b3460492c846f24ad33d641388071046110c4048825209a107c67a84291f2a43842378ded24ad33d640488071046413441285dd083e0f5c50f841b19ea485483493a110362c54528938315ba209c2218c6918ee4efc9ab8c09101e2a6c9fe934b1a4a3ad4137826d2a0642f49e58ccb19ae38fc7808a37256a54ec767897924fa3e9c9a091ac9d9f2d9c8fc8ef51d1655dc8f28aad223644245228f671552449488c945d23d63884a258e83250a3b3c7369135220e4e1cac695a119a154ee54d8c090df654ec7b05503904e201c41184431d6a09b4137904d101220942ee841f101e4d2c54d83d7143e106c67a921520d24e8440d8b1514a24e0c56e8c6918ee4efc9ab8c0909a2540c6658cd71c7e28dc78092b50b86358c8b387450df654ec5fe8f6192f2491c7b04f019c7e37bca4a8cc9a94e2072665d21519963324172881d20a63eac71a953324fa32ac0738f0128f9540e1eb881b09a24854834882708864cac9268fb51aba459c33f8d63217e170c331866b256a20744058def05ca335a692c8071046203c1e19069103620942ee8655209a3f9c23784a11a4a57647c195032346202c995924d217a4f54aa78fb509a23574a4281df22ce2074717867f0cc650429c1c82708e651ea9fecadd104e37ac8268809104a17749d088071046107c834841b242a0f5c85e8a1f1036294432a8c77210631a48fa8443277e4d5c8fc8ef51812330c65f8cbd197633044078a9b27964d2c84b93fd270648b42f785e71f4a2adc0d1819b24ae381485a918d0b1a170c26f84d912f23d86736944aa7072a6c4078add07ae287c834881b14a24d5c6618cbf197a32ec6608f83237a202c73693d5146e512c4bc84df24fa4e0c7b053fd904e3ad472a9502a17b206c4038823104a4cac9268fa11f6a1cdc3ae8f3f1dae414c85e8de5103a402c9fe91672312202c2d98ee7288e3fb4aeb8f051f023de4407908509425762a69cb6715ba204c9ab91f91dea3a0c70f8a27148e55cc8f2932d155e446c88491eb2af238dc5b085dd14a2176c2f0881b0b5616342c18a0926a2490494291352b1a37d492994731bd233c45a68ab71bc23e8433e8b4ea7972ff4ad487410e561ccc9368f4323593d866f59215103652140ef881d1c5e3d848298f6b1ae645fc7da8fa129ce36343ae4f6199ea206c136836506d63d841c193cb29a61bb4a738db10a9a38d484b804501e54f2e7f5804501cd356e171841a9fcf3f9c4125545943e44ecaa28d5aa327206c7d0900b09a2464aa63d4c725064f2aa17c813249a50baa01d4c727964a0e40a85dd1d514f2e40a860527964a0ca6a8f32a507531c4128ea9209a46ec80a91d903b205dc10e817902d2202c941881d1e62500ca6b834d06ae4c6c6f35283a142527a9e5d4c7104a3aa482691bb0c0a476441193cb294242847ca940329aa07640ee817902d24ea492b91df2505496e92d81d8a98f4764a638fff25b2208c40a8605104a4f2c7ca94d51002209c23792a523724134a8d81d8a54b208c4128f951002209c2378f4f10264f2c69094d728322044a418ded24ad4b6640488149fff20542ee9515104e46e480a94c71046180c8ec882529ae20442219575289a54047ff9462a9af535c4124ded9046438c193832f1bda378aa63c807102956de850917ca8f351e4adb94c69f173e2ca634d4d9a9a531aa25d47928953d96a3c8f64a56f4adc96c5073a8f241ca821d043298d4a16a3c92849a1f343ca634d7b9a1e531a673cce7298d422e84594c6ab574adcad54ecfa8f23b3a96bd2d7298d4ff69fe94c6a2d745aca63548fa91e531a6cbd2b71b2d4a9e95b92a6a21b51e488652cba56e4b2aa08d2b72821534e95b94d2a5f74beca635587ab0e531a701d4c728f2380aacbd4792b2d3ff6a6394791ff954e695b9538a65f4cbca634d5ba8f2356a652d47919494906a3c92409d0751e47414ef5a8f23bd2742d4791d09529ea5394c6aa4f549ca635009a012531aa70d2b729c153ae95b94ea9b27364ca635213a426531aa76d4ed298d5356a6a94c6a9374adca4d4e8fa8f23a3aa4cd2b72931527e95b949ea98b5314a6352c3a56e4b0aa29d2b728a5401e80394c6a5cf4adc97353e5a7ca531aa02d405298d4fde95b93f6a7d34fa4a635345a68a531a9abd357298d35ce95b8d72a61b4c34a634e3da56e38f2959d2b3298d4a7695b929ca5ef4bdca63529ba56e4a6a9e7d479279d44bea3c912ea15b51e485650aba8f242aa895d47922553da6a3c8f689edb51e47b650d3a56e434a8a2d145298d434695b90d0a18f431ca6350bfa17e531a86bd0d7298d402e80594c69f674adc7d952479f16531a7c1cf83298d3eae95b8faa9f3f4adc7cf4fa19f42531a790cf21298d3dce95b8f729ed74adc7b54f439e86531a794cf29298d406627594c69aef13bca6351ada56e46b277fceff298d465e95b9196a7931c6ca6350a589f2531a76bc71f298d3f4638c94c6a0a71c84a634ff189ea531aa44c88b298d32ae29a94c6aa67147ca6353b58a62531a9cdc51d298d346629794c6a4ab)) (q (ReplayFast.packedGroup 6 0x34c44124d6f98ce31a43eb8d309ebf208c403954c9c3338647af8e7a9eab5134a559283298e3d52ad6c5dd23b236446cc95231fa255fc6ff8d95209a30244008895100e209c58a882518ee208c63484292b5a109ca9684251b52204c56e90bf27ee3dac7d9927d1c5e35bc405897928ae4aa41e185db27ea4ad4aa790871df211bca518cf510214fd64038823209a17748ec88951002209c41284251fa210a46d488131ed638bc0ec52a99016294420f8f89210e45c4a9281df19be420486cca1f289536a62ee904d1b52355c20f906f1a320fd486c53c9a79236446ca904d24320cdc9548fab22fa4fdc6dd88130eb64894aeb8f4ea55336446cc9219066e4aa4413952318124f24a4f880b18d255fc6ff8d950bba29442f1904d24fa25e419c8327065e206c6f1945727ea1abca2c8dbb219e36e43aa8e2f104a31dc32a93bf1db22c5450f95cf08ba107c84381d8ab9f513454d90f915ba46cc83f944b102228dc22193d5230556dea26880f0bc6177482687fd104a0cdc6a490372096202c7178d192b6e491a6a4c1c30376495c20f91b11f963524ae74dd1901e179c826942f1dc642148cc94d5256a16346e881df0fda54aa771ccab1e863b8c3e785ad0b5e369c8485415a016539a910d44d101e095c9ea92209a67428c699882710265054729948f275645fc986ccab2619369e6d88da729cd574631591b8a0e341348384f3d81963cf291fd4c3247d3cf68a58feb065e0d5c79e500fa02a452c40890c5201e5742917c339245d4ffe68c880a9a633ceca26880f21764a0ca508d3110224ffc99f842507963d2c20b921503b2475caa98e2f1e7e53546908d0921a238d48a58337071e03b299fcd3110224ffca26880f294246ec80a928321764cfc40990032832209ca80925f2aa2077c71790c9254651147808417198e425c035880b1a32542c7c1544587fe5112780c3d5103603040628f01260a01c466452a3904e0ff4951841aa19343247c65445a88a37ca780c0c1018a0f5440d8f01212d4cfe408901503b2078499f81c1036a06ec9b6955524ae331c20f8cf7267934c6a5091bb202a4a0c85d94911d664314409882721f2554c9ef9138a7ff513440794a12376405485d93ff1a3254cc655880b02fa21040b58d311026400ca0c88272a02497a698d4a1237640547549283217641c4ac190372786209c69883c3038206d490a8eb31f52107c40882dd05e2352499ed0972bb54ffe95a944d101e528485d9179210a575c9ff83cb02fa350420b880b267a204c87c90a1104e46b4a4f8d7d103a4acc8ef87db1fb54cf6a26880f245a46ec80a863f20065064a858f1126ea204499e882708da38bc7f88f3f018a02f40608ccd065e45429ffd44d101e4ad4842922d2bae45e4a5091bb202a3aa494190bb27fe204c8019419104e5404a868cd924bd4ffe80a944d101e475c850918129aa36a4862904b083e4ffc75e50718bba178c81b81bb0386497e92b8f88a43f425c0754da987860f2c97453e1aa9e0762788d1bb0c5646b2aa8ccdf19ca5542a85d1bb288718ac7f9555b8b563b8aa76c813209a18fc8dc53458bba51344078801104e201c4048d1910164d149f183d729da41bc20f84172ab60ff490a81b128861094aaf950b1e2246c440e93e11036486482990a527ea45a46d490cea88751344078d1910162024400882727c6556ca768cab1c6a510c80f921f24be41c46718f771cae20747178cc720a645fca75881329be11cc8e18109020a41da9a2d44d101e3464655927d12f254cca918809100e200463b8c69277e30242ee858528de287c9a28ef520d628445139565100e20042ee946f1e9e326c4095565a89a2a6c50f906b2aca291cab98aad0bba203c2c2882722261094ab19559084e204c56f908d2116537c239951f223638845549241224a42c4ab09119154a381c89391071c2244e4a1a9337156944e641390a308aa3e22a1acd332a4a50d47b69139226a383cabc8b61223a386c8968b5d24722c5489b53378c32110c99b95bea8df209ca26880f1022110c79c93cd2a02206c99b8cd5084a499cab14cd5904e20442219501243a460c87190690796495c1978cd50426378c23890e11d5d5136a26946f1d915136a2685dd209a329c404880710023d3c32a8825104e204c7ca8f311d0256c4237951b297607840ec92e529aa4eb468c860119ca202c8d1925728c6423ca4191831c023b54756544d994e20947548f2d23723d3c80a881328323e548c1944d1d3648a2a37d46f104951b689a909b1c8b56349b1546fa8de3914a36904d0bba4e9440d9403194e5084a6b881d1022529ca9f9043244d39162f1946da8da3aa2a37c0af280640546538177275a40cc413946d1d5249a4672946f102218fc8628813092a081c7225403a8da46ea764d1bb1d9242ee8268ea89d934a0c6538ec92176500ca098cb1103a42bc4058fb31a3245f486b8d7b244a53340bc8611296a18ac40d881307aa0ce473f95831a9211b2658ccb1298a3aa2a09cca71d92504c40e949f101605dc057903727ca49649d65413a80642bc7c7880b10363ecc68c937322fa435c6dd92252826184490a8d7d1f6a1d5285dcca71d9252ec0bb880b1f6642ec3aa8da10eb248646dd92f71c7a45f440e8e2f2baa3e3c40d86f91f6a3514995925b102557562f18ea8a177) (ReplayFast.packedGroup 6 0x506486288131e5e3af469191aea4f753fc412880924f556ce2139228a4f7208c1ea93cd05d246c49d28421084a4134a7795152372209ca0c8f49102606ecaee8f2ea9ff53fc4118d31104953fea7f8d31104953fea7f927b0096445495e881d2922204cad98827195e46ec6c4882521f24fa486291d927423cbc94f8f871f16342c71a880b01d6421c80793e528a233bc90a90d0a4f7319c88a8d9d12f2012c95e8b95103a37ac6618cbd197633044088ab72696425c0758e3524f63eac54d953d2782287c7548caf1b1246ec2ed85e114a2360494888251fc247646568e17245a18ac9388f4126c2066c6f38ddd10163fc47b94cad98ee2c548fb8ef51d1655dc55691131ede448c8848c49197a32ec65f8cc120b637ac66185ab0b1628244058e6d195a28447fe9241014602c46ee8a2726a2291ca3c92851d3255ec554958d1e26383488f951328ba56845af95791bea447471b8b8d29a2368c9b39547102639cc87c8e38a9a353444134fe1a2f246642da8fe11fad4f064088cc3197e32f465d90051e8248b484285b71d51445640793e9104949ee9f48824a57b012c95e927b1046413488a91d923724f04a0c93c6a7834f048ec8f4f10254af695e8f8f24f6208a88acd53257a0b848269515104e3e2c405827b00f649ec411911507aa421c8d58ca106720aca93dd3ed2781354e9f48824a57b20249e052c59c6a3464405908725894f061708b152782319c79d8979197a32ec65f8cc120b637ac95e882527d2203c54d8d891d5246ec85d911314a2176c2f09309082e41b49d08a1f079a354c604927b1e7e0d341ab945723ee3bd47459577155a41847a48f1522e23ff452295991d322a945559127224a447c8918e0728ba2d7c88e93b925d2204c56e93572922441c7108ab72b424904942957916b6442c89a90b72b1a386c89b8c772a5a48e48ba95a9195649b48d652e9a7d24ba440753b9893e4ee2830d27b1e7e20946a991bb202a4fa475493c11046362495e88272b6a368c32790611022204c90c9074a4f7209417092bd21764fa4407927b1016491c8ec91d69aa70d4c6a952bda78232bc4115075904e32f46608cbb1986425c17085e12176203c9e08823009637ac83a880b248e3e0c68c858b0f6a1edc91692bd2b0638bc86b94d51fe636d478c8d7d287a3f9c6f28ee10f86469482885b91f464552ac1c1d922be560c6a08f071f5a1be495b52bd83424af4956507585c232fc65e8cbb198209ec03d9207078a41d415953c19a622092aa0c33928154d96025934926ca03a26a9cd530666201c40488011046209c1ea8f8f1e5e406c82695411025354e6a9880f05d242ec6ac927b1016491c8ec94ca9aa74fa4412527b882e0f349d0906d24f609ec03d9053059e527c6a993c12a9e51029f4d44d10463cb4a268823100e4134a268823195e4fa421a843323764054752816902ee086c4059377290e191440893611bce49c48a580cb29864bec7d991d9289a3d7c829881b24fe20729bbd44d104632bc9f491d9104e4ddc99793a1274d3a968dd85dd209a51344118caf27d210cc75291d924d207647178d01104e4cbc37986f90dce206c9d0956f1e92204c6728e5f25393406a4386451a0132be4028cae9a03204440981fd1a014fa6a268823100e46ec7548d892176178c9f4935b101652ec0bc95b11d6240ccae78827276a4e6ca44937708364e8481a9215103613647748d95230211cc9738812ab6305e49ad880b1c6a573ea2688232b9e56c49ce8e2f1fe24f0c40e921505c24e9c3aa55cf9e623cfc1a995cf273952ee9f4944d1046201c85d95cb29754fa6a268823100e3aa42f190bb1b1246eca6393e9101605dc05790af206e45cc0ec9511103a339480b8e2f20664e74997882719564f9c40d939325de1bac76a8e5d217e204c1278dcd06fe522a9f4d4c7289a208c40390bb237634649f4916128ca343c1188ff32a16561c6808dfd0c2a434c7845465a98e4fa48b0944d1046201c8dd90152176362499794651afa18ac78b8fc71b6650f2a32d5cb202d45ce79f8f30a02f3ecc8bf880b1c5e05dc0ec4f17a89a208c0bb880b100e3aa42f190bb02f205a480a93611bce204c86294c308e62044938914b104e3c5c6fd8eb1298e34649f490171f663eac79f881d22e6206c3c684d92726519476a9266a02f531c0bb880b27d205e40b493611bce208c6be9017239235548278de51b6a527c40e9155255a3f7440d8ed509b2499ca32504f9b2a413a80bcdb3209d3c5e06581771016204c110958721aa3ecc23c8f3f1e2d3406a2695111c6a02bc4058d0f1fe602d440988112376362480a95871bfa340406592711d7e10cc80b94c727d2434ca7c4e5da89a208c72e8f2d21764a0ca6292810836105c81f8f7326ee38d4a888f551d3a350a72ec5e31e5946a616791a91cba32ca6e1d35723f23bd47458b671036444c4088ab726963dc471091091d06289c523932d2ae62abc5548f6f1e264464883945d2b4247acabc8e371b8644d4ac68b5d1bea2e3ca399543287e17546f44dc3a6ae47e477a8e83144e44ec5528e972482370cacf8efb14a24a12a95c6432371350e6728d42a6a74d4c40855cf9fe2207276ccf3f06a6527c40e4e97a1623a5a67ac28b1bc54e2e2f895389c33445c70c5061a17641849c553cba7962fea9fac7b51046)))) (q (q (q (ReplayFast.packedGroup 6 0x4054acd88131e9e3cbc23984250702417caee559ba02a4c344008827104a201c4118cc3197a32ec660863f28322044a8090972036432492b4ca9a61a354c40792bd1a6620944008827100e208c3a987510e9e41342ee8ca9103a0b8c1a991592b36106c7978f491026568c8ec92471016011403d90872126339cae891acab4720941a98f2f1026208c8448f7910224884a0295a3101532a62ee8a510bc2176c98686551aa6203c95e881b240a201c4118337104a2c54699874917fa31a463b88012a5a209c3a987510e9e2a6c8898b671bd6330c65f8cbd19763304a4f94a71cda011473e8ef5195238d493e8cab2a6625e490f8811156a41ac7fe92cd10262b74abb85e71ee22ab48848f6f223251748f592fd2ac63bcc50f951d0b5a16bc6ec94e71c5e56ec805917ea5fb354c40792bd0b564bf471794ea9ffb20044138825100e208c7a79071884a41c2a8ec825162a39f477a8e8b156a5474ad08ffd2b322a9489d8e032b1a37d4abb8aad1ede3874741881120e6291c74c8aa91e26447ca2e957926ae179c85690b71c36558c8cf90f928c238326ecd2bd25fa41342d685af1bb1467e40885e7104a519c8cf91ed06a63cc26eccd53101e4af440d94a71a66539c2e191631bb21654332935f1bd205f40b58e0524bd4bf640d92b50b6a16cc9af9162995317842ed8d53101e206c4128801104e201c3a987511d763eac654881325fa422440894b30b6a16cc2d5916328ce198c85f52fd9f56206c8ec92fd275657446c985b5282a4e2a654d04d104a354c4078f4f244a4bf2986d30d104634c4412530da61a203c9f48824a61b20949868cbd198232ec6618811212e32a464e8f7b202a46ea64ed2bd1a62206c3c68ed50df24692654d30d102243bc65e8cc11976330c84b92051a664af45b3881b197e327c6548c9d200a06840d18b4d0f1a38cc73691e5101642ec7548f3b1f2246ec82680af1c6a16147f091d91c6a54a27f0d0151fc234c441250bb8b0a202c40d8f29103a42ec03d8ec4a3cb1e34719880b143e204479d85c523ca2fec5fe8f971e524c0c37c872b0e6620744138f4300f644a487d93a325d6381c70b4f97a1aa2ff45fd8f9106de3faa8f2c80b10223cec8f2881d1e523e4471a80af1f2e45e491687b7104a434c95091baa1a734c479d8f291f2238d42ee904d0f1a3b5411d91a50dd6434c94d8e2f26c24f828f2c5dd14a23cec55b91e51c0e3b54412878d1a621be48d24e07a54245728f2c97923ee3bd48088a11144e291cab98ffd1d322abc8f28f6f224656645558f13223e381c8f48e1d2482202c6248f971f223ddc6048f2902ee553c5cb8a9b233642d4990951d250a38444128c771c062d7c6b78e0f16ee2c545ad957d28f256345b995191c1a44fa719c4d91c6546ae405807b235553263c686f92a9a46948ec88250fde4284a648ed10ec1483e8ec920921f2478a722d1f71dea28445138a472ae63ff474c8aaf15524494acc8aa5224e447ca2e8b5f16ee38dca8e913b2b42380c722551da3ee3bd45088ffd144e291ca898e992a394c369868d311049474e8e991629d3f3a7c9078e189e531be479450b1a22642c474c8aa9224a448cacc8aa5224e4002986d30d290e209c95e881b101e208c3c694e9295620948ec87b72a5e571487c90c52a4d4c369f48824a747202c058828522dd34ce6998823100a178c7544d33901234c4412548fa89a36a4a4791b90c5e45fa94fc425084e4764a26881308e64a7ca4f8da910165454a6f90a302d634ca9d9d29527664e8aaabc8131e92523caab917f261a45f2ae8d2fd275616ccae852bd9bd64af440e91151b0a53847f454ad904e4134a7791b9295a54048648de6a9c33cec6a9927d20a6201c4008ebb29c24a9c41193cd104e2094717880b19e60f54221843f236220448ec8fa725c24ad48f34d85a4320ce419990531046201c3aa86ab0d6a49bc8ae8f2d1b0a176c96592131ee635cc8bf90cf19564bb47d08dab104e204c784927ba3b243e27f4cfe924f653fc54d9329143e412458a954915be012c88a80e7281603a471a881101924fb4a59863f2852474293dd4ff15364ca450f9049162a552456f804b222a208c93d954101ce03a44088e35019218fc2f393012122476476a90e2a9ff4fa44125329a652201ca7f532980964454411927b07be4ca465191b11e0607dc0d850498096445451c8a37258e4124409905b104649eca26954101ce03a44088e35019218fc2f394b32b4a4c0282dd3ed29fd5526aa4880729fd55264bc920523ee3bd47459549155a29146618cbf198232ec88a92bd103a414ca4f8e6d1c3a3a0c5138a411d322aa4892911928ba444c88d9109197a416c5af911d10164d945ca882318d249ecaa08ec118ee4d244088ab51c6a02c48358f1329c2401c8838a511eca3da4ad09285226644b4abc8df51c1a38dc5c7912b171641f4ad3941d2166445c6078e7b277e208c69888249fd353fc9f6927aa6cb445486a936529fe4fb493d50d597fa2fec1ba9303104d4d96a0588112692012c073936521aa3fa46fd880b0b164e24a91520592be03244b0527ba9fe20946a99115257a207465f8cbb104649ec92a88091002414c0a68827293e48141ea93cd26d6202c8d8901b1daa33cc8ec8427102246bc8dc95c71a4546be4088da91026408c2d58ef89a47) (ReplayFast.packedGroup 6 0x3bbcab194ef295d3f2e8269514a6df41349b79515104d515e412945706a2475a9b7ca51104a33f49b78fcb088210fc22188111cc6109c2128de3102a4134a7791b928324314af188129cc720544128d31209a46e4a0c8f4f10253f2e40a904d23725454a7788251a6233f458a8f2d10123f2c8c18d071cc607dca26880f066e30248ec9247143e20946988809084a31dc63493bf15360c9ca2b8de3200e5164a60881315ba432c31f95d928de4eac2c68cab24fa4d44a1b89792895530641284731b52530475a536f902a20946988cfd209a32a479694ef2372347c4098f4f08e6117422a936e9a3f506431f95011022495c7f790c899fb33f441252f9a5f2202a67eccfd102a41349f4880f29863cb441194ef2a2a46e4413901d1e7e0d3468f881d281a41648c7949f07da202caa795532aad530e40a94c323713fd65048a071e2a3fd27a3c8250b0a20547a388070bba18fc80a8cd5104532a64008d30a6a741ac9a95423a846203a986d30d195232f44088d331002209caad90f9102618fc8dc85dd14a241ac55a9205162a31dc841880718d247d4a9688231812354c40792bd1bd6330c65f8cbb198250142ed85e11cda4f2c8088a1f07ae16c4811d1831daa408a808cb671536444c56e8f712212204c9ab91f91dea4044abb8aad1ede4464a2e91eb1422418c8398a47265a2aa478991072b4255e471b8b612482203c74b8aa5227644d4ac68b5d2472494c89b8cf11c36163485b942312f242b2aadccbd102234cc9868ca91002201c6a990cb1b52204a865d1d9102220946a9880f0bce18fc8658ef9237232acad6955a9b5320944118425084e4764413880f1e5e11cc9aa8da929be46e431f8eaf087e110475e9021262e471a757c82708e6208c212842723b2203c75790a3253e347c0dd9509103a40849648de31e3a4dba65ecd33261a20944008827100e208c6a9880f198632f465d8cc1212e110cacd8f4f04d211cca3d91d9084a4d54a8095932bb636a474492ceab374c344008827100e208c2218cbd198232ec66190971aa6203c95e881b1026566c4058d191f163e0cab594052aea48b465b8e3303463312acdc81326ae2b74acd930d1952201c4118cbd198232ec6619097240a209458a880118ee34cc634952d104e30246a98a9b101e32fc0228f3512f249549238e6d248a109c212921f1c6a028c7c9919922f239349a7922d0b1a29446629351200a436290fd30d104a201c41184251002209c2218d33198632f465d8cc1243e11747318f8d1b0e05ac7bb4f8da61a200441388071046110c82694ef237218fc7c690c90342379a731ce63104d4916acd807b008a4c344008827100e208c2218d33104a48748c190e3248a0f0c1978feb1bc60034718916f07da5404a0d82c129de106a92ac8131e6a0114699930d1952201c411959b1002209c2218cbd198232ec6619097104a354c4078cbf23b23e7490e918321c63fac1e5832f01e2378c92a800d0292388ca29944f239e495c7a4922d2a02506c7c194ef2132106a79ad59b00f601149868807104620044138443197a330465d8cc3212e354c40792bd103649f437d84df0a9a3cd4ad58ff31e7e1d2c76b937523b255d47ce921d230647c48b194491fd60f0caa784bd22d94dd6407919922f24dd49c591b91b6216d48b34f35a57a206c98684df0df6354c407927d008a566c65e8cc11976330c84b8801104e37ac79a94ad248e46648bc92e1245a18ac95a8cc52372327c2ed85b523563534a2454ad808a34cc98688071046566c4008827088632f46608cbb1986425c4128d53101e32fc8ec8f9d243a460c8718feb07960f0c19794ad1bc60034a2791cf28c63d24916941b08363e0c84c559ba61a32a44008827100e208c2218d53101e34cc95e881b103a414c357959b24321d74a47916b24fa137c2a68fab1b5a5394331957522c5523e6a9880f20a6527c4058801104e201c4118443104a3d3c239947b23b2109494f83f5210e523a8b5c979261a32a44038823103a566c1978327200e414c95e881b0d5e48643ae8d331aa6203ca4f880b22d601146618cbf198232ec7368b951002209c22190ef197a425c902882518ee31a4a968c09153637ac4098add1d7603c492a814b24023d8c9a693cb0c82176c8dc534d9f6e287c40d916b162a4d34a9591b92ae618fc55b534d9f6e287c82685dd0836105c52883ed24ae45c4a254ebb903645ac35788271c6a028c7f58ebb1f564d342388d7729623abc79c85db1fca484c94d8d8d0cc645a2acdd2bd103634cc9868ca9100e208c6a9880f20a6527c405916b008a330c65f8cc1197639b44008827088643bc65e9097240a209458a8c7718d254b46048a9b1bd6438c94f93572b3646e42ee85db20e23e8452893cb15ba25e4075910d1c6a28e47d58631275555ce5b391f71dea404450893571c4249045148a472ae64cb455791131ede448c8848aa91e26447ca2e91eb1d2e2a9489d91212b4255e471b90ab226a4c4cac68f6d16ba4f42980c813101e20442f39301285e3b8a7d0c80f24fa3eac40d84df0bc2176c4118fa1283e1aa4995900b20d23f6a805cfab1036459c8b1900b0cc64a6a995c81b283e493499584df101e47648048fa6a0e341c487c50098b6a402480591669eef003c7bb4ca9a61a20944008827100e208c19b8ca92372)) (q (ReplayFast.packedGroup 6 0x40549f4880f1e8e3c7c400915d104e208c22193c89e8f20949f4880f295249347a388129e3f20548cb88251e3e3f1c4038822a32f2094a8a8815202a34c48ae8822aa2b2094a8a934b12f23c7c6ca8d991dfe37fc6c888151f964fa44078a9b232e527c40593c31026486c94d8e552706209c73088231a62110caec93c9237a195431f92b502de51ba730ce3527d2203c6ca8d991dfe527c4058f29100e206c730805124323fb67f680e6a787205403d8fcb291e34c475492831046178c0ec8f2902fa206c17093c2a32f20549f4880f1e3e54546ca8d991dfe465ca4f880aa32f20547e38823100e465c409922f0bc63cb2917c07b1f964564171906d2506457a8cbc8151f8e208c403835327d2203c7e58d911b2a36648cb922f22b241a4a4c929b1caa1a7c71a8fcb05c6106c40a807b261a4a0c801882728d20ffc84394852762206c8d491db1ad146a6171807b027a05149ca91a9037a0a1c9d44d6981ce1be46b4522f9f8e208c40a880529413f1e40a93e9101e3f2c6ca8d991bfe36446988fc710163cf4a12881329324a6c72a869f1c6a3e449178ee7009e206caa588050ffe178c86e878b104e46e42e0858d211248346ba554ba2b241a43a88d68a84b01ec69894cb1b8e1094a12954b249d3f1e9f4880f1b2a366477f949eaa2b54544078d53102954566ca8d991dfe49f49fb8813102a3d1ea478f3a9e3f3c7c7a3951510262054a478f3aaa2b49f46ca8d991dfe4fda7a3cf472a2a209478f8fc71b2236546cc91291026465c40592a9102a571cadd901320954f2640a8823279246e266dd4691bde20a2809c823104e20546988fcb2026465c40584431bfe3fbc66d83372822406c7e69335245a179cae38fa5112a351c66f93db2ae1336e40a882323724f269e495ad21c54aa67e5912910263d1ca8a8f1f104a3f1c7b551bd9046209c40a8d31162a202c409924d15ba36646c895232afe37fc6ca8c09101256ec0ef91bd2076109495451bd9026209c41193d51a3e46f27b5c823104e205469891971016110c4048f6b2a0240dc9f2817d19b6497aa08c8231b2236546cc90892ac64ad49f29410a25354544118825102a523c69852ef90462054698948f9012523aa8acf1f1b2a366477f9515293e202aa8acf1f2a2a36546cc8eff1f8e4bbc40a8caf1e8e44a441252efa7da4bbaa8ac81b00a2205440d95151e8e3f1c78f93ed1fdb3f2c4138d951b323bfca4f930d1b2232bc9d083f507fa0fb484383ff1fda429c40995bb03be469c7ef50a7a14e51449f29395242a4b0a7f6cfcb1c6a3fb290bd3a107ea0fb484391db243236549f68fed242e1d6c71a94f2aa2b3c7c6ca8d991dfe37fc40a95151e524fb440d949f1e7640ac40554f3a9e638bc8674fed9fda4f82815c051205640347905515904a20547a395151f8e3c7c894c8271f9636546cc8eff27da34c4894949f101640dc9c88813276649ec9c75391a06e209c6c88d951b323dacadd93e502fa336c84393912785545640a880529413d1e7a38814a7ef36446ca93f6a32f36546cc8eff249a465a7a3cf47104a1ffc6988caf10453d1e7e388251e3e36546cc8eff1e8e527c4058da310263f2c81b8fcb2766206c40a95152b6e34c48dd94c9104556de3fe95b710453eaea4f880b1f5645fc7178815261a476c7e59037240e06d40e0906d05e20b749ca90972bd1368e6ca8d991dfe527c4058dff1b2249343f493f7282256ec71a927d102a476c98686452a2a3f2c6d1904b27ca208c66d8d4926da57348d982dd263e07240dc9394a32f3fc468c91969e8f30244128f471536444c8238b95246a55fc8fc8ef51b323644a918815162a56d44008ab724363cec4098adf12f24b1c7b8934b1c5a44247108aad1d064a3c7b78e1f148e547cac04f47a7d2205278fc825101e4fa440a4dbf901e526c91295d29f8f3f1c6df88149f8f42946ca8d991dfe45faa7dca1f25094a3e5138a29143e4a3c92050479b2a366477f8a51214a20548bf8dbf8bba36546cc8eff249a36fc4099047291e3aa296bd24d1b22365496b8825102653ec2ee93e91f8e3c7ca8a88269f8f3f1c916952f0b0a466aa7dc5dd29f646e2823d0a50f3a1acc82354cf904a20542ee93e9101e3aa48dc95150c7e209c40894cf1e8e47648cd901d214a20747c293ed2bb13d1e9f4880f0bba46e47a38ea8a03b533c40a85dd27d2203c8dc863f10223aa4a8a882723b2466c315917f1e7e4074a6193ed2bb1533e40a93e90b0a203aa21d4432109363e6c88d8f101e3d0c8cc54c7953a531c54d4e9f944e291a6dacdb51fe548469088e9ea95349f47d551dba3b60cdc19994a92956206aa54d1d9071a3cc281cc8270836207403d923b210e077c81c8ce529513b1e8368ec6a3b70cdc411878d0666206a8a2c80f0b0a45e48a291daa3d7553ca42511da23a47aca678b5ea63b4c749a588109cab1a74a085383a14a5042a84c4732a123d2267ec0511fd6039a7e5d36f104641347964ed9a7d23b64407536fa09a4dbca8a8826a6df4dbc41288151f9651348268d312186204c4078f4723713f2e412904d084a3f2c4089515104e33f4409847304d24e0c9678f4899fb3f2c408881526de51344078825084e33f482685852ac6452cae38e549f97209440a8fcb104e3bbc23994ec9ddf20549b78825289a203c8ec81d50b0a) (ReplayFast.packedGroup 6 0x4d2c87c8fa722f225e47a191f728563bd47459577155a4cdc2f1952d1fee09a4136881315ba4d5c77c911b1c422adc8848e83251e3dbc8f48a47265a329488c8aa92b3251747898aa516be441c89d8b772b4244d471b8b5b2b1a53745ab8b8f16de2e2c1ca8ea1242251a47ac8e091cda3c548b8912e9fef0cdc9f688272b2a205499b85e3289a42248ec919b08864dbc7e6901b20d24aec8a28f8b1016203c986936b28d234d492b954f1fee37bca2293949a6b209c69a8f0d070e3d6299bc827102a51349f6908923b2466c40783372b2a406c83484431f9a571c2e2933724cd451640785dd0b0a571c2e2919b0c32499e933950110494aee9f68827102a42248ec944d066e3e2c405880f203641a495d85dd228a1614a5c52bba6de4fb4413881521124764a2683371f16202c95d880f08863f349b58d59104a39bca8084272296553caf48ebf2756576440952bb85e201c495d4d59904e09b413793ed102a42248ec944d066e3e2c405930d26de406c6ac9469105238fc81b55538b3e166441553eda7da20946988814abcf11ccaf390372aa606ec92f4d5b9e92356a787cf0f1045523e9a5908d10213bfe9f692f1902a1774754543daa663d0ca1e92f0a1f3209487c8eff1a62205277fceff291e371c41290f9209a528440a881d05c23f2c7e88d911026429420b4d919fa23f2c6c88d951b32493480195391f66209c40593a100a24b12826c81b291e205441190f91b8e3bfc40e8f2d0df241349ff957f1026178c8ac905d104e49ec3c68fd4a2b345641719370aaff3bfc40e948f1b8e20549ff882322ba3cb4826881b0df23f4458a882527d22a6c528957f23f23bd487c8f3b269625e47108e831c3e55dc5569113251e291c7b38aa9224a448c8848b97249a400c31f8fb3104e420c55b880b1e26544c88f8e112b424474a918d59104a3bfc40e83530c7e405487c8dc71bfe456417190691f863a8c8a59038aa47206c41186f91fa22d9c9f48d991b22548c604903d26e631246db8f5d17021e34a5591a50f6a49ec9048add2a6d43e687c8814a7ff38bc03d93ff1b6943e6404881527da208c7e8948f1b2236546cc944d10023f2c41390f912f245fa87cd27d2a72204c87c91d91b7d45fe9a58dc722fe4fb4634882318ee200484191f5104e3f2c41293bf1fa230246248fb7242a4ba4412917f27da208c4008827088637fc7f78eff103a523c7e5939f103651347e8903b083e41bc6839439084a56b43ae8f391b7236ecaed94c120fd4ba64128b15289a2a6c6e38a512afe47e477a8e211d06387cabb8aad22264a3c5238f671552449489191091dfe20745cb8d991b22548c1eb83c307964ba450f8ca510262b74acc924d22322a947d9945d224e447488395a1282e495c9e990b52b1a53ec89a5417a2e25494a254fb7a89a2a6c58a8a511b323644a91957f1f6e41b420d9417082e287c7a492e922e2204c56e944b249a3ecca92517fa2fe200440a517fa2fe201c40a517f9dfe2074411882708860b8c4128353291e37fc7e58f2f274a204c9268fd10ea61d449fb917f1fde38d493e8e2f1f223b9c8494dc79b8e20542ee95c7299d41766c88d991fa241728bec425203d371e40a85dd1b8e3cb44114db59b6a45f26e3c8131f96523c77f881d102a17744128dc71fa2355a6e3cd311b8e50926abcd31289a4d147a791d91aad50969cf881b22b250947159069213e202aa47c80f104a4fa440a4eff904a20546ca8d991dfe4fa44078fcb291e49349fb921b295238d4977880929414bbe41392ef1b2a366477f93e9101e527c4059383232e4efc79488071036014490b8feca77f208c6348c77277e34c2a47c8151026523c6988823195e20546ca8d991dfe4bbc9c193e9101e3f2c409948f24de45fc7179235162a2b7c54d8a51258e38b4556957f23f23bd479d934b12f238847418e1f251e291ca8f8aa9224a4464a2e8a412b322a9489391072b4255e45c68d3110463ca45b4881b18ce46ec80a949f1016579c60491971b22548c62492071f8a471491293e51a5649cc50f94fb1fea4a4c5ad9135248239cc5b9958d241e2e245ab919b1d422dbc7498d291c1251c470a90a9220a478ca8493a0a4df36546cc8eff27d2203ca4f880b1a62208c794881b00a2579c6dd875924de48543599219214a10748328fad1a960a04af250a5878a0f3497453839b2236546cc88152706204ca479282a5df20544128d951b323bfc97790a527d2203c96b917ea5df209440a93e9101e4bbc7e58dc110464e9440d94a7102a370441192ef18d2465c63b952d27d2203c7e5903723b635246d188129b834bbc40a8fcb232e36546cc8d911b82202c7d587fd18ee209ca968c6708864f74add929ea7bb07640be816b27ba3e2294fd3e9101e204c94f90c29b834fa44078d951b323bfca4f4faba5de20547d588131a62465c8018c6718ee54b27d5d2ef102a4fa44078fcb206e4ecc40d8f3b1b2a366477f8dff1f5637046dd8e6b2752476c7e953a9902a46ec0dd81b503823f2c9868863272a51a416e8827082e41b420d93a91d66457c2018cf919f634dc69c8e2f20a245f476a8e35246e46447ab8de29cd734c49f4880f1cd63ccc3c694aaa5df2054657881527d2203c7e588231a6222543ff91b9202a4bbc7b58812a937526c6a9880ea32f465c4129515102a))) (q (q (ReplayFast.packedGroup 6 0x4e8441293e9101e527469888232006209c7e58ea908360ff41ff8417247e46ec7518b152686531c8899491156e49ec56e8f7122123bfc528935723f23bd479d897910224d2c7108e831c3e55dc9478a47265a2abc7b7911928ba44745548f13220e5684abc8e371ade31dca968643202a54c49f592f50f6e47649868f79092e126c5fd906d1a323e0c7f890190c524e2c7888b971ff228e43738d39234a41046d78b4f2a86302487e93950e9a05140de945f1c4e33740ef5543956e3c4c88395a123f23bd4408934b1c423a0c9478a412b322a9489d91352b1a37d45c78b5b2a863a3c1518b68a0db4e844128d3110464fa47e5949d1d52106c8018827268647647bc849b17f6125c1fe83ff07da105c836923f23763a8c93d8add1e765244408934b1ade31dca9690151dfe29449ab8b15298e25e4986880b210e521465c93951812379c6979417203e287a6f3cfcb1bce384c91d8f2910354e569ca90fc997306f465c8de7050e0b3a754c8251a62208c9a193e9101e5274801882724f6524440890f91d523f2ca988eff25ea1edc9fa91d9242a0b8c170881b0df246943aa87571e7e36ac7bc90bf1e863f9c7f9523fa93a20949f48d311046203c8dd8ea32686400c413927b2922204487c91d9247e3aa47e595311dfe4bd43db93f52432476c8d2935319fe0d5c1968d051e423de47f38ff9242a1d5c6d590bf1e863fce9c58ff31f0642148da85b31ace474a751c80f1c5e01ec40594439a32162ca215353904a4fa440791db293a34c44118fcb2a6248648d293432922204487c87b723b24d4c75195cb0eb53a8e6d5873f1f3d4d4e9a993a1293a2094698882327d2203c7e58ea3082e34e48ed953124324694a48881121f24d0c3db87550eae3c1c6d58e2f1e864a72751d34323b24e84a4e88251a62208c9f4880f1f9654c490c91bb202a400c751950126a634ac50f91db0f6e209ca1b8c09234a49ec56e9491102243e46b78c772a5a190c9f592f527ea2c54a638f3b12f248548ef82e10eae3cfc6d58f79217e3d0c7f3938b26b2370c8da4d2b9a564f64a6893092abe51d490a92f8a6a74e844128d3110464fa4407949d237640548018fcb2a62486475195012546476c6048b152686209c93d8add29222adc77f8a5126ae47e477a8f3b12f220449a58e211d06387cabb928f148e4cb45578f6f22325174a638aa91e26441cad0957922263dc4884911d0f6e4fd46b78c7726a24d4c52092412b322a9489d91352b1a2d748ba91371c3642dc8858a1f27c64f6480f549da93a203c9f488249c270f34709549da93a208c8ae8fcb1b12527441193a1104a4d0c40e91d925324a048d292f10c92204487c91d72a5e3b64405943d07223b1a978d3430f6e209c93d88130c7e204487c905325e14a667e5949d10464d0c3db9299143e20749d08f2920a6206c5b4949f10163774413927b102618fc40890f927e24bc63738f9e9bbb4d0c9fa91d91bba4d449788a51162a3124a638f3b12f21924322936710222adc4098adf2696483c8fb90371d7a3bd4af04d899b123f2ca4e882326861f4c41293a123b23cb493d91d72142209c8ae87ef0eb6208c9a1927b104e209476c880b206e4ecca64881a9e5b204c796864523753cb6a4e882326861f4c796881121f2204c9f8882527423f2c76a87b7103a209c7b99469202a54046fe53f19f96527441193430f6e207482993f11f3d37f64138813102243e47e5934323b23cec98691db1ea2414ca4f8f9f101637f46d58feb0ec24854357841720da106c40d83cd2a9e0ffc67e9567272a01ac8ee52f58bc23aa27b9d49d22ba208a796d49d10464d0c3e2882724f6204c31f91baa93b34c44125299a53234c44125299903a07dc41293e9101e4a64a4e91bb0c92204487c88231e5a3dcc2de943ca533208c9a1882527d2203c3db881d23764e84413927b102618fc40890f920a63cb47cf85bd0b761b9c96d91a525324bd29d0c5e31d514d0e41293432742209c324881121f24fa44078d31250632aca99904f1e854a0e41293e922f24ad49418fcb1f16541c0ec53a1a742466441293e9101e3f2c9a18d3110463e2caa694a11016206c99786f30dce5144409863f296e204487c8f42a8a34fa440792f11f9611cca2881d926aa485471790d0a74320949f48fcb1a623e2caa694a11016206c84393a0a33320949f4880f1f964d0c80a8d3123324ad48cd8f8b2a9a52846d2922d1016206c9b092952a9d466641292f11f9634c4aa694a11b4a206c40982e928a136969a1863f102243e441293e9101e34c44119281265e36947a1919926f6366c7885343904a34c48ae8822a7e34fc496d54d1879e105a91cd52d1c1a48e4a688bfb2686129c172841a9e1f4fb4787501f902207dc986901f1bce4994a868ce501825114a4a51259d1655dc5568f6f224a2adc554906b1ece284474f500ba0162072942d1f91dea45c4a9290632509565619b93ed104e110c844901b2b2a4dac40a936f1f9a4764834930d289a3e2c40592bb027a05148a293cd256a367466d84110bc63ad48dc95b31049336e413844319b634d491594449b3b51347c5880b261a209c6ce95c704da225466d53cd904e110c19b93ed2b2a20549b78fcd2112476480d9069289a4aec8a28a51028a04f454d911318d231dc40793cd16ce206c7c58a1f162a) (ReplayFast.packedGroup 6 0x3bd48408a1f1d16432c9a58e211d064a3c523932d15521774528880710462004413844320a63f2c81d83cb194a56645529127220e568483490e32432449488c945d2036206c6348c77210647d49df8c090bb6178440790631e2a16cca698f4924be35b46b5841b1c0a485491e9326a197420450f8d311f1e202c6968ffd1026201c4118811156a432c8ce8f13079646c28ced01b1a623e3c4058ffd17fa3e7c3a38745233946c669888951f1e202c6968ffd1026432c8408a1f2036206c4008827100e3f2c20f8e95230646c4251921917f6467483150819a6222544128f8f101634b47fe88131002209c40388231aa6203c7e583d70b624204837917d2196408a8bed17d1e1d3e7e80d8d311f1e202c7fe88131002209c403882320a6176c2f08d53101e2fec5fe93cb0e8e1cac39987451f3e3d0c86091791022367c22195751ab9418e6988b15112a20947c7880b1a5a3ff456e8d531536204c9ab91f91dea17745289125223251748898e8b2aee2ab488d9109223a406c5b3881b100e31a463b8801210647d44138823277e30242ed85e1101e3c54831945921f2204455a90cb20d643046558f131c020f2c0be8f4b24920a2c40e8b95211a3a14722943f2b3d3c4e6988b15112a20947c7880b1a5a3ff456e8d531536204c9ab91f91dea3a2c8358a11144e291c9968aa91e26441cad08f150bba2944892911928ba444cabb8aad2236442488e880718d231dc400908323ea209c41193bf1812176c2f08c491f96497c7a490b51e6e106c5209599154a44ec89a958d21ea3a141628b94a1f334c44008827100e208c41290f90886575c90e90e323060cbc1e592571bc63d2423790e12949575e80d881b1a6234b44008827100e208c44a882520a6354c4078fcb23b2109c21295d71eb2436c92f8f49195648547da846f294651543ae50639e2a34c444a88251f1e202c6968ffd10264d5c56e8801104e201c41193bf18122c542ee8a511aa62a6c7e590632696110ca258a39146e42d49ea8ce924bd418e6988895104a3e3c4058d2d1ffa204c9ab91f91dea3a2c8318e83144e291c6a98a9b0bba2944abb8aad20362d9c4038c6918ee200484191f5104e4efc6049053162a19544078811156a432c83590c11df240449208cab1e364c74a478f451b7a3cc45c08357172a42c278acd31162a20947c7880b1a5a3ff456e8d531536204c9ab91f91dea17745289125223251748898e8b2aee2ab488d9109223a201c9df8c091e2a45c4a929285282e565c83191352696441c920958d156a568488595791e99406e6988f8f101634b47fe88131002209c403882307aa0ce480d90cb236134b66988895104a3e3c40585dd1aa6203c7e58d2d104e356c9d295952bce204440985e723b61d4c3a8919d2ac63d44a2b51db9a622c5444a85dd104a3e3c4058d2d104e3f2c6ad95e715ba565455a8d53153629448ed8e7d1dea20449669577155a3dbc88c945d20d62844409935720c641cc523932d15523c4c88395a12af249047798a1f1d2e2a9489d91352b1a37d45c791131ee2442488e8e3718ee4fb4634952d274a2d9c40d87530ea24674a118979215a42dc70d91371c1a2e2c75092111c124f3ca1f90b522e2567c700925ea33b204c6988d53101e20442f386550b1a160c2d585b30b6a4674a33916722c637546f48de1217e367c6c74ef39a6222542ee88251f1e202c69688271f96356caf388131aa6203caca88110bce4fb477985b72ac5356e6988807104534b64008d30a3b734c48ed8801104d476e69891db100e208a8edcf8f2a4a34c444a8fcb23b634b46ad881d1f1e51648ed8d31112a3f2c412906f27f60fb420d82f108de177440595e7274a51a432a8d53211247642139031294612cc92e9300a11334c47e58895104a0fb420d846f1aa64e942ee8f8f1016579c40993ed0caa3cdc844837f102237448c553fb904a11542208f371ea24fea8edd3ed1f1e5494a2c8d31112a476c412880b1f96497c92b842502fa46147a88f4b088233d2829cf8f101634c48298ffd1025414e6989053100e208a829cd31112a414c79f8f8f10163f2c7c18ca9104e421c20f841b07860b8c8658f372a9e4882843cca9104e3e3c4059053210e4882654cca910493e0e4128ca9104a3e0c7c7880b20a6209c66b908724433e3c405807b1f9617740ec4cd7904e34c444a8f8f101617747e5841f0786335c237922123d53e0e7c7880b20a601ec69888950bba3f2c4088f831046200441388251a32107c1e18cd708e211bc79e954f24ae077c67294f499af34c444a8fcb08360b6417283c3104e110c7c7880b0bba4c3466b8e3f1bde553c15d91ca9a33414c7e58f8f101601ec2ee908703b13e0e4038d30a0a7414c40e4f8f9a623e3c40d84d91aa6203c7c1922d100e208c7c591d90b1634642ed85e110023d3c4138825102650142f88811196e43e42218fb52aea460cab685c3079620747ce8fef198a4c5494487bb1b9e372ca0d938b23263cfc7d94f8f9a6222546a9880f100e208c7e58f8f103a414ca4f4d31904a34c4411934327d2203c8dd881324f6209c3db949d23b23f2ca9894cb23ae428475992db102243e4a1e8de529aa431c6be91aca3772094698882326864fa440787b7293a3f2ca9891bb2922204487c900320da4e84a2150039e7e0d4c96d8f9ea743)) (q (ReplayFast.packedGroup 5 0x56548719183065e0f2c68f922921c25032acacd312b2a201c41190c5102220244128f8f237240544008827088654047e58d5323b210947c5925f101655440b5944503be4d1472554459f1e34c441291b9202a3f2c8628811100e208c21288091002209c221950124be5544a2290c91aa647647c5880b254601ac03890969e9f43144088f8f1a6220948dc901510122004413880710463f2c4098f4f08e610949679138a18b56547c78d31104a46e480a88091002209c40388231f9618fc86288131e9e3cbc21291391e7e355c9ef55959f1e34c46a988071012200441191b92b2a204431f88131b523d3a7c7cd311aa6203c2f085db1f1e202c7fe88132036206c9df897924fa1bec26f854d1a5a16d495a8bfd27961d1c6b091669a5b4efc4bc8d2d2036206c37d8d311aa6203c93e84df0a9a217c7c7880b1ffa204c82991ad2962526c6b293f71b2e42044008827100e208c2f08fcb1f4e508cae99085102248b42218cc5207655d41e585c3262a372caa952b59a62406c40d93bf12f2137c37d8d53101e49f44128f8f10163ff440988071046176c2f08fcb256a16d49ab84250796492474a900aa6af34c46a98a9b0bba294444a9081143e20947c7880b1a5a3ff4409935723f23bd4407858d20a64efc4bc949b1c5e3f2c95a81df2a6a3d9c55485ab1412284451385b5162a2b74892911928ba444c7459577155a446c884911d20362d9c93e91ad2962176c40d85e11aca426c5af8b771c6e137c37d880718d231dc400908323ea209c4118c0926a22904acc8aa5224e441cad093632b1a44d4942913b1e924db455b8ab5242a335c80553bf9a622c5444a88251f1e202c6968ffd15ba354c54d881326ae47e477a85dd14a2420450f9125223251748898e8b2aee2ab488d9109223a406c5b3881b100e31a463b8801210647d44138823277e30242ed85e1101e432c9a58e211d064a3c523932d155241a42128ca52b322a9489391072b4255e471b930d20c61634a6993511ada35aca7d946ca61b34c458a8895104a3e3c4058d2d1ffa2b746a98a9b10264d5c8fc8ef50bba29448408a1f224a4464a2e8e8b21964d2c7108e83251e291c9968aa9100e208c8348425194a56645529127220e5684abc842723b2444cabb8aad2236442488e901b16ce206c400882718d2302463b85db0bc2203c7e5930d17f62ff486a93cb1f3e4d3ca1b837d0e7a1d146b5858d28b232ac6c78d9321364d447b295452bb220745cb8b5b226644b489b826d16e648e2834cd5320a6203c7e5906917f62ff47cf8733244a433a834cd31162a22544128f8f101634b47fe8add1aa62a6c409935723f2) (ReplayFast.packedGroup 0 0x8151e9e34c440388231002209c862881108863e3c41291b9202a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000200000000110002010000000100021000000000011100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000200000000110002010000000100021000000000011100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000200000000110002010000000100021000000000011100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 64, 108, 113, 128, 160, 169, 184, 188, 225, 252] 0x1000000200000000110002010000000100021000000000011100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j1.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 54 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 53) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 53 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j11.mp hpred)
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
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j2.mp hpred)

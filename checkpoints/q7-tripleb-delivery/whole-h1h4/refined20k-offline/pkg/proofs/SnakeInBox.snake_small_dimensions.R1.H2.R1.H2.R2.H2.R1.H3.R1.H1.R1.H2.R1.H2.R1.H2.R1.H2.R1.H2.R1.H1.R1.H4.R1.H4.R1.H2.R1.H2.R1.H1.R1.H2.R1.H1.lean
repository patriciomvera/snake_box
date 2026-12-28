import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xb0d5a2b2)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe615429843) (leaf 0x12a8a4)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14622c41803) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd0d9a244)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x7a0ec1682b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0xd619431843) (leaf 0x107607262)) (leaf 0x1ea3646a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de3a4738e3)) (.fork (leaf 0xea1cc32835) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x11e80c)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x5d03a)) (.fork (leaf 0x1be27c4781f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfbdf025c)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19e2bc4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1be33c4f88f)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x111e1c436)) (leaf 0x1c23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 3 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61cc31853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xb8d6a236)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x2023fc7d8ef)) (.fork (leaf 0x17627c4d893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xf3de0258)) (leaf 0x1a233c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x19623c45883) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xd8daa248)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xea1942a845)) (.fork (leaf 0x1d22c454889) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x10d613266)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x106a0b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x12222408809)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x101dfc260)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xe5dc4250)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11762744c)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 127 [128, 125, 119] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 11 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 29 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023846c8d1)) (.fork (leaf 0x1e61dc3a873) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0xb4d62234)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1b22644b889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x12b8a6)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1de39c6786f)) (.fork (leaf 0x15226444809) (leaf 0x13d673282))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xd4da2246)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xea1cc1a833)) (.fork (leaf 0x15229c52889) (leaf 0x15587a))) (.fork (.fork (leaf 0xd219431845) (leaf 0x10a60d418)) (leaf 0x1be3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e03c04007806) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432835) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11f80e)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2402803004003004)) (.fork (leaf 0x1822844f899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xfedf63ea)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x16228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xe2dbe37a)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x17e2dc578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x114e2226a)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 10 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 3, 15, 23, 39, 71] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(prev h 14 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1da39462865)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13c848))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xbdd742e6)) (leaf 0x1722dc4b837))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023f460881)) (.fork (leaf 0x17e2844f897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf7de825a)) (leaf 0x1be33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1f63cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xba14426845) (leaf 0xdc5b1360)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x20238440861)) (.fork (leaf 0x1762b45588b) (leaf 0x2b7))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10fe18268)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1021fc3785f) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x103145) (leaf 0x121892)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x103e003fe)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x16e2644b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129822)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1b235c6a8d3)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x11b62f26e)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe37c6789f)) (.fork (leaf 0x10616f) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xb2d5e2ba)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x1fa3ec798db)) (.fork (leaf 0x110197) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xee5d5254)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23bc678af)) (.fork (leaf 0x18628c41803) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd2d9e33a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1622b41882d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b414)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xf21d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x7506a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xfcdf23e2)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x12781e)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x17e2ec4f89b)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x113e2026a)) (leaf 0x1ba36c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(bitC h 54 0 2 (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 17 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(filled h 52 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1e639c718a3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x17a1f41e835) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xf5de4258)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc59873)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xdb5af24a)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xde1ac2784b)) (.fork (leaf 0x1762bc568ab) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10e615266)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021f43a86d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0xcad8e240)) (leaf 0x1f62fc5e8bb))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x102dfe3fa)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ea3545a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc214426849) (leaf 0xe6dc638a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x13783e)) (leaf 0x10f1dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 62, 94] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 30 0 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e639c728e3)) (.fork (leaf 0xee1cc31853) (leaf 0x125643274))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xb6d66234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1722844c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf1ddc256)) (leaf 0x1de344678cb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023c4778d1)) (.fork (leaf 0x13623445883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xb613425843) (leaf 0x124818)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x7a0d419825) (leaf 0x1722dc1c837)) (.fork (leaf 0x1622a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1338b6)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ea1d432835) (leaf 0x133e604be))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xc758723e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0x11620c05803)) (.fork (leaf 0x14227c48821) (leaf 0x14f86e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xffdf83ee)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x12e25449883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0xe45c124e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x17a2ec568ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x13683c)) (leaf 0x1f636c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [104, 101, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 18] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xfa1d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xbfd782ee)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x87)) (.fork (leaf 0x1be27c4d88f) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x12e82c)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1e638c59873)) (.fork (leaf 0x15e27c4788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12689c)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x2023e440879)) (.fork (leaf 0x1622b45288d) (leaf 0x2bf))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x110e1a432)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1e23a4728a9)) (.fork (leaf 0x20220438861) (leaf 0x1408d0))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0xced96242)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x14227c1081f)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x152874))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x105e04262)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1478de))) (.fork (.fork (leaf 0xb615429843) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1f63cc6d8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1388c0)) (leaf 0x1fe37c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xb1d5c2b6)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xed5d3254)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23bc738cf)) (.fork (leaf 0x14624c41803) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xa212422809) (leaf 0xd1d9c244)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x108e0a264)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de3a4738c7)) (.fork (leaf 0xea1cc2a835) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xc2d7e23c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x6a054)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xe05b9370)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x1be35c4f897)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1358ba)) (leaf 0x1f23646a899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 9 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 13 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1e639471863)) (.fork (leaf 0x1e61cc29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xb9d6c236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x17627c4d88b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xf4de2258)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63d479873)) (.fork (leaf 0x19626c45883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xd9dac248)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xda1ac2684b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10de14266)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a4738e5)) (.fork (leaf 0x102a03) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xc9d8c240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1025fd3f8)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xe65c5388)) (leaf 0x1111c5))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1f63cc5d8b3)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11862926c)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 113 [114, 121, 49] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 15 4 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x202384688a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xb5d64234)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722644a889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1922a444809) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xd5da4246)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xea19431845) (leaf 0x10ae0e41a)) (leaf 0x1ee3646b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xea1942a835) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc658523e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822844f891) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xff5f73ec)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b514))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe35bf37c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x11562326a)) (leaf 0x1f636c6985b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 10 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 14 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(inc h 28 7 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xf21d439855) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11d88a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf8dea25a)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1f63cc59873)) (.fork (leaf 0x19e27c4888f) (leaf 0x144681286))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xdcdb2362)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bb))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x110619430)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1d239c54869)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x10c145) (leaf 0xcdd94242)) (leaf 0x1f62f45d83b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x10aa13) (leaf 0x1318b2)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x16e27c4c897) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x1be36c6b8d3)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11c63126e)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 20 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023846e8d1)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12263d272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11a804)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1422644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xeedd63aa)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15224444809) (leaf 0x141852))) (.fork (.fork (leaf 0xd214424809) (leaf 0x123896)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x720dc1a833)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1de39c718c7)) (.fork (leaf 0xf21d42a835) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xc4581300)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x2102202402803004)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xfe5f525e)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1f23d4798d5)) (.fork (leaf 0x16224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0xe25bd24e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1da394568a5)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x11462126a)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1d239452865)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x2782f03e04007a0e81601c) (leaf 0xbcd722e2)) (leaf 0x17a2d452895))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023fc70881)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12d8aa)) (leaf 0x19e31c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ee3cc69873)) (.fork (leaf 0x13e2444788b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xdbdb035e)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xba16c2a853)) (.fork (leaf 0x15e2b45582b) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x134838)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xcbd9031e)) (leaf 0x17a2ec5989b))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1035ff3fc)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xe75c738c)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1ee39c6b8c7)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x11a62d26e)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 22, 14, 62, 94] (by decide)),(prev h 3 5 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce394718a3)) (.fork (leaf 0x1e61dc39853) (leaf 0x125e44274))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xb7d68236)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x2023f46e8bd)) (.fork (leaf 0x1b22e44c889) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12c828)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023c4748d1)) (.fork (leaf 0x13623c45883) (leaf 0x142854))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xba15426845)) (.fork (leaf 0x1d22a452889) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x10ce12266)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x14620c11803)) (.fork (leaf 0x1c22844f821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x130830)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x16625c49883) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x128820)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1722dc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x116e2626c)) (leaf 0x1f636c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 26 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfa1d439835) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xc0d7a2f2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x4f01e)) (.fork (leaf 0x13e25c4781f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xfb5ef25c)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19e2bc4788b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xdf5b724c)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x2023fc4087f)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11161b434)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1d239454869)) (.fork (leaf 0x20220430841) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x101147) (leaf 0x122814)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xea1941a825)) (.fork (leaf 0x15e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x106605262)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae27c4b893) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xb615429813) (leaf 0xeb5cf252)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1ea3cc728e3)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x11e635270)) (leaf 0x1fe37c6d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(pinD h 9 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 16 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 31 4 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1be35c6785f)) (.fork (leaf 0x1de1bc3584f) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xb155b2b4)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b817) (leaf 0x148860))) (.fork (.fork (leaf 0xe615429813) (leaf 0xecdd2254)) (leaf 0x1b232463889)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1da3945686d)) (.fork (leaf 0x18622c41803) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd159b244)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xda1ac1682b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1328b4)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x11e88c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x6604c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfbdf03de)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe05b924c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1de33c5788f)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13583a)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 0 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 9 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1e6394718a3)) (.fork (leaf 0x1e61cc31833) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xb956b236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1b627c4d893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf45e1258)) (leaf 0x1de33c658c7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1f63d4798d3)) (.fork (leaf 0x15626c45883) (leaf 0x14167b284))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xd95ab248)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xa213c2684b)) (.fork (leaf 0x1d22e454889) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x10d613424)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b839) (leaf 0x13f84e))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x120890)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1322240c809)) (.fork (leaf 0x16629c51883) (leaf 0x150870))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x1025fd260)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xe65c5250)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x17e2ec5b8b3)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x117e2826c)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [101, 99, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 11 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 26 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 15 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023846c8a1)) (.fork (leaf 0xea1cc31853) (leaf 0x13a844))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xb5563234)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1de39c5786f)) (.fork (leaf 0x19226444809) (leaf 0x13de74282))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xd55a3246)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd219431825) (leaf 0x10ae0e264)) (leaf 0x1b235c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1ee39c638a7)) (.fork (leaf 0xfa1d42a835) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x11f88e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x14227c4c821) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xff5f725e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1a228448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xe35bf24e)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c578a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x114e22442)) (leaf 0x1b634c6585b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 41] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 10 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(prev h 28 6 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea394628a5)) (.fork (leaf 0xf21d439865) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x11d80a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xf85e925a)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1f63cc69873)) (.fork (leaf 0x15e27c4888f) (leaf 0x143856))) (.fork (.fork (leaf 0xda14426845) (leaf 0xdcdb224a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xda1ac32863)) (.fork (leaf 0x1762bc558a3) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x110619268)) (leaf 0x1c23646b8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d239c64869)) (.fork (leaf 0x1021fc3783f) (leaf 0x13866927e))) (.fork (.fork (leaf 0x109145) (leaf 0xcd593242)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1541a815)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x131832)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe214426811) (leaf 0x1298a2)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1ea3cc6a8d3)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [122, 98, 82] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(inc h 20 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2023846e8d9)) (.fork (leaf 0x1021c437851) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xb355f2bc)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13225c4a889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xb215429845) (leaf 0xee5d53a8)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x13224444809) (leaf 0x13be704de))) (.fork (.fork (leaf 0xb214424809) (leaf 0x123816)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x109e0c264)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1d239c638a7)) (.fork (leaf 0xf21d432835) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x79072)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12f82e)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1f23d4798e5)) (.fork (leaf 0x14224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x12789e)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1f636c5d89b)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x113e2043e)) (leaf 0x1f63746d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023fc78881)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14b866))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x12d82a)) (leaf 0x1de33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x15a2444688b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xdbdb024a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1a233c2884f)) (.fork (leaf 0x15e2b45588b) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615428)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1d239c72869)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xcb58f240)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x1035ff260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xe75c7250)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1de39c678c7)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1378be)) (leaf 0x1121dd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 30 1 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61dc39863) (leaf 0x125643484))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x11b806)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b22844c889) (leaf 0x14a864))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xf25dd256)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x2023c4768d1)) (.fork (leaf 0x19623445883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xd613425843) (leaf 0x124898)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x20230440841)) (.fork (leaf 0x1722a452889) (leaf 0x15687c))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10c611266)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xf21dc39837) (leaf 0x13466127c))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xc758730c)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x12620c09803)) (.fork (leaf 0x1822844f821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1005f93f0)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13625c49883) (leaf 0x1458da))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xe45c1380)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x17e2ec578ab)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1368bc)) (leaf 0x1b632c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 26 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xfa1d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xc05792f0)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b88f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfadee25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1e634c59873)) (.fork (leaf 0x19e27c4788b) (leaf 0x145683286))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xdedb624c)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x2023f44087d)) (.fork (leaf 0x17a2c45682d) (leaf 0x63e))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11161b268)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1f23a4728a9)) (.fork (leaf 0x20220438841) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xcf597242)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x15a29416825)) (.fork (leaf 0x1ca2b452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x105e04406)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16e27c4b893) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xeadce252)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1d239c728e3)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x11de34270)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(finish h)⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(inc h 8 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1be35c4f85f)) (.fork (leaf 0x10416f) (leaf 0x1398c2))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xb255d2b8)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e47a8d9)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xeddd4254)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23bc738af)) (.fork (leaf 0x18624c41803) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xb212422809) (leaf 0xd259d338)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xe619431843) (leaf 0x10960b264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ea1d439835) (leaf 0x13065927a))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xc357f23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x72064)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xfcdf225c)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe0dba24c)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1ee35c5b897)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xde1b43582b) (leaf 0x11361f26a)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(bitC h 54 0 1 (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(filled h 49 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 13 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 55, 21] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1e639c718c3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x128649276))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xba56d236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf55e3258)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x1962ac45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12581a)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xbe16c2784b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x10de14426)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239c728c9)) (.fork (leaf 0x104a07) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xca58d240)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x102dfe260)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xe6dc6250)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x1ea3946a8c5)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x118e2a26c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 7 4 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 29 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439853) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xb6565234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0x110a1f)) (.fork (leaf 0x1b22644a889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xf15db256)) (leaf 0x1be344678cb)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023c4778e9)) (.fork (leaf 0x11e23445883) (leaf 0x13e675282))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xd65a5348)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720d419815) (leaf 0x1722d41c835)) (.fork (leaf 0x1d22a453889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x133836)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ea1d432855) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xc6d8623e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c22844f891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xffdf825e)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x340580a012223846010) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0xe3dc037e)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1622bc568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x115623444)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [104, 101, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 10] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21d439835) (leaf 0x12c651278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xbf57723a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x7)) (.fork (leaf 0x13e26c4b81f) (leaf 0x14c868))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf95eb25a)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0x1e638c69873)) (.fork (leaf 0x19e2bc4888f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xdd5b324a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x2023c440871)) (.fork (leaf 0x1762bc5582b) (leaf 0x2bd))) (.fork (.fork (leaf 0xe21a432829) (leaf 0x110e1a268)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e23a4728c9)) (.fork (leaf 0x2022043f861) (leaf 0x140850))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xce595242)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x105603262)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14785e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x138840)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 20 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 64 [63, 48, 128] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023846e8a1)) (.fork (leaf 0xee1d439863) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xb4561234)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1fe3ec798db)) (.fork (leaf 0x1722644b889) (leaf 0x149862))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12b826)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x1418d2))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd45a1246)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1ce2bc53827) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ee39c718a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x610a212422843084)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xfedf625e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1a224446889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe2dbe24e)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1ea3945a8a5)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x114621440)) (leaf 0x1f637c6d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 125 [127, 121, 109] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 14 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ea3b4728c5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x10213d) (leaf 0xbd5732e4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d897) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xf75e725a)) (leaf 0x1de37c6784f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ee3cc59873)) (.fork (leaf 0x15e2444788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xdc5b124a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762b4558a3) (leaf 0x2b5))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1348b8)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1e23a473869)) (.fork (leaf 0x1021fc3b83f) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x121812)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x103e00260)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13e2644b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1be36c678cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x11ae2e26e)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 114 [118, 122, 98] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 0 (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 20 3 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ce39471863)) (.fork (leaf 0xe618c29833) (leaf 0x126645274))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xb8569236)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x12c8a8)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x15623c45883) (leaf 0x1428d4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xd85a9248)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xda19426845)) (.fork (leaf 0x1722c454889) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219422825) (leaf 0x10ce12422)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc39837) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xca13422843) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x18620c21803)) (.fork (leaf 0x16629451883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1308b0)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1a625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1288a0)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x17a2ec5a8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11762726c)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 11 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 29 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xea1cc32855) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x5b036)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xdf5b736c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x17e2bc4f88f)) (leaf 0x17a2b45288d)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x111e1c268)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1e23b4728ad)) (.fork (leaf 0x12622c41803) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x104147) (leaf 0x122894)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x7e0dc17827)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x106e06262)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12a824)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ee3cc738e3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x11ee36270)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(up h 86 [82, 94, 70] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 31 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9da22ec6f30e65116e3d189f70f39111e0fb8276888b08244a04443883a0d0a102c205128111063598694887f1dcc139443d8c42252a083c1070af6251a041c0830a0a24fa14bc3850686252a148c297052209c214dc2a3053510ee3cd81eb0f4110e649f88f90c8510de14186190ada159a21ac8db117d10ce49f811103b910c63008607082d10be2c485dc885b1bdc3cd442b8f4627b43d0442991ea1d543cd44278b4e1052212c009121e222c47889268847252c46788eb0843252c46289f91181107e49d8077042a02a220ec827105209ca20dc2ff0f36106647a894a882f1eac3d7827685370a6c13844158b1220a42b344138bce274c2f044118196033413a440f8ea61d5c139440b870a20944a3440786aa24ea201c3fb07ff0bf417c827087f70a7419743f585be0b9413a43cb9b5636ea180c30118210f261808c0e878b0c0460643b78602302a1d6c30118110ace1598b28874f0acc59343a585662c921cfc2b316450e3e1598b2085a70b4c58d438d85a62c621c5c2d3162d0e261698b14870f0b4c58942d985b22bf21bfc2d915f50df616c8af886f70b6457b437985b22bd2181c30315450dde1818aa086eb0c0c54f437186062a720a7c14f15090bd617a8a7486df0bd453942fb85f6299a168c2fb14c90b1e52b82c705a229221adc2c714890d1e49c850684f724dc13d4115926e0452136c26d0dc2251a1a1c8f50df22152197c34d06750c662f389c30bc90c4e49d803d01490c262c185e4860f15542ab8956860b030449e4301980a00046034033927a02fc01980c285e3054c2e5405392860ae402982c085b32bc41418af285a72c3c2c78b1085972bfc4bd8b00856b2cac2d68b2c85672c741438b1e80172a9c00582d506062b641598a9515462acc0058adb15722b0a159cacb15922a2c4bb8a8c80170c141838303154a0b5454b830115120bd453d82f1056a0b2c16982d90566002c6dc8db71415002e0058a1885670acc51342d985b228c2169c2d3147d0b2e1658a4e856b0ad452f42f185e229b2183caa7156d0c1655c8ac6858f0b1c519827f14690b1e1638a3686072a641428a9a85ab053c1808a86829f0c0c18282d505a20b1c52c8a5b14a6291c5248a43146e053c51a430585f629a2181c2f514ed0c0618082fb05e229aa180c2f514f10bee530800314c50bd6537828114e10bc615a82d514b90ad616582b514990b2e16982cb14790b4e16c82d3145d0b6616c82f11b6e36d450442f18016285a16cc2b314490b5615a82d114950ad616582b514750b2e16982cb14590b4e16982d51b6a36cc50342d580162852169c2b314450b4615a82c714710ad616582b514550b2e16582d11b6636c450242d18016284a165c2b314410b1e15a8a29058e0b2c6d78dad14010b2e0058a0e858f0acc50e42b5856a0b1c6d88daf14050b1e0058a10856b287c159c9371435002e4998a0c801300244de800a851f00244dd800a851b00244dc800a851700244db800a851300244d8800a800f00244cd800a800b00144b38006850f00144b28006850b00144b18006800700144b08006800300044af8002850700044ae8002850300044ad800284ff00044ac800284ef24e449a895284eb24dc499895084e724d449c894e84e324cc49b894c84df248c0054259923a002a12bc91b0015095648c800a84a7241c005424f920a002a126c89d0015092e44d800a8493226400542459026002a119c811001508ae407800a843f203400541fb9016002a0fbc70f000d07d6386800683e71c2c00341f18e12001a0f6c705000d07ae381800683d31c0400341db8dfe001a0ecc6c900050746362800a839f168c00341cd8b32001a0e5c597000d07262ca8006838b164c00341c18ac6000a0dfc51d000d06f628d80068373146400341a78a26001a0d2c511000d068e287800683431434003419f8a16001a0cdc4e10005066626e8002832b1354003419389a6001a0c8c4d1000d063e2678006831b133400341878992001a0c2c4c7000d0606262800682f3129c001416d894a000a0b1c4a30005057e24e800282bb126c00141578932000a0a7c4970005053600384950009052e00384930009050e0038491000904de003848f000904b6003848d000904a6003848b0009049e00184890001049600184870001048e00184850001048600184830001047e001848100010476001847f0001046e2398008823311c4004410d88160022085c28f00090426146800481e70a2c00240ef85120012076c287000903ae142800481d30a0400240e784b20002072c2570001037612a800081b7094c00040bd849e002205dc24d001102e60948004812f049c0024095824a0012049c123000902460908004811f03b4000408d81d60002045c0970009022604a8004810f024c00240858122001203dc08f000901a6046800480cf022c002406381120012030c0870009017e042800480bb018c000405b80c2000202cc05f0009015e02e800480ab016c002405380b20012028c057000900ce02a8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x25221eac3d512910f4e1e9894884a30a0c2b341d783ae24fa0eac1d5127d001e003825085830b044a142bf857e250a15dc2bb12851ae61ec89488d6f20ec4a3469b907a251a34cc83f128d1a56147891e8cfb23044a5467b918a252a33bc009124d19d645e894a8cdf1a644a0466b906a251a334c8c712951996461894a8cc722fc4a540bf817e24f232ec20b1281083610689408a93152449e465b850213922a6c54d1279150e2a1893c8a8b151449e45478a8e24f21bec69512810dd63488940807b00f44a142fb86fa0dd45738ae915be2b7455c893b01a62b245678abd154e0bea1bac37515722af455382fa8cb305cc32bc239041d19466638503199119364a0869313b61a5a152c2a5055609c2323c94b11ee18842b246438df210a231dcb5d0be62d7a31cc38304e1030e061893c861317ac1844637882607142f782768c6b015c13a45d18ba22952242c4851afd18ce2428d7c86eb0dd456a45b98b722a022cfc59f151d01664a1803900b20aea28ec1e303c2250c13a82650a3a0b02317c17f0b3518b60d7897d0365184e63b82e718f1166e14082fd0b3518365d68659175d182666387b11991181e4a182b901d60aea2ffc3ff06a20d020b8c5ff02e209dc00282748c0b2fac11e8be88c072eec5de8bad175e2e844cc8b988c03190c49f45fd814a24ea2fdc6b30d2117b62948690857b250c160896b0579176e1348316880f101c18945d9928e09a422a83aa8baf1eb43d48956815b24ec056896b0151175646187551289090649f8501087108f635b8941047a090449f86bf1279174e4a08219040d12a6280854288f716342ee42d98272081a16ac1070a0d0b4e19487b112890b2e13f84a8856724fc2c286530c8d053e23d893e80170b2c2e982b305a60bd458682d900162a9c0a78aaf15722b02005cab905aa2b0c56b800b15dd174e15a8b3685972d245a385d305962ce22e9c2f516120e341d3837f856a2cd217ac37f0ba60dd456b82f505aa2b122e9caed06ea2b4c5648acb15d62b7c4bc8adc86eb0bd455c8ac085f70b1c55542f5858e053c55842c786ea174c2ea82f505f6174416345d58b722a0a2e9c59f1521174652884c114a5173e5fb800717f117366188005186516f64a18c3f054231021b9c5bd127a33dc1b98cf88b7b33dc4038cf887d30fa44a38d4f110635421f4cd4f07d23542242c4851af6155c6bc4485928e12144a543779b360a3c6ce43039b4600246d242d5829e2ad4181859f05aa2a520a7c3770b7a16e40a745bd8b3e2a4a2dcca7d127601e453f45a398461bec61241d383a624fa2d0c93f0b1a1abc325459f9516020c546459d98e232146438c7718f231ac4d58c628b3701bc032459984ee165e14282748b2b252c46b86111189164e4a5875d0a95164636f878c8aff160c2f1457b8e8215ea1dccd37077234e22bdc74704ed15e62f081c5032a09da2b8c9471076279c41e41bd927a06940de8544838b17740e285e08ad70bdc17682748acb252c45e89f3118907760ee893e8ac7155c4a345618d66150a2afc3551285155e46c894a8aab0db419e451d9286077c0f081e504ea0ba428e89548aa305d40bb82708a83250c1608053128e0ecc1d581090a81152e46a8819118d150604982748a7b0f7c1f589548a771be43d2453392e606c2298c1e101fe06ca28fc41104ea00dc057444d889a07940d7451d92860f7c17582c08a3705dc0324519928e0f9c1c083aa8a2b235428a41a1927a151c0d085428a2f0fd415d45158f0a2512289c837128d12963d284a50f3514460f182748a1f01dc052450d9a6e21ac69c450b882e1e2a283c1ad12de06c21f4c3e912910f5e4a483d713520f42205c40b07a110fe3ba843e890b35e46bd848511ba2512282c9410d62188434b45038f7e1ee413b44f390da21c44ab44f188d222f2016c02d127512563fe849489cf2d8c5bc44e3975a079c5d744e18b4e10ba26fc7fb0fbd137647a876d09b71bdc26cc7a5138a1e7a062c0c5127913564a085a90d35134e3c6894489a3224c1e744cf8f4a271c3d14475927e1aec27d862708e9081e1038940899b112c0d844cb877e2552264c5af098f15bc2b344958d8212521e7c949079e26cc1e944c5879e2522261c19f034e152225acd6305163592253c993040d031e49e8239018d12960d28446894734dc69c887310ea09da246c6f911ea1232250c0c71279118e231893e818324f44ba80c0893f23044f288c6893b0cf44d6833888c7163423140838106140c49e449b993632ba144cd030512341224ccd8509310a361468d8e89330a346c6431d863a251224bc86510c6255a21bc5a70b1210da24ac90f124d124e249854884132504104898f0409124e4df854a8923244447886b9124d07362e281cd0b85120647a848088eb11d449f448f8aea09da246c4690f3511ce47e8472863b0c6c4d0831c891716a435384898bda1792243c5ed0be2255a242cd7908ae35ea241c73d13861cea240c6f90f3511fe3dd8956851b36241468d8a88fb163442a447b8d7611d223cc62b0c5209ca23bc41d117911d647b84738b1a190a234c76f08d111c634a89e50d3511be49f8767087223e421d8649039209da236c6270c4a09ca234c76d04e5119e2ee89d70bbd118e49f88f7111e190c3138625083a09cc37a885484f71bf413d445f837a)) (q (ReplayFast.packedGroup 6 0xf4a135c26d04d6251236ec6dd0ba520564a183ef00760ae2409c273101a0b2a2c2c5850c95204635085a90d3916de2db813906e91a5e1ba89d90d2d203e447847a901b16d42d98272901704d41384807928e255c24b887f0d6d1b9e36c86e70d9d1ff644485f10bc11fe611b820e8feb1ccc39b81e90af11f962d885af04e51f86017850e8fab0aec4cf82be898f16bc26347d38aee09da3e4c69b03e6144a3e3c3e50f811f1610a8173041d13be433886904ed139627784e488af115c33147c3853a1e523e0c3d1130e1ae231cc3810c71143e49d82210a1d1aa6354869f08e11eee01781310acd1e8e0b2816704e91e6603b83168bb7250c13483f70571155e4a2845711ae251c4a283ff069a176a2a5c06b0a95115e2ab8457128d1e5e40c840b07ca251a3cac0310282159a3c9c5210cb51e4615682af04e11e3e410882304e51e36410870b8de61b3a1b0c9430fca0d844a2426d84da250a384c9410b521a843374707928216d429683748e0b01cc36443c59a2633bc1e2470399963372380cca319791bfe6518cb68dfb31f464946fb98a6319a2e7cc5318d916f62e785bc8dcb2ecc5e4460597662f3a2fcc387173917465c38b9c8b9b2e1c5d142f785ee2de2148c29116a9168e59e8b548b330a445a74509967a2d3a264c4b50e16333225ac4b50e1232e225ac4b50e0e329225ac3ad0e0a32521d6c38b0c0a31fa1c5c3710b9a31a21b8c4b506e20e2c1d68c1a896b168c62a4371896a0dc43818be0896b12143808bca890b0e3c37f8bb4871f0e1c37e8b9e870f0e1c37d8b88870f0bdc2e88b7a85ef0ad41c78b64856b0a441c38b5085230de415a8b3e8057003c006827f00960a440154065850201b40c5806482e30bdc3a2874f05da16620b7c5f902de05c2232c9410b6a1acc292869088c30a0c411862909910f2e48186e486b7245c284411788c2045a117c465045d0b1e1638acf06b612d45724379858e0de41e58ad087d30fa424245b98b7212123c5cd331a851e2669a8d408f0f34cc6a047859a3234a23bfcd191a4d1df667383c88eef331466c476b998633623afccc519ad1d6e6618cd68e8f326c658474398ea32223a0cc7519151cc61db8c5e86032f54180472597ae0c02390cbab177d1c765d48bbe8e2f2eac5e0471197022e4a005c00b16e11c3e0058b6e858f1c3c1638aac8e1f2aa455f43039b260c0a1d3cd9106050e366c98d9686ff36446cb42f585ea2d621b7c2f516ad002e17a800b16b50bee1b78b4085eb1c3c1bf83a7071a0bec17a8b0a8e1f0dbc5a2470d86de2d0a181cd9506050a366c3828c890b35d424246339ae218ca1f4cd4d07d116e66a583e88b3f35242dc43c999ea167a1b9ccf307910a26678828906e633f2144c2891a111c2e65a870999421c1e648870598f6181663285cd8b4631421dbcc21076d0e9660f83a4873f30741cf45bd98320e2a2d1c3ad0b7a173460b85a3184d17362e68c348b7b16f4621430197ce0c021c4cbe507110dee5f1837a8b9f2f7c1b843ad8e060eb42e78bdd0c0a2fb22e7c5cf17f51c0e5e3870197621bfe5cd86fd970a1bee5bb85d196c20e3e5a68387856a2cea1bccae306b50ad625a82b5071e0e1c5818ae106f10ad615a8b2e896b2b341e5caa915750b4652182d086ef2904168430387960c0c1bb8da086070c0c6d443cb879612d41bb8d9e896b0c0c6d343e9896a35841f48d56896b12d46b545b98b72357c1f48d548b7312d46b4459f8b3e0dcc680459f851234321e4c3c906e633fa1e4c2891a150f161e2837319f50f161448d06876f0edc1e285a3185d0f162e68c3c876f16f462543a5874a0edc2d18c2c876f173461d43a58b7a31221cfc39f074a168c61543a58b9a30e21cfc5bd188d0e2e1c5839f0b4630a21cfc5cd186d0e2e2de8c4486030c041c5860517e90e2e2e78c0287130f241c4860517e50e262e78c0086f70f141bd860517e10dee2e78bfe86e30edc1b8860517dd0dc62e78bfc86df0dbc1d282fb160e0e2a1b7c2b516650d6e1ad839f07120dec582435b856a2cc2168c3710b3e16e41b782d106b61742370c03d12750e161c2881f128d1b566ac88911ab51756676835719d5146e22c84550ba9044e14080810a3503c6141813d022603c22e9c0010e261bd436a44e9928204e42e944e5850213a4272457f8bd615fa369c28100d601922f6c9410d6617b2299c28101020192235c941122a17b2147c1e101fe14cc2984229851e08a423546d1831208e40a2820e898f0a0c263454b8502146a24ac54b12950026004849489230024248441585061052213c283084d082e4a08207130a082a1d7c353051e0fac23540c5928e03ac08483ae8183030406244c3898624f221bc829086d11c6238894081330a1404c464b8c9624fa324c649127d1916322893e862f0c5c4a246cf80021b52366c839128d1b2e147846a8d9302a449d46978d2e2502349c69312811b1e3c38944884b1fe4212434781060d1a08ac58f0229096e000825a8d8b1e244a244d78006135a1d5c3ab128d1b0e14180f0862b0c544a2431b8636251218fc31f1289169614385a48d7f0a0403240a3814624ea052c0a51275029e053893a815702ac49d42b98572250a2b3c27f00550ade15b894287670ecc4a343a98752251a1d8c3b1128d04ae143812a881b0a2c20643d187a2) (q (ReplayFast.packedGroup 6 0x11cc49f4439927e13fc31384388ecb1d943b482729373051c00682a3006226e24e2c0310571270e4a0891504e611e429583748c072ef43018b97174126f60b9844c8927124c49e49bb91ea12524dcc56704e126de454866104ed26d61138215088311044a044cb9a6e34e41dc84ca9363250c1f285168a3b14744c7c3e5128521ce1e0827510e6263a02cc60700b209d24d7c9511a4526b6296852b04e526a64618482934f020c3cd4997928214b44cb49a5820e19aa4d1c7f30f3526862f9841284d709ac4a1499b8c2e18844cd4997824204744cb8940932b26544a3451d8a3a250a42cc85f13a62162023c047018126764a388d5103226524cdc0f5127d01e603c893a8e0f1c1c4a0451d8faa00dc28e49978d421f9434949958d9a273434c48c98c4223dc4644993806e145e4a182950a2d03d607a81e10a0d264601b8912931f000c13b49879286251c1348540930b1bdc367498181f225fe11081aa92fb250c01b897b86be257a326c9410c2e1a843264979844e06aa4bbc0370575248e4a0823d0486248c34b4975911e0d0a29dc7f30a7525ce2d4844092d725ac4a04971847a192a383c6af0e0d25be40c88f5119125ae357870880c30c1403080be92d3318c6418c4f0df5259e1a882ff10752596291882292c723dc33a4961814a01a4053495f928609a41f282b8812306ac04881ae92bb250c13182c092b712fc2a340cf819e03444aa48118d662042441c88307a60a544a145d9928e0f942ec4477929623dc23b4379858e0de446c8ac892b30ffc2e142b792860adc4d282be91df03041988912888314a4220477d850e09da2eac5d50ef90f1647785d507890a262ea82888e1b0ddc38645bd8f7616f21b8c3770f760b441b88c6c873f1eec1cf448586ee0b442428bce874b1eec1d247318f761cc21b7c37706dd0bee1bb82fa85230b441bb829085eb0ddc17a438b86ee1eec168838a8bf30ddc16885f8871f0ddc168838e896b0b443dd837709690eb616883770f760eb4649459985a20ddc2cc471185a20ddc2428bc885ef0ddc16882f6856b0ddc16882b486f30ddc1688378858f0ddc16882c6870f0ddc168838717451b5600587108b731b542dc43e98daa0fa22cfc6d50b3d1e1647787848eff23bc3bf43738baa0dca1e4c5d519d20f224a9c8ef1a2925464778d168bf717ec4a0494f828a051c138494d89c62eea49cc0ab12d21b2249bc7610ec609ca499c8f71167235445940ed81da09d22e2c5cb139a1712498cc7702e231e2497c93b06aa00c4052492d897e223c399492b975a07f45d7492985320a7c1384927928a01dc22a8314924b252c31088f90ce9248e310893e924313e43cf420b928208541054691928a0d4418e4505928218844a085050d622764348491f903213bc34d491d84ee1ba4252420d928204fc11b820c9237250411c865c92330b441bb82b50c76139a48bc2e105c62552489c93b014e25bc05544ad895a12ac165490d92920fbc09983d4920f01c40f181b2920704144814905927600ec1af850e920700ec1fb8154920325041be866f0a4a11e2474c28d0c66126447446458c8a277430048e580ee24ea387c8030fe61272005c3770e1e24045a588f111ca002a480c36f001523c60b48b3891df252468783851a210dde57f810716010b4616886e106ed1eee3dd89428bab17544a148e99b320c0a472c2fb05e9010e021802d0acd238649d87e110f5237e29384b90595237637586ce91b32b7c0698adc83db07b442e48cf8a46149c13948c780962302462c1f103b61e92461c1f503d21e92460c02f0acd15262a481810a85010601680410acd22f637c88609177250409f884f847e08220f6c1ed10a9067e0cf884e9173250410c8139088922de4a4813907ce0f422f3c5eb0b02179a45ac5eb0b020c62459c8190cf922c647a889c80cb020403246d388b21b4c03581b7035d08164a08237040906e60d181b90a8922be2f58276908b1e6c42287a5034a09da456c8f90daf14043cd41a78dae1b3a0cfc1a7033e1512454cbad0cbe2eba163cab9058d229662b8c6a80a31b2402880a482d32d740b48b5e90ef21dc49f489d882e136421586f11139227e20b84d8913b13dc13b489b89fa09ca44cc7af09ee1e8244bcd1f1a59061623d858d0309224e5c18b8a8cc32eb43308bae8c9304141d841c98c920724300472b8e56222443ec5d70f4906260c4818b04e121ee0be817f04e121e603f809890ef13e43d081bf0c9121c63d281a50f3521b610d821112a915a62b48250830b06142f24853897e24f2427c1bd0d89161649f86530b09212e56f8add01c7037c0718274881b0944139416b82d61032424ccbf19a5211e27f82728f77304c1358c14840b04fc1024279809a1eea12dc27904b5211637687a503ea1cf2421c843082e1e82421c9c709f220ca2e1c351067506362e1818d0b9120fe1b68338907b0b4c13a46558caa09da41dc33f134e0cea41cc5a70b5609ca41bcb8b17411f063e08948906b13ac32d445f927a14043d0843b08be1522418c93d100220c2419c41704ee1bb43d24831927a140425f8542839f073c0e5864a8a9b15344e28546905b252409c882592920f9c1eb482389fa196a40fc941042208c432e4563927e163428088fd0c01116622c85628e931d343a48956902f1a8426a426d9122) (ReplayFast.packedGroup 6 0x1b0e08786c2875b250c1aa88148717188c17f8aa707161bf454983ac91d31d641f488e8953b138c5cb4a9b97722e0c2e84a9991aa01dc4a247f5897e06843fa46058c0a0dea505c94b11ae282a52fc0fd14bd042e49e87fb12b503ce08580b904e9015e044805701e52a5e4a5875d14212a560828a5e95271c0c63147599b0223fc6c142ff991a0bfc6468759191d0bfe4a282ff191d180e5d38602929b252c22c845713fe19920fec1fd03f209d2311cb7302f62dd20c1c93f17322e944a6417b83062504311817b127d0f5e1c283d695230d5419d4a8f8a2218b202ac05504e9145e3598900807300e428b4a8d935e34ba545c7130e2a09ca544c6e1057127161af89c49507251c4338698901704ec405428f851e2a0a543c6e50b7926c64a18275006e26c2542c26905812a0e288827500ea06ca0f7cbad03de2eba540cb8309c62e2c4e54907820a08844834a7f82f627941024a7d8de221640fb84d894f70db419e4a7986da0d0253bcaa7127a2b2c46c82b48ecb09cc3b286ce81e303f40784a758a2207721bccaa706f129ce5c68ba114ad29c625f88010e7d29be4a98c6e8c93251c1f3864894db1ad4446867694d701dc49d4a69820606b24f6c6390d71216e1f783d28f7701e403b86c68ad7216c4f6885c8ac70d9c1a5833c899324fc35d856286ef31dc2b58c78863f0dec5db8bcc85a331dc3be8c7881f703ec1d54085862e021418f428992a20a241bb87bb05a21324670437b92a20dea2dec9510b790e264a883888e4b2544392430192a20c021c5c95107150eb64a883ac94cf1164334498f931e25221edc63907ca0f6a532c0490acd1fe610987f894c7252c46d87550cf910d64a5875d086929864a589150ece19d2449cbbb0c0618344494971888a129c4b84a5f88aa06aa1c2c385129115f625b857c94bb25241f7813907a127be38a89ee94b71bb43d584ce94b312fc35981c48e9f31dc3a78c7894af138c5db483190621aec49e4a558e2a12f439943f187e2250a4fdc85513f6215a529c4b70e9e1cd2528c6bb0b1a193a21cc23d0871293e44c8832949b1a7c351895688871624221471b896e17bc2f045798e3615e2408c9150c2e2042525c071015d29262f784ab0b89291e04f80a10571291620b8a1f09f210aa1ebc5ad07ad290e0f688ae90f301c443c440d823e048c2d3856f0b0e1032464c9151191077e0f281df12a901fe03f80628c33186430d8272948315cc32985eb0b4902b649d80cb015909462c582509317252c3b8867492a32f6c1138bd885eb254417a866b16a50bd617a8b6a8cd72d745af898b169510363c7840c8a2719ac4fd8512947f084c09c8658947b154c2ac8276817706ac05d81ac947701dc1108a39835628de4c681a8946b14042a44a33868a0d641a58954946304ec4634a2f8a42149413949f18f3627c43ce4a2d8fb20a8419d405f80d2021c02f8098945704fc1074a29997e34bc6698a01135d289e4a08219094d289611e823910a61782253c941094e1112362c6c506af0d5c4a14999897e26623fcc1730ff1288e3b6842c9443276c3dac609199d11fe3da847e8b9317ac2ba85c883631fdc401833c812b06c403d809507e9287e20b82770de21e9250ec941042a081a4ccc6bb08f51e165d681f9175d1dfe22986ca8e431ac41ba47178e421c5c5d68baf174a2e644cc8b96849f144c12786b689c3223c27045d58baa1e121e4c3c90f090e7e1e4877e86f70dec1cf436f86de2daa4a8c2f516d91e164a887849437254469243b78512332c67043a5874a1eec1db8c6094330e9462e4953874a316a144c28912a50dce672837285e31b841784227844e24ea50bc94b0306258a4b2c941042a21ec32e491f923e251a499c215027e1fe22abc8db0aad13ae3a884eb12c91e664a284550f31248e11f89229207088448148b39166252a40bc93312951b7640d86dc8f27205c4a0478d8eda1e3230ac61509d61e4a354c6a9128122fe4a588d5103222fa3cac2a30f291f1e4a4829d0f8d0f6644883d8926b24ec1a8841e82630124098477d8e8a15ac3a7877c90e70f0c43946978d2e25023eac7d512851b8e13589350dc5168e38685a28e0b1c1449d4a15927a01fc06146458c8a24fa509c8f50cd1284646d8664941f23e43324a0d87a60fe44aa4a0b8c2e198a504c8d51295281e4a5875511ea22ca502c9490536280e1f283d09403338c1b949f5897e17724f9c93b006202aa4f7c4bd0fe927ae3aa88f90f41279e3aa894a8afb17bc2f145698afa15a24f1c215035d277e1b68344935717543bf4131826223024b6c9ab0c122512031c93d018625b4250405f80be018c0d740ad927601c405649dd999e276e4a98cdf0511275e4ea8374810f021404581ae80d301a404381ae915f17bc45749d58c3e187413948798042007c00c851110f126ae663832d1991238e010801f109624ea34ac8e30d291a964a086a506fa278c349470398ee26ac63c43c58e060f124e9c9410b521abc33747378ff612fc39b49cf927a1fec2a14939927224ea150c2a1128503ce079827480f706ac03d81b0939b24fc5cb860d13972e845db41b588aa01dc0da437992762ae41bc4167806a059c0aa4879882221e2288c1e10a21177e2c1888f0bbe276c2f147e192760d443f0893a938f251c2ba85128c4f17ac2c085e488e7)))) (q (q (ReplayFast.packedGroup 6 0x24fc3108501029d21962168a2e881f103c558413d828204f22cfcd450b3d20fe153883e8aeb251c2ba88690d6d218e1b5833c900f2754377405f80e2017a256c4ad04e5093e34f824f100d0c1e4318865060d216e099885a9617089c05249cb9716272c5604b098b4618ec56d44a98d6212a2583c41d13092c164a381030a0e02e41d840e981d203ac16e407f927a032c03f4b0383c22c0a437c86f1a6d0ce61b6833887b7097c1ed813d827a09c2581c1030a0d013602687c29393185c35089c8960319944ff866293931a4c4e4866e95ff2edc1c4407b80f609d2330c3790cc12bf601d8355014d2bee43d8a2a952f252c48a8a9695f324ec55c8a7695ef32143a34af5950e18341774af385de17e43068a868cc3168c56d41ed8c02192c0d181ec82df1984495816e93d30d5419d429b92920a6c52e435986b225224e7c23d04112706310867c90bb23544e041ed90ba07b40e7827690a7214c4e74359853a2972181c45106b10a3614683028f431e844f4879e95e312f420e492d8df2200449645978c0a165c1bd4aef897e068248cc03b12312bb640583d089bf14a426f4aeb999e0dca2eec6b30bb92ba64a08139144d2b8e50c8c6e954333441b94a9f947e2b22464c8d5119111ee4068273097a1abc23d46558db626121d6c943053a0eb21d3c8f50ca90dfe1bf83a6938b16344e248578b06215a4c6c18104ed17de56f8a3d15b917d62fa85f712ad24864f489208e43263435f412f843204bc3904a73858e1422512cc851039285665986fe880b00ec1aa80a4822b045420249cd8e022882464c8191191271647e86f913f517365c18b8b0b9a2b8a4dcccc119a50bbe5c1838f150e2a7438842e983be0bbc174416f82de2d724cdc4b30bc11036093862508191c96008800f13710e9639283a486030c041d247318e4a1cc21c6c3010e610a36146838c86ff0a341bf4747942a1d1a499ca151959207650a8caa86df0dbc55042f585ea2a821c4cbd307111cbe5b48a9e8e572254397872a8ddf1bbc4a040a9844e02a2385c7530e1520464e289428dcb14a4408461d846e28922d3c17b1335162e0b98932845b089c11645698b4e15a2178c10705e1131e30e881d0b16131a079ca731399022e04580f28b7b1b942de43bb87760ef4208489f8996035447d461f90a2227a239c93f0c3e13fc3578472808f24f4066804695cf12cc2a3453380d614ca2b8cadf15ba15c44254ad399a632cc65f4113844e0864349406f80de044a41ac4ff10691fe609787f88e231c442de48fb95a634da437c86f1a7123a64d58cd311d11a76357860b0d3919de47d867695af2edc30240d581aa24f2539cad714e50ba61748510890b32cc65d437b890a0dea3c6c35107fe20ea360c6c10f192b9627385cc8aab0a4c2aa46e58bf2138c37245dd89721772249c4fd0925191649f88fd0a021aec2c686449547320c5514ad78b2e2eda48cc3550585219e56582c68fa72b7c56e8ad710951c8611f820e8ddf28bc39045978c1a2e621e1c9190b790f0669b8d3909460f0c1e085968ae3001451e440990ce1bbc42f41178fa615c208ac409022e045252bca57127d25a650d8d2e92332b3c372474f98ee31e43a7891890e721d4439470395461c0c4b44ae3939a138c5db4ae197a20e22435cd3710d634e256dcb67153d257616f895c82df05bc5af4ad999022a8a56bc28714790c1e18384ee859f0b3416782bc85d30ba40ef4ad58a12139a4c6c1b7036507564c681d495a72aec69c4ad189ce2e32567c4e70ba11bf637d82d10df92b3662c8c6a958f17445434ac599022a8c6534a9b832200144db49cd971a2e5c4e68ba115352b0e65d89dc95832f341bd4abf89ce2e345d048e994021e1c4d78d2f1a7a167c4744abd88a2255255dc3c1078609d2427c84f12812ade35788b4956b17ac2ba85c68f2b01243ca4ab389760b2a272c52109c900ae018802a8cb3085432c4ab184e6185627e8614955f184c626435986b21b2a556c6fb0df92aae4a18355057127064e089469553121c20946c5867a12743624aa793a2178233bc6b50ced285e4a0862113a523ae47586688e9305cc50b893e89c312fc27046eb98ee1d2463c41a78dd6069a527c801149d2a961848277096618da3a2c6ef0e8a1cd22e5c6f109b115ce2f585730b9524863d78920900b2d2c402436982f61884103821312810d261b48349067907760ef81dc900b16644024a838462083a385c6db0e15247e0448274900b18ec273478d900a19da2bbc947025a050c2bb891e8dbf251c36f8a8283fb1b6c3c64191975a07f45d74181830206442f049c1820a0bfa01fc02d007d254639c89c10e7924663a282768c671be440086238a0223f44f844998c66126217fc45911aa0eaa144c2ff0c462a9c14447598c462a9c48c46fd85fe1bf21b8c623154e25441b84485954e188c242474785fe1d1a24dc2ff09350a4655382908bf32a9c31185f8871f2a9c311838e896b0bfc3118aa712a212d22cccaa70b311c4655386230e210bde553862305ed0ad655382b4858f2a9c16344e78c46139a1c3c623154e0e1a36ac6230da9002e311800b17022e52146c759051912663ac849895470bfc64b4aa18c462dfa54fc62316f9285617f8c988cab1be442f403f807e159a2b5c58310d215aa329c6530ca9035611a80d51429) (q (ReplayFast.packedGroup 6 0x1016202893a8eaf1d5c41a4677911a19da331c3ef129114fe4a5867b13ee198a24fc49f129510562d98414855308f429f40f1870603c213cc2a904f114ce0bb853294630aac51846158eae185241ec83d198d284e509894a89e30484093894b11ea13c24c1c03d01491b8e22c88d7153226021d7c949098a260c35c4217842e0eba28ac26b04ba14544a2437386e6333c6688609193e1bfa2bac6e30ae924e649c89449647206450942eb864a0baa2e6c5cd12952c8646282768daf23f436b4b1f850e194221ac43512892c764578318938f15444e34b019602252a58dc8f50f49145e28b8940963324ec0288302962f251c22a894704c2125a11bc2370b86086451582ad055e062258ac2a714f12c4e401833e962308dc11e8243120224f254ac10508aa28dc54a483d999225b441e4561927a12e42928560961f1b8415d4b0d928a09a43cc40b3816602ba49cc25d062d02d649d8935042a21ec05a820e811325141a8806d15f624e418d808901d91c16065870495f725141a8806d062d2b5610a8afa94f30d4453c40bb8176252a558c17b0c42185c298893e953b00ec4a145438a86034c2a74a85925e09c253aca75127d24964a589150ece02ee05d89fd12492a063c7894a94ff185c538c8d70cf9271e34a893e93831fcc47a86f90ece21c234cc94b11ee27022b7c94307ca2a120f5c1eb03ea1cd2223c9c7088e1a62213c56f084d299622c867a942325241f883d0941f18ec56d47bd96962ce431d8ad48f6f1edc3de895693f705ec21049d5911e29c24e2c819128d26ee44789fa882b18a420a47099282185c38449a781e62b02267c7f3099d267e3f984808943269c250445d8fe61172179ccd113b50bae195853c85d307840f182e905d60bcc13a403992860fbc00c801b00711a6e20e8273087e174a152c2a50d3503ee4a383e701f6251a042c0850a8125be46b876712dd26164a0880d0bd91ad635386b50bad1466110851100be03fc2834497928e041428c4081892e2204040497f9716060c5d3889292f7223c4e241ff844e05ec0ff869292f309a419040f386f21c345a98adb171a0e1c079807c92c70d444ef43e187c20f4a2cbc38f0b2d1c465cc87109247200427b87a692370e1433e48c980d60e4a439c2710f2229923f1c93d159623642cc47298a421a5a158c639056114fe041853f017d1a564a5862112c518164a1834d12bd1736310867489eb252c47a8a6089cf25ec4a1437b8c86252a177c8f709ea193a164c941042a05cc48d4099957224ec49e8acb11b20bba040c7e30d2901f61bc870d16a62b6c28484e70b9a2e0c1c7837b153a1812030c94f0cb1016e153894b00b60b243aa839480b724ec03e893d06da0b244a580811246013c464805b060a018447a894307ca0af45558a4707ea026c0818099127e078431681a902f6146a04cc94b0eaa191c05d838505fd01f649d894b11920b2402d8729070a0e044d98647127e250c15e8355009a0b9416f86390aa20794035875511ea18b43348a4708b22c0c13a807d01321ec437c84d88e53250c46483e508021ae2181cb0300bd08be1f18225060502064a588c9059225e41c28647127e08bc49e804f06da090c05f875511ea1be404180810cea19a43cd879f0c7218a4315877b04fe09cc3948984872704144bf427d820606a2117c2c912f20e144648647127e138c5cc8b8306f21c3417a8b8f174a2eec36a871d1276162c5e18ae1074a14a466d85210a4a34ac6b6894b0eaa053c47a83391a3a19a40bd847908b213743d78783193a09f46a28943009a18e4035883b16722c245408ac11432313c117427d9a6e34e41c9827d10e525e64bc88c907ca250a4bcc4010d710ce64a5841d067108be6598609045d245e07e850684a3107412841f9820607e40d4443b8876194a22fc7f708bd23a64a588f50cd10ebe22983ae9193251c164814e907724ec110840490371d74464481789361d6a3bbc3df0a930b8c15e445f8a92117a34dca3104e119563d884d88bd322bc2f4459d90361952164c93b0b3a252c48a89e5054e016c4a183550d3626cc15e82c906791a6e50389468b970de4584422d844e08b22cec94b13ca281c4a387c71285123e20b85cb04ed10d64a384ef0d361b7c24743db922e14f4160405b854e016a1ccc94b0c2e245421a43959296185c1a9c8db1601017e288805f04e90ce647a856481e305d407842dd80e20262158c2710aa203c2074c04d04e102ee4a58621141d016e49d894301d2252c3aa88f500b6053c13d894704ca02ec1c28395073215940bd850706aa07960f082b082d714dc56440bb81d2250c02d814f0f8e251a02dc94b11ea100448a8a7f140e0d54026894704ca267c3e383db070a0e541c8839914c6158c19e883b06d6017402d80bb1606141c0d581e303ca144411283f502d62552158c1e3136109f60f1850684f7252c30b8a10845f315c2ce8c71103a1d0465f87470eee23a2116ca3712f1053e4a58755137503a6074894b127e23e43108755122a199446a894714c20e142008943133e1ae2074c94b127e23e4310875501d2298c1c28943102e1f1c4a340e9927e053c200893d06da013c074894b0c421d544a18817128e097c3e3839507320ce419e83cf10b60d541588353027e04f416e805b00ba09ec0d580bb04fa08bc116414f9296) (ReplayFast.packedGroup 6 0x24ec2a186c8846308c411d89548a27144c4a346c782e6085432e4435886a1b1a26ac9410d66135236cc6e90db21d923bfcba517751d262c08a408e7f201456345e98b5217a235bc6b7128d1cee4bb85108e43116454c831686bb0d743bf46e1870a224442f46b7820e26944fe86b6860f24f4277830715cd0286050894a830f061c39e445f927a1ac4280845e8813206420446c384ee194c27c864e839324fc358850103911a962c185dc8cf70ffc49c42bf85be0afa339c94b0c5213d22a6c401110510ce2a6893c873b07842194397872e0e740d543b3859a160c4dd83b28cc7116458046578d42239452f464b8ede208a2edc94306be00ec2ed4623883a0282300ca03129103de07b86c285db0bb44a145fd94b226322e0c93d0d6614a4429454795161fcc39941938342151c0c98276857f098c15f45bf93b21702124c73304921cea24bc94704be125a2cac941122a05ec2d485ec8aeb1c4c22e44a9927a200425444b18d5e275a0d1c64b03461802255c93d0a521fec0d0444784ee22bc0c385e2888b21ec50e443584d60eb2203c6390f8d0f2e4a5881914150eee1ff834d13bd0d6e22c8455128a1d7458043478bde12bc2f143138de21ecc3d242e7896617bc20942db8eaa259c4a242cd90ea215a02ac09700a90b2e27c87af0f4d0ade49e84bf10021aec280854484b30a4c43142578ece0282127c33d1006188a11bc9610c6a1f52067c3bb019d086e10d86ca843f09cc3798764841f1944001883c83f708f4357844483af195c368818b0f2225620eac41d09e904c61578130831f0a745484165855e0ffa0b1c58d0bd1022609c894b0112251c1f38163081620a441382ad055e28bc49d893d10f604ba0b1c7f90d0a1a3c4a5893f11ee262c0b18647128a0fec4a140898426252c0c787711032058c342868f02720594044894508b219ec47b893f046e24ea044c94b031e1dc440c81630d0a1a3c09c8165128a022449d8351046e014449f8a9911ee19ea0b2c94b103219cc345868f0c8e1d8449f8b1102e6083a044c94b031e1dc440c81630d0a1a3c49d81650b8608dc49f88f70c8e19ec2ca8a990dc602440448790831f252c40c868f0d2a1fe449f41659276170c1a882ad11c1058e342852b129614b420e84f482030594080815482bf099c0abc2d30629052636380790149043e041850103ad020625584b10595018e3f980630e2a1d9c04087df122a25044a18949053a1be4090811d097a223c399873f05ce05244a3881902ae0fc441c82cb12761b840c78355057e09ac0878215080d055e4a184bd0e2a1fcc37c888f00c6252414e85ab059a0d5449d4149897a1c543f986f9111e018c4a18949053a0f942d58943059a0d5449d40818f960202087c94700f201dc54c87bb1512111a040c081068e20644a384bd03a9020644784bd010205244a080630e2a0d1c4a486f90fe623d43b382cb03aa1ccc370894705b6016c24f8257119607ea040c1491282018c4a18715068e252414e811f023a0d8437c87f311ea1d9c13f812108f612f452a881314da24fc0ea873f059a0b9c3708947043e0fc415f826b010209642df824e810324ec2388441047a1a9c49e836d0fce030c023810f128a02044ce414980c6250c38a834712920a741b086f90fe612f452a82cb0e7e0b3417386e107ca0fc415f89470fe61c54031836112860a7437c815702c6250c37c81490596223c25586e10e7e24ec17382b70faa0aec135894707e208540af831282c71d9c135874902c624ea1a3c11d024220e212ec29d1291043e49f826304ba271c2cd8a7504e2043c20842db92820d84352881b0bfa29ac4a241fb80c61c5416584ab128e20644a086f90fe623d43b38121023a270429d879b03f61c843f487eb06b60f2c1a384910d52255c43f88850e7e230c2ba827683ab250c031871512920a741b086f90fe60f9444782cc83a707540e942cd92861ccc39f82cb05ce2c3a0c4c17b0ce9058e50e82150b620b2c255840702bf01e403b8a99151210d20abc9430e2a0e1440c8797128e05241f286b9097a223c52a82cd059624ec01e87d4814323d450989e10ce9018e29687670fe6252449d8943023e0484467893d02ae058c37c88f5142a223c03183e507e2198c1648947127e206455a858d117a15f425240639286057c38a87f30df21d9c4a4829d0a5a2854447873f14aa0b9c49d8355023e0484467893d13be058c13f82bd01b602843f38062814324fc407823d12c9018e08f8121119e24f42968941047224ec0af89430e2a09fc4478a550e7e0b9c03182d712820af435c80dd03121974050809f05750b5e16d82d6942b047c09088cf127a14b445d42d785ae02fa490ca1519a120b61c28819105a251a445c4f90f5e23e43aa892113d520d635784d4885f12fc447842e8923222c2484809853a20d2248c809092118164a1829d0c092a264a281290286105c3aa86c6933f052c0a188d90bee24f228dc51b129526264a1829515111f9e041899e86df0dbc5ae82f505f62ce44c48b5e8e43251449d894306be1f9a1edc29507b50226044893a8b2f062c39042f78b2e01f208ac891022903ce17b80f284a3047c1284873827a21ca4d3c2f7134d1c660928b068af31c642bc4afd8fe62c4a4e4c9c912811dde14a877690b72bf449d44a9895224f241ac85b1291))) (q (ReplayFast.packedGroup 6 0x12c64a48013001e04d42584a6b8d4208b2534c021003e006411386a100be24ea057c0af170625fa404cc571011059e110810507ce04cc0b34a05940a2512533c5a9156d1b5e40086d68b9f31642e7447d91ee11f2490c9410c2e1e4a3dac7b512410afe15f8942946b24f43fb85290d6228d22b8c93d097e15c40e34a57853a27a252ac94b08d202ea1bbc37712850fd64a1827507ea28661aa8a1894a318ec5398ace948307845344a3f93662322515ca25103a2a4c6354047927a0db40234a1592860b7c50a4a1f91221ae2397c6b30b522a92335c1470085147631d8ad085d3147417489428897112c55e437986f22b6c397866b0a1125ae305896a943300dc3ea4a0f95ca0c7c3de8a0b89c6254a502c3510f31280e56d88f1058d27fe56788f10ba127c622a8a3a8bbb16d42ee49e190e2287a4efc23d094126363bb818292bb20044f847698ed21faa2d2c65f0b49254e5cb8ace926725241f78aec899b25540ef84cc858f0b1c56d872f0cd629ca454c55710bd198659c863b0cc1224e31d8ad0832f1b540cb419d8eb21ddc38b818303390a462ab8290903b321c40e4875990e24ca3a3cc870e8d1d0650c874090af2864638483192a61d02404c95318e10e265dc83888f7b2ee4560436f86de2e3a3c2c36f1721002e1b7800a85eb0bd45c7477785ea2e423acc2f5001517463ac85d08b471d645c6437986f2168a386c3790e190b1e16385a287b70f6c4a141638b52058a36cc6d904e50eee14983ba871b0e344a441cb870a072a311c623129512c64c6894883ab07544a5415f82be251210fca8b043d0bde258894081e703cc17b45fb8bf625023abc82913bd0f861f089488ea72c8c4a546c78d8e2502151c2a312950e761ce893e8caf089c32b472191aa1c82398c95d12851c16382893a85b71d9c16d47199012252212bc25712951a76090871883130e140c4460f8eee250a2cec7530b3917f630787568ae306842fe4405989e02221c3c93d159623641c3438d827e1e5a1a1c0f1047d065e38b81968433086443a419d95c20c020cbc8570601022604482f506f21c32097c93f1732138c38e4089801604bc1a1819706862e0c4f0838d0e622f1404489e1071a2f1439883431292162c3de4089972e224c0448948832f282c3988a4b033a2e42097cb8f0e2e0e343988bc3025e25fa02cc059020a0552097c3790e1a2c24507885f167208642028ab906f21c344ff8a4b025e162c4a4412f972e2e945dd8bad11521e140cb8571052204bc5644557858e1c3211fc94507fe219a0cec93f14822522044c69d106204fc30582150f2a08fc4a5819d129624541bc8088833b28ac56a818f033a05fc0be88f90ee2039c2ab8a05138a19f2418cac9058e022434788308d3b217c2d4870d058e1f2c56540898d422c2459c85a901121a723dec5a914822e443018b8d140628fc1bc87bc94071f2c49e49e18686280c4f089491483162c42f8a410e1a2ce454f82c686872f0c1c68a0314160de43868b0910be2ce44a58949053a102c40488910b1a0d0a525c93f1732138c3bf4a4185f6217a057c93f172e18343bf4073819601cc057456d8a0223f452842518c16048c2d7856d04a1285613282bc94172e6449f800b09c61c72501c00b17221c5a449cb91174a224a4ffc93d1596236414849e1972e24fc005871d0e2e18345c18b8e938f1be458d49b388b2127a388c5b30e2117ee2d985fa8e231acc217438f871e1c42037c2fd00dd072e0e582968afb26cc4e38638874f223c2be41cb83960e9a4efc58912e911862c4846093b302341d549d790061f444eac355053a0cf2422c18710891286447871b061209da182c30510061282388caf50e21271e4a18269102126960a181291489260603b8980817302e428347b58e021ed20b1c88f0d5e058a23dc88f08f503be07783aa865b0cb418a46198042006410a851100e205cc31644eb8c3213aa26dc75309b5268e13583ac8e33049c234871890c70a9c431499d826e04a4357858d0bd106d608185110369248664f8701124110ce49e84b90d6610ca0c3c1870e651c0e3818ad893331dc44a5432f802600341ff832e8df72b645518a930df5219e4a2835f1619090649f86bb0b0e0902365c93b00d620ea2e3c867161116fe47a8a7e88a7116424f434f8b7e171a111c45304460d3c3654531844214c24c6c6391049124e249893c8733252c1cc89ff152d261620e894a889b01dc226497785420a9c49649738e3627442be465f8cbe079c49f43e187f20f8221fc43f08ed25960668035015d153e25f86bb0a9d102e099840b07ce20644a3495b847e2b5249cc355052629ea491c2e90c59145612f8515128d23860658a4a9107250c01d83ef06aa0a74303487f928211e44c248758272129a42fcb4b0c761eca42bc97f15c1208e32c8b9690371ebc491444388861a6a402c8050ba1204e1c288ff093d1d9637b8764901f2c7c41e47f98df2223c52a47eb8df2268a3a1c35106751d063a08743152631ba0e3c95b1279070e0e181c7017d1fa637c89d48f97223c4cc450986f214222a7c5011002153a3ddca5715811ece5a98ada8f4f25cc4a046e98d5a1222269c077035e299a151c81909e908de22a8b028293250c151881081d7134c1ab814880db01b435f405780ae10440758314814f029c30382368a87) (q (ReplayFast.packedGroup 6 0x7be1488a56839709b40e583d082d332cc41c40d783de0c7a06ac93d0996035411a80d7018500a6014816906f127f64a589fd0ce91a5634a894a948f252c47a881911aa1d5424f49fd93fa199223ec41d08f910fe21f894a83e3052c3088a4683b707c40ed84d88d8723f42c686af0d85291e2c686bb148d1eee5d087ba91e30fe41ee86b8890b121454b483995d623c4550456b92221b0221cc8910ad5082641c843904111dee40189c6886310c42eb46cf8ef61b3a1a2c3ff069a0d1225ac8010eda12d2572c62b0ede19d21a0c34d07fe0d02507c479067122ae3aa87830e1e271a312c2a709390906120893e86f32e0c59c837917160ad45c1863b141d0efe4bc844e877318ec08640d992f22b1206bcd371a720ee447d83bf01ae036215cc3ff05710b7e48a836d11550b064a183e5052a099416f82c080d301a413a44778246189423b447d88fa09ca104c5a90b5a0822119c23312ad2b6e1b6849c95ab1d5c370447d8dee11f2019c08300650b5e3f382d691d7233447542418c4a090206cc0d912a9282e44789731085197e6318ae114de1614512831f0cbe24c21c4caff14160e223ffc97304ed19de3ff8676876709941d945df897a177a381c703194d273e25b858d074e2b1c2d689ce958f223c2c68466958308f42704abd897e15fc527469590321a520dfc1bf0c9d2a8e6908aa290b3121c18c416f82de18ec42c4ab7989e0e2a3fac7f512792aae28689ae91e323c440746f58dea2aaa16cc94104260b62555c41d12db223c23e46fd915e0bc2179c9dd05e625b437e86fe950b163444784bf0d76119a531c8f9111e1be42c6841d10c105be5cb8ba1127e0c7c0b78a0e94af1c3442f486d929623e44364a17929623e453141838f0a060a436c7550cc91e6e24c837e895b23e43cd432b86522a12175ccc705d63322193c8cf09590c8e191832712a90c966638cc9064a0cac43648f1942e1bfa44dc6ff076d0c3e52b894712860c3c4a5861702361f1a36bc6f90dad0a4616388f10521192e32582728dc3200444d848c861f0c3c3708942861f251455b894914ae251c18782fd15550c3e4a18ab713d103ee187831101f60ffa55bc949053a250a555c9430afa1f1a54fcd2b0f15286e68f8a9e915b313c41844b58de622b2144c4b519a20a221dbcccf076d1e2650d87889547286c69849af935e1e2254fc9af1a612a5e6608cd48ed732fc3b54759997e335238ec7590e391b5636a871c8e2f1d6438b400b80161c5a2dccd6d0b710fa66b683e8893335b424c465b80f2196a544c91512951a2634086888ecb1d9413941b5803606d2198c331129528660098958906b20d44a041c7838e24f24b5ca19128519ae155866a83a7074c49f43ed92d62502111c3ed0445168e1bc85a280cb0bf403242a9927e23f41544a5794ae2522148c29115b52a163dc87d28c83190431f87a094ff126c3af4a579286295c30b894a94af252c2df82a30ee2295a262c38509891e6e27f879a889f276c40743e3928609a40a4436387c6113c1b1821a94eb0f944a1412f801604ba523c65305dd28ae4ed83c091cf2bec31c46df95721f8a2f4c5830bd1045e4a388e70dbe13bc08b4a03940616f21fbc29900760fdc12f8aaa8dd71bac56c470398b231ac3814a1793b62ab2501c9cb06ee1f4a32fcbaf0cbe2eb21bbc02300420dda4edc129025a1d3a4e5c14b029a1d3a4bcc01900360dda2dfc94b103216fa2c2cc4f07850aa62c282a90565248e30387a287a70f4c3e0476991fa13fc3b448ef929623d453148bf9296206423485be91570a9c24e485995ca0272415c6fb194d1ed65a98a028b0b24fc47e85848d131a2427887e48e57185c4a546e19296236c30b875511ea281c24f8947070a1f1a053cb99014e24fa36dc94305260b9450c43d38dc20f4a333c94711ce1b6c4ca45d38c2e24544b7451d90e624f227acc9f1449120e56c88748883331c1958cc88787315c1e140a795a2029a1e3cad115c90f0e42b8a2a8763252c49b83948663107432342b988aa25e20e3c6b3038d08a65a588a90b321472086c93f1732138c1e140bf89c6272a053cba1013b138c18f40299706283a013c7b513b5003e2d6827f028e003c53a81471282252c13f84790ee6009c41085d30dea23d424f882b10b1009e13f894b028e250423c85ad00520094013800f122a285c30b8441127e251c4a183e50ee618a4315817b127a24ec477809d12860f9413f8331057209ac34d409d904e174c3f3826b017e0ae415e8a47048e02741b28922801f051c4a08141004a00a4008800f04fe00342d682270d461a8434f810d0cce19b411480a7129611e411489450c5218ac41086db043d029e4a389451296188449f84790ee618a4315817b1276245438987f30de61f7c4a1836107ca2a144b087d5014e0ae403c8287160609ac22c821f01d62a2445584170efa1c6c3958482821b051c4a082a3021908a649d88e506a22c2a086c947021a0f944a1410d828e250408d810d00521ae208dc38509e904360a38941129624542d685ed004e009401483cd078e043449d88e506a22c2a086c10d129625143ae8941122a22fa086c943129624ec1aa89450eba24f449d8913128e089c48a82bb014e0434081866304520ec4067811902361f9c05f4a759282252c48a81d50a561a4a536c2e7091d) (ReplayFast.packedGroup 6 0x1b6036894a831723c44a44117928625242be860080db24fc0368215094d029e0a2814712b201943c8406d927e25240a281470b5a01b44a1818f13aa100c3b88803128a223c4e387af0f5622bc30e86c680db01b4164893e80db250c49f818b127e288421b893d014e251c08b806d104e018c275406d978a1eec5a5893f1292086459c82fb0c761ecc0c18ae11592027462788091442184c21b893d014e251c08b88db00da32745128cb3033a1d04304875b07ca0a9c50a86db0b5a34ac68e88f50ece29f430d80a10fa61f64484890f132a2b1465d875910de0f0417383270d5a136a0c5c215094d01b64a48355028a051c2d683e50fee0a9c47a876704d215bc1ff834513120b1457386b90c3602844fd857d0fb201b446f842c822f25240a2814707ca0d54153894506c615bc1a2881f058a062c2be86b8814f23d446b881913f6287440c88f5127a24fc510894906aa16b446b89fb103e029c1f283630735029e40c876711ea24f451089490b5a235c3fb8437087220643b388f5127a28844a485ad11ae1fdc21b80a71132045a053cc9f0f762d2c49f894904322ce417d863b0f6628841aa8cb3189e2f140ce818315c22b2404e874114e6029c4048613144a05141538147068a0dac68d88190ece23d449e8a7d0b5a34ac46b89fb0a1a10dc30d87530fb20b9446b8767103223d43dd8b4b127e252410c8b3905f618ec3d98a2119662f140ce818315c22b2404e874114e6029c4048613144a05141538147068a0dac68d893d14fa34ac4fd881f0a1a0fc417585770eb217dc55c8cbb11e620aa172c7310fa623cc562866719760b8c1728759064a203c32e823d05cd10e64a28899022d0e6e40c88d70fee252415388f50ece10dc24a861b0fb2167419384eb113a237c21c898907361ae21b1c94907ca05140a38355054e25141b182690ade0ffc1a2860f05c20b141b589550d7211244734667857a0aec135803d11be1d9208bc4950c361f642ce8327022e13bc1f88666944324fc21b8a21059224f2510c7f9125a1c4c3704a0387fe258a415cac9127a2e6449f8ac5140620aa4d4c215094d136e2eb84da87d329bc45283e8932b2b2404e8b99127e18ec59c8b4b0b9e2ae42de48f3989e02745cc893f0c762ce45a585cf157216f20edc1db115d0fa66598483071e0dc41f4445b85922e5a004c8f3112a0022126c8f90fe61d9c376845b095a2a2a119c24d0465116e37689a8837b13dc0de845a8bab32744a28701152e28042ea8a2115ed199e4ca866704d609cc1aa898911bd13ae27582728e4b1d1415e404b80961c92528cb3914a1266e2f7899a813b2e6449f8b07013917e649e8acb11b217e2343c50d141d111e2c4844689d329cc1bb44af927a1fec577438982f61a1c27443478bde0d1c2578aa6825b05340a1812d0d760e22589c6bb11692c4645a823d117112263558488961f163430886bb0ada1fdc23384b3087512962c688f90fe6018c44786f90ed20e9c20e84a4961b184435d856d0fee0b9c21d4b098b1a1da44278974960f22a45a58b390c7629cc55f43e9940226ac1f4476f99761d663ac876e93731da442749af8c1226e2427c06308391eee3dd858b12911eee3dd86451279188e4a587670ed2018c311435392961d741a947bb92920c3c09f884e8c63252c47c87ba887723e4318843a8edf2bac4d7461b9296186c3b7867c960b21a43a44afb8cfe09ea216c42d04e503de40580f6842725041098139040d2b9e1c286b8951b253c25349af873e0fa654689af07d1254e6318ae315cd1d863b1876108f506465628191150d1e6e24d8cbb109226ac4ee8aeb0d790fa650783e90f351af66958af6884b1af4212428d92d21e2c2dc89530519035e57080d695ef25a43c585b906fe254e24c8897941e167c4a98896945328a45074af59402197e5468a0e81af161406b865e92a7143468e400b86de002a3dec78500150f1e3da878486ef0f1c04e89530f7906461bb89790321260e6598372871f21242428609071d0dce4c1848519760dca252c4a510c12bb64388b208ff31fcc3fc4ae798c61d7c572cc4f114916066318acd0b01029e24d83c30c76029a56cc5cf105510b6041842c8c071824301470398c61c0a179cc6305e52b4669588968a7314e456849bf8afe26fc1844ad18a6a10aa3a3c309082d160662786fa88ef313c415438f993e2b121c4c65304ee1604327437199661d1a0f8c3c7071105be5c1816f06f103ce079838f18b20dc2094c12903e1047e4a5811f08ed1bd609081250de928660068a188f6b22a42ab87b48b3f34fc2cf43e99a7a0fa2507cd3d0b3d215e62c88568b7335142dc476b95ee1daa3a3c7470ed5126e24d876a8eb72bdc3ad475f8e8e1d6a301c7470ebd168e2d1860290eb2b4430146fb8df621d24c1cad91951224e1c283d08d27089c10a86928d87260c49d416f912605ba305c60b0d850b06507894a83cb0b040f24029912600a20dac023036926c616089b095432b944a548eb91d6252a4ffc9ff10090e1e1c3893d159623642d14a71960a24ea1fbc3f71285224e0f7889292570e9445648e395c2065c456473f9706238c495873e8dd7252c46588ed0cd11a9e65386a70dd520e64a5876d1042127a3ddc94b0c2229c2148c94b11b61844436422984521eea136c71303f908d63b8876707f5))))) (q (q (q (ReplayFast.packedGroup 6 0x18d2122c05b1695071e3f88245038d094603880cb0d9109361a886c883ab24f446c8a77159605bc4d38183169502e611e86af0cb9024e04980b883070194187894083032b442cf4117959a120c55786fa813b2d2c528408d9292250c49980db10290216042894b0ee2250c046809d022e25241f2829500ca25044a58617061e0e6447788f512720e141eb8827105224f41ec86b3145e103c21985dd0d4a060430f4117810a252c3b88065128216fc4a3409d80ca25040468945013a1a844a1835f12920a54042894b0ee2185c2df88f5086e060c53d8117127a114c26a8827145d060e4a0894b0c2e24544cb825103a90276042894b0ee201944a085bf128d02364a1808d0076252414e825706aa1f541fb809d128a02144a5877100ca250430b830f111e04a40c18911121623bc4e386f90f2e1eac3d487ad0f5e294c4058277050217d42ef841c8307023412b809d128a02144a5877100ca0e544a0409d928600ec3028948811b250c4a4808512961dc403289410c2e0c3c2d486a1011a027447c8a67106a275c505409d811a01944a0830f0b5202144a58771111e0274359899b14b223d4527409d852234746598c4f00ca25044a1840517860c3c5a58b3905f618ec3d9818315c220c404686090552327440b824d19b626ac4a588db0b52318c04287710c2e2524565809d025222941e188491402271c58086bd0f561eb43d789111216277425086a719750936032824d12950aa6046829104ae021418881179292250c1f283e304d20a7417e83ff0afa276408b408d9286252412b83e5128a0f8c1488085053a0bf41ff857d022e02342ec429180ca2504042894b0ee216fa12bc065128202144a587710b7e251a128c52b0c9902164a48943010a0a741aa833a810b02144a5412d8b6a27ba042c08500ca250448a812c849b250448a812d9282185c1a94085929225144a183fb00ca25044a1894506be04b414a894b128a250c30b89150ba61d9c4a3826907ca046c4a68084825b25244a1812d07f62512096c065128204b448a894a825b25244a58945025a0fec4a1412d849a250c4a2826900ca25044478605075a00f42d486a10c9a15cc3ed87d10259093603289410c2e25bc4a34239959a08d656c8aaf158908ce26089a0842324f435987f4833b250c1f98548830b0844541412d8df21ccc25e843711ea0672063c767018d04a640187f313a901964a5823300ca18440c2812d127a0db409487bb0e92252415385ad028e0514501894511de085442086270afe08f435784c10cba070c15442338f7610dc0328611030a04b449e836d02522c144a385eb11fa16344a482a709a208cc0968659127908ce15982a909fe130423e85ab0bc504b60948065025a252a094c94b12920614153823300ca184409488ef0f2e250a094c949030a04a41538065128a2c2456d4233928625240c282a7025205140a38a03128a019430888ef104e0a4411982db11fa236c48d87bb0b5a10dc49c83e50f9e1f7450f8a450bfa0d1c1394233830a0b6c0328947103218c2094c23300ca1eec49e81290c8a18442b686bb1292061416d88fd0b1a0a9c11c80650f7604a432286bb1292061416d88fd0b5a051c0a28b0d05ce1e3411a423989a22c3c23384b3091e10ec4a288030c4908d62478944846724f40328129030a0b6c47e8947103229f413b87bb00ca191435d82e70b5216b44d4412d91f21844280812c833f21dc23741859286067c44780650b1a06144a4829706b1067e032897b128d061e49e84bf095e1f340cf41858f762d2c59c82fb0c761ecc3c28065150a2b2c53988750f7a183449e823304ae2bfc1d288ad030e16a43578ac7097a223c0c2894b04a2299c631860b117e052c4e5824d1a3a128c66d8235189a2ae411c8d2b07d10b163f6831284671eec03281870d5e2b1c25e894b04a20b144a48145028e08cc2018942858b25143b088db07621a6434785fd0839095e4118b0684730e1c49e8ad7104617e20c3c239030e250c37c80650f7616342d683a7129205140a3888f129623dc308818f13aa100c3b88803128a210c2568a1715e215fa11cc943046b01942c6894b12920a743cb8974830f08d4032894b086e223c2c688f70c221da437c87f3049a2a2c0c38653042a25c211ac94b00ca23dc3088233128a236c4dc842084671eec032858d111e16b42448949028a051c4a58425086e0d441ff894b11ee18443b486230df22bf43b389b91516242443084cf0e7a108c1194219978a0c7c22d8b06818f1dc42e1406d8b521acc5364065818e01b44a58617043201941cc89391285019649f82190472031c1b6894b00da2524153894505be18944b1806504ae1d9c37282f9129e0b5c26242199292031c153894b00da1eec49e82350eaa086211ac949018e0a9c4a5806d127a1b944a28a190b86259c17c85bf129e045c4a342199296236c2d486b305ce1b9430b861511ea23bc20e84b9082617ac20b889d091e200c27686c4818f252c063894511b601b430b87bb0eaa23d437c839916022bec3468943111e25244ea880306121c6c4f040c780da24fc0638948833b11a442240c78df2252c47a888f06a2250c14e82350e1e271c24085bf10e2020c4a385db09ce15bc01e803114a616a43508573082e09dc2818745098212fc063893d013e026c36883ff0d21) (q (ReplayFast.packedGroup 6 0xd440cd878f0fae1f4409c82d30de61e9209cc31504d6087a09ac479129504b64a08215151903ae07588f5129503de0ba891681d71f5c3ee894b0cea03ac584894a81d724fc07580f6819b03344c840f7859224f42918527083903ae295852d0839028610a8326812b0ffc175405f996618243b74039928a3274304889a802b1b3c3d24007800e250449d8139143a05f40bf879112962ba449f88f906d222e411e803900be22ec2c68095000e250449d8139143a05f40bf879112962ba449f88f906d227f44598015128a1f841874095928e0f9c2688893139e07b202fc0071282252c49d8ae9127e04e41b484c9127900e63b3894a800f001c151805f1276250c1aa8039010a220c1de894b122a001c34a893f02f6146422c8362800f24ec042822112860fbc075835500760aec02f80391106252c003893d0d66251c11983f70b5202540bd8621127e2a3c050890700d60fd407b8270812b041411089150a5216dc235835b120621ec04a40dd844203fc55884571475017e49d822112860fbc075835500760aec09683ad01ba220c003893d00be12fc35982570d9603fc40585a902aa17cc209412d800e24f409a84fd00be001c49e86b30a5212bc3fd813b025a252c48a80eb032604ec003893d00be12fc35981c50b662034545845c8327250c0c9871314ba21fa0c9c93d097e1fec39b873303d2064a09dc0eb11220eba089c6290bf5033e2198272808704ec0214007800e252a059c13b005e02cc4604007800e251c0da8a46811b041411089650a22101202ec1e300e2101201fc221128600ec4708058800f0f9c1de80eb00ba00fc49d89150a660f9c07588f5011a23d40da8a47077a0f9c0758006811b1fe444783ad07ee09ac405844311260daa02ec93f0d5e245447c85cd0c42067a01fc1b5019e06d448a83bd072a24ec08283e7044206d448a83bd026a020c075805f00ba0944046838501ce18e41c3880b005e230401f84d102aa13042d485f30bc617842c7823d03a623fc0c489b308420c0a046c93b01d60ccc128808c819f291c4a34007800e033c13c811284a324ec07583bd036a0ccc02e822102ee01ac4b28883151d017608283e7122a24fc31088f90b9a19941c2845905fe036c02e83e7070a202c1e8405d80ba23220dac1b5077a245447c89b90b9906d649f893b128a0d4411080770856094449d822106a201dc4b283bd084a06d2215ca950856251a0dac93b0442251c2108b17036a09d2212c617122a235c58043bd8ece252a0dac7e10aa206d213dc10513e104d64a5876711ea1faa089c93b0c2e08840bd894708421b6c18140cf9276252c003861702f628c447a891501d604d450189450b26251c21086db12760884547806b07ee202a003c93b14620db44a588f50ece24540758a610cca0a8c1c28829104e20b422c8947075e209425889ad07ce16a41fc83fd140616dc08985ed128a08f4023827b10ba01fc11780ef0c9214441818275019e025c2a883bd000e036c519419f9126047c41389ad0b6d03ae14e894280bf252c02f893f0c4223e4075893d146a1fdc358819e81d7250c1f7829d12760d5401d8883044204cc47087a3120605544a380ff0a3e01dc54c80ea80bf24ec2c5805f02ea05dc4a58425128e250c2ca83f700761472212c05f02f60a8a02fc05f053a250a02fc05f084a10ae49d894b05461d9c03184790dba0eb2075c93b128a268c3a8810501fe041c11081330a2628441c286cd10d203ac20b8003110609d2212c93b044204cc4a38421020a0f9c3d181550f8200bc050405f9276060c1108019003e0084483805f128e116421140eb953a03aa211c94b122a0d8e1b1894a8843220c49d4279912626ca077c94707ce04140778648814324ec5748947070a18e44a58177122a23d43b380a1147d08ce4a383e7020a0884153800f118e09e4017893d02aa16a446086b30465103e49e8acb11b207ba202c62d035211640bd866487d3252c0bd817307d227f21fdc8cb12950fce4a1835504e224a4018860687d323e449f42d7842a251416b823e87b31d5452743898ece252a1b1c7670ea50b5e03b82d683a307442eb429b8b5a16a41034015927624544a08139144e24fc48a894111f20d8c4a38015128a27e41c488b2802b24544a08363128e04e400b8011144e0d441ff8389127e23e400a838501ba1c842104015922a250400b80150536250a1b1c381116d0c6e18d83631582233a0cfc93f0ece14040cf431b8a52082a076c88f127a12fc35984ab0e5d021e18d8051010e03b21ebc21501490f063d487ef08550ec63e48a3c874f07bc4cf84bf02c50e6e27788af04ee160c2d243998d5e22d447c8842870f252c47c85cc86d7252c3ba862b0ce90d8e294865c86b3289440e8a9315c90d1e49f8253842a1b4449e81450f8a08f42c5817d143a252c141881904a61a1434784f1145d094e4a5814502fa287449e8491103212fc1a3880111ea25dc37c80c70f4a127c12981c711a216a45544347828a05f41a38a1c86a725fc4714347948e2512193c22713a5060e0c1893a864b11544e28a6486270b1c5a5863b09d10c3e222894085d725141308a0485cb09cc4678ab285af05f452f42b38b5225ca0f8cb830aae0bd4454897f16962ce431d8a7303e10aa631d837685231c7438b860d17060bd212bc85b12c2) (ReplayFast.packedGroup 6 0x12d44a544c98dea252a262c96d1295130e370894a895b12b44a544b39242252a230c46112951206240894a8963271c4a544ab8eae252a205c40b1295129e43f894a894b1adc4a544958e42252a204c40912950b6e16d894a8923222c4a5448f8922252a031c0631295109e213894a891b1b8c4a5447d8a2e252a23ccab1129511d63f3894a882b10544a544718eaa252a237c69b129511b63aa894a88d71d544a544698eaa252a17fc2ff12951036206894a88bf288c4a5445d93d6252a22dc9c31295115e2d3894a88a724dc4a544498a0a252a222c9011295110e354894a887723d44a5443989ba252a21bc48d129510b621b894a885711a44a5442988da252a212c47112951086476894a883b1db44a544178852252a1fbc77312950fd6410894a87e7209c4a543ef919a252a1f5c9f712950f463aa894a8783234c4a543bd8c56252a1d8c75d12950ebe40c894a871b23444a543779216252a1b4c91112950d8e4f2894a86bb20a44a543498c52252a199c2fb05ea292c4bf86d70b8d0c9e386898d1496295c17a817183062e0a0b5c94b0c561d8c580405991ea1d5437c881b100212fc44789431276252414e86b30c4224fc30b84e317322e0c0bd8a47128e072c0a18bc300b2250c1aa856f046e05c4036805b0e690166386816b010a250c52b80590cc105ae4c6883715fe0c7c1938a8702d6016c036416b83962ae425f86b3111e050c2d488f50eaa1be440d8801128606d43108b99127e185c5c1817b148e251c49d87350af622c44e3806d12ba230c3a587ad00b217dc5268b390ba205ac2384327993a313c40488f50eaa1be440d84bf0d66223c0a1874f1276250c04488310c5218ac4f28a471a3a18242e784830c062b644d7839f064e23d43aa86f9103612fc359888f0286252402d806c864f318c2a38aad19b60a2a146c80b12050a2e38089cd135e2bac695828c8407313c56c420189ee0f020eec7550b521acc23c84b9082617c40e589e50a2e1a7c35185dd137e0b9c45888f50d82105c3f784d912ae214447541018f061dec2ff4059853a0d541f28221026600ec080890700b1072e4a4819b8eaa24ec08a813f0232162c2d486b3111e12fc17381c5033504fe4a1835d07ca072c2d4893d1276019408c8619022a0ccc3aa813f06aa270447a8a4700c614ec3d584a10cf20d6c580811b064e1de43c085150a81072e08c858b1275046608a813f127e26e43234115928616a409f833306ba1d540e58b0111a6198c523893b045e01941aa89d507ca200c47a8565070a0e343cb8ae7143e05141018201023229c408a8555127a22644df806c822b23d42d486f9138e190c43887ab0106128439786af0d6a24f449f828b069204540ee41cb8eaa24ec34186210cf224fc2c5894313aa200c0e5888f0e8e271a1aeca47128d0cce14e8942864f018414083388287050c0a685e8827f1a3433f89490396223c4a18755027d072e447871b096e267449f858b127504fe49d891512920a74346867f13aa291c40189470df22c6c1f28417039604fc18442f195b21f2c08642ed996618245614139927e188447c8767127a14a409c4241848228ba162c2c509e50b4e388893f08ea11ea13cc93d0d6623d427b84c31446158432542578df21362128c93d0d6615c2085c2af0e85021e048808681a324f4359810a813724ec4a3809f01360344119c1df0c5907b62e58b4b178614241bb407d96722d2c55c807c83d3018c56a41d98ff22b520e4c9410c421abc1ba41c1810a24ea0dac8f5111a15aa0d6c65b0c59066e3fb88b082af20e43d2845902ad064e1f98274830f0fac1ae4139927e24f40e4845e81d722d425240099296002449f80eb02f61f5c3108941042a2874105865d0b5a08f445a84a480bf161402f400981d605ec09c85291282019410a865d04760024117818701d605ec09c85291282085432e8205053608f4293819b00d604b400082730382223c4fa41878c5a061c19b833305d1061e075817b027214a44a082150cba0024032894b0a4e066c31681b70d7e04b4000875704e5017e381805e801303ac0bd81390a5208144a08215000e0a6c32e823d097e1ff44a58009143a051400782c90a4e066c3eb87dd0f9a1f444a3878f0dd6061c0c9806b128e08f410a806506a20ffc20f862f0d861b4c2cb8083020e15142ae855b12ae220455a83b0832704b4000875704e5061e4a288d504da064c0c38273115e070418c419f84da11e20c9c9450f5616420bfc94304ca0bb415e4139927a04e40bf8355128505fe0668942827304e41aa8942827304e44a3893d059214b4075894b08f20214340866d033605ec3eb87db0fa205fc28888f50d3a107437b89b31606141c208891305e217bc2f58aec82ff04e44a3893d059214b4075894b08f21f5c3ed87d102fe229c450869d0dee09ac00a892705a61e920bfc0eb127a0b24296819b0fae1f7409dc94b083a284a09cc13b12961f7409c8362827703ac49e82c9129614b41368478827324f416480eb0a5a11e44a2835102fe01dc314813908b224f407582c9010a01dc1a887db0c5214b40cd878f0db21a04336817b0a2206b416a813b04ea104414286fd122505fe49e80cd128504ee07588a1033614b43c784790c521a0433687d70fa2001c143821f03b220bc0c68aec827303ac4508459128a))) (q (ReplayFast.packedGroup 6 0x1e4110824901de19244f886f9111e202c166802f012e054402a82751226000c1ab850a805f055401a802f0aa214620f2c1e501ed0a7e4f384190fe614ec00a87df0ef205aa0c0cd1d14362a7c0c082348103223c04041ed8c7607b214bc60915a509566598254852304141108a37072509260388248833b02745434041853e0102029ca1500a60af40ce830305c2112a049c9e705ce26fc274407b812601ea143c60914fd059e49d8167128d066649e85a90b8206642f6426f9a3628041cf810f9a56251c68d850d021d098e25f86b3082508a60328bc3030608a20e8c73912a213040e140b783a202dc24e425d89060e3a12ac75b0ed6182427a41218f0e0482129c00719b5093e57985bd127d093664f8cb30935092e59c8508817f24fc5cc80be8353251417c82ea81ff05d412540dd8a0220042a14073810a088403b894306be00ec4b280730a3e144407f80dd08f206a41f58a64849719ec2a8404b842a012c36883ba810f1544043424983c606a211cc3ef084219920ebc0e30145074e113821509a9048e44781d3128208e40e989411292160c37c893b052e0f9420c83bd151207340eb85a912820494544811d0246116c11e83bd0bda15fc26083048473251c52341d7850e0ecc20841d392761da449f82c90395071e2c186f9137504865148234815326ac054410f8f0e043a054c7870151043e32f823481532bd411a408f929224ec0eb85b50d6614944a1827f021e018c09082d303a610941138085128a01dc14e8a19011e250c087894500c6223c0eb827f02420b4c0e985b50d66149421284bb0bc2123c20c86f9075e250c14e8077069a275406380a909b2127c05b81c7071a0fec243408f928e18e411f8a5f011e176211bc085128a01dc4a18a5f047d074e14e894503a62564129894683af018c4a1829d021e251413f8941065e24ec2e182f9129e0c3a087c10f0df213dc400841681bb01dc06e894a810f021c18b40a7842a029c0eb423586fe16e209bc14b026e0534401883284332a2c17241bd927a06f44a540cd819a24ea089c9410226252a104c3251295074e03282d6838f071c49e41d1849a24ea0c2c173030900a6014816e839b0d6c4a541c595120daa021c2ab0085065603284b282ff0d74339417987e613c20bbc0650e12252a0b6c0651392252a0b0c06513c5057603289bc82b30194326894a82af01943c9413b846a1c0a08bc1170b0104ae11c8702822301941f6410f8832043c49d89410c6624fc0b98801042a04ac0bc89e70962044432e412b8c6624fc4a0821502e620043f48a1d08d216b432e88c313bd04463d589de821f12ec44785b50d66071420c89e70df2206c03640e58976279c37c8801021e250c5238947129209744f3841901ca127c1c287c6821f1acc2da888f0826071439a819509d1039e1aa807705710396523894712860f9449d83550782116425d852504fe279c20c82570f5618cc49f86f91036123c400801f0b1616c422185d7110a092439a815d0e9a05fc3a5824b057625ac15e8277007609d412f81cd0aa229a200ac6f913ce106403184db058204ec3898014803f039414e89470df210643e38a8907020d54127895d127e020c0738111003e05dc2a881d3027a1f0c0b083ce81cb13b44f3810f127e1be44f3841912ba039c0bd80e4821f0e1c08f844907e628ba073c1110306078414e8947046e039c08740e583120392073c945003e1f1c4a340e5928e0f940c1810313ce19d4332851b05fe29c412f855104fe1e544c284fd1279007e4f388ff0222060c0f0801f0036204c22c8a09128e040c1f28b03070215440bb813d0df20f4c1e787c31576056409540db928a098c0ab40bb928201945c1870d05e9020625b899c80bf02044a3805f01ce1f1c4a1405f92761264000805f0b520b242c6820880bf252417c80bb010224ec24c899901b6017c094894280bf2514248889112e6128c4a4863b169624ec68e860909ce32746598a5b10660e644db8b11162625045e282c916722b2c0328b9705f60f1c0f88a73043234ac5c182910efe2b3c495805e81b72524040894701ca039c35c83e5128502ee24c893b099e24e44a1408192760be44a280810932252452388ba81030be404084e7128a266400084291165017e40b8a8700bd02064a484e705f2251406d89990b56141c25e808102da05744a183ad092204a452d88af0b8a089c0e880bb07d207220e8ca5b115e09540e886ab04de27442f188890e4621f20e8c5790bce1ff42f08277112a1c8c26b81d10f490fa61f4865c8103250c1aa84bd01ca036c17c89450b5625242738999075a144c05d86af067a179c42180810ce22922289c50705f2251427389991282085432e817b1165141e11e84bd158d12664cc86d712790c4e59c831282df2d2c2cc816e86ff12641bf450582f62664459894505f2154219ec8030f9e0cf2279c941129e2872032c06512750216042893a80b301644a544e5929618ac27241dd83ba252a080c1011295072e0e5894a8337066c4a54115822a252a276c19b129504e609c894a848309044a542d385a6252a0cfc19f129513ae3aa894a87b30f644a543998732252a274c8b1129507260e4894a836b06d44a544e791f2252a063c0c71295137640c894a89b7213c4a544cf9612252a104c20912950b7e16f894a896b) (q (ReplayFast.packedGroup 6 0xef41a48a8b001e251c0318a81026a1c2c64f8b4b12920004544894500de01d40698ad9197604bc5c1836f14962e6459c82fb10be20dc57f83a50e8220241ac824d1a36250c02580e5073e2f0c1aa8c63157203341c581690dfe03d40ee407580c224ea025c93b114a173c631804b00e900f60078947007a25145048422807b24ec395807702f616a454489b5007a024422c800f0846251a01ec93b12860d7c2d48a89136a25240528295007a0afc03f8411127602944a48943052a0d7c01e82bf0b522a244da807f01c614a4068407f92760d7c03b80a2807b250c49d803d0b522a244da8349077a003c4a38a8b0ff608641fb807f077a0d245458a89002a001c2d4821907ee137c007894707ea1b9c29487fb0d6612fc3fe84af01a20944457822b112a17143758a4c814b24ec4a18015000e16a454489b50d6614a41a483bd001e251c54587fb097e1ff4052803d04320fdc1fa86e709be01fc25780d1042222bc11588950b8a1bac52640a59276250c1af80770b522a244da80a480ff24ec1af8077015a147c0fe86f30876036a003c0071291003e4a48007001d01d62d481c901a500d64be893a805724ec22a80770e0a014403a8274801f003c0e580bd0762005454480ed127601fc5c1801516960dbc59c82fb0c761ecc4bf800f03962f0c57085a903da2a241d8811d01a6215c0cb8741127e03ac05e894919660aec304841902fe0a7c031853b1286313c1508713131e2a2c09a87b10f560d542e78123039a046c43c8541130e1d7c3a7802b006903b649e819901da044c03184a7151626140d340eb801e2a240a740dd88a2086a069c63b17062f0c125810c804f04ec01386ff0f120f140e28234817b24ec004894880ff24ec544894900120562007c00f071224fc00a86af0b5203aa007c93b071216a44a2845500ee2a24007810303c210640bf81c1148210140bd81ff02f226b2007c07f127605fc20c8389002a16a4007893d128a115403b8a890fe60d4403182bb0a7612840af88c5082211bc172841f077a0dd203fc23d127610641c4800f128a115403b8351017a011c03f827502be14ea05ec93b001e24f44a283511292002420c83890b52115403b8a890ff2223c37c853b02be104436483050d2613042ba8134801f24ec3598529128a2a241a8800f12762a242d489b5128a0d4422a807704ce0372007c9270f32003c0bd819f0d2e24fc09c893501a6153a007c93b066e2a244a485a9136a14a40ac8351045e115403b81af14be0ffc00783cf03b20ff41fc80dd0d9202f419141d9912212fc2ba81d9129503762948a8902b21acc02886c900d2067c49f84bf01b901a60488068833f05ec0b98696802b00544a140f5876e113c14440758a2209f200ac015127e01d449289468193205c4a9805b193d01d600a893f087a046c3e340159512252407a83bd0692005449e852900ea251c545829f008901d607a8063033e0a044a2893b00ee252407a83bd0692005449e807500c62a0410f826b026a1bcc1c487fb06aa2a2402d804d05de24ec4a480f51512005449e83890b1605ec06487a685df10643a980db08b2125413a845707fd0a0607a8015127a0d241de8a8b1259075e62783c2808b24ec1f2894507c60112064ca6908b223a203ac0f506920ef45458015127a14a4544829f128a16a400a893b06be01dc49e8a89136a24ec01b801d003624f429481d701a101161a1893a802b24ec00a894506be01dc12180f506920ef421e817b15122a2c1c4841900c6136c509876508ea1164135839d062e0c5429d80750652104413a8045066a032200ac0f5077a136c00a40f58546251c4a483e502360a743e0402b84be09ac49d89490056154454483b1072a10640bf80630a7611bc3d8835505020ef443c8271039a03d44d842e58a5a14ac23742e181fa0e0c2ec411d887a047c08e8707087d00ae49d800f00550b5e49d8a890591039623b8585090901d64a280750659025e04b86cb1285016620c80e512ba13f402c833884f309e44a5413f827e252a08cc119129507a60f4894a81d703ac4a5426d84da252a169c8ab12950b36531894a83fb07f44a542c19032252a15dc9c112950ae6177894a8557118c4a542919146252a146c9f91295098e24982728117022c18a42539062202412a4249928a32741e18296842732cc10942458dbe24ea045c08b076908a612287e284270e3c1df8848841b25a43c588970469049642f82fb04262ce208ec11d024a14ac17b4201804e077650d8aab0d0e08d20e2caa3141d067649e8a2f095106465c189ff005222940c8812a83272e64114417182e22d2a0aac355006202920a8c41907b1035e20c893b11de26cc14840978d6616a40e589491276250c38882630be616ec1468425000228ba02ac41915420b0435985a90396111434f86a3036a279c20c84650972077420988870bd610c403684d90402213447589568083250c1f28a14807325040b9820d1291005620c87f31512071400a401f927601ac0388a47128e25241f2803907060e0431c813d0f2a24f400f8041032500e652387c7128d00d664e80851706318c6598d1d0c122d2c44785a906de1cbc2508acb0d5e22a449f8b99149602fc2718837114a035c562884919762bac1cf818105da00e4129819d155900be4a3894907ce04141d5826b0522) (ReplayFast.packedGroup 6 0x24ec025843d02e6085403284e708a622cc198894709f606b2029c94500ee08240b04041809624ec4a480390b161f2a01cc93b000e012c49e82c90cb2051c09f80a7128900d60038cda8013036447d40079286012c49d80071282019410a894902e6002432e8035025a01ac31683e501ba08ec020835505d10026025893b0012001c4a08041006a25241c08001042a00e416b893d097e1fec0b9865d053608f4447831b095e29d455286b91286097c0854041800e25044a480570f2224ec02580071282019410a803502e61974035862d036e0cdc2a54035806a1f640044035809624ec4a380071282085400482d7129205cc32e823d00c604b401a826d128a014c42980830b3500d601a804080c7012c00482d7127a00040f440538fba0022020c93b0096001c4a0800905ae24f43fd821500720a3444789bf09620aec03187e9098607d42234035809624ec0038941042a05cc2d682068013252449d804b006a25141d88113000e25040328173042a0b2450e80090b1619742d68147103e08f411d80410fbe0d844a1829d00a600d40a7894480a7251c1f2822f05d218b403584f30202097c44880530fe90106025893b000e0b243fb893c806b012c49d8035000e044c164892d127900d64a1893b00960e24003894100ca05cc10a8949052a00d44a3804105c60f7c05884dd0832134a089c949009624ec00382c9127a044c3898715128205cc10a865d047a13842614113809625040b98204821f079c31640419276012c4a0821500ca05cc2268a1d042e19740a3823106ce004c1a24035927601dc01a804082170b3c392410192920f944f640f5955a02e2062c93b009605cc10a8065072e03d435c40b9993e2b144c18200808324ec0258173042a01940208a8e8163012c49d835f0e621cea025c0b1127e012c36b893c809724ec02589490226031405c88bb12b6028c08089448173250c49d893f1292012c10a80c50226043c43d80b901621be4273812910e212b4258858d111e0a6c0858b1d03ee22f2062c93b1292012c0a3827f042a24fc0fd80c48227133c49f410f927624fc02f82991521037649d836501b9042e56384bd13090426262872d158d040608c804a81eb24ec10a806507460e840d540c5927e132425588470555015e49d821502fa05141034027959a2ab40134017927625141af8077129211541f280570585004e49d8013002e05f427940b5927625244a28215030d02c605884eb128902c64a4893b00960d444cc83890b860cfc08580a3016225dc49e40b1926a02d4058862f129d02b649d828d12cd024668d81dc809724ec0258b97018a060c5c18091106e2ae42074091927603140c18941015a25240488945009624f446c8acb178624fc18f8ab906f203d421e84e7141211b4160867c81eb059c0408a9a818b012c52b80c50c762d2c5cb8245157d031649d893f015a012c49e88d915962f0c18f860d157205ba056c93f128210f4056894709ce02444a283d1116502b60428941012225140568949018a250a076c3f308f503162d4893f14ce001c057c93b08e2139c4ea888f092204dc3ff40ad8122251449f84e7128210f4025893d129202b44a1893b02660f9c082822106aa0a74238803b120622cc47087a304ca246408480c50752116448d40ad9276250449f8091128a2e0c4a4805b1786012c565855705ea2ce41638353193a02bc5708585050e318c003893d11b2336c21e84e7172e020455c8af90ba203b41aa8471019a22cc54d8d1d150e26ac3818acd01ca2804056818081db24ec4a08091128a2e0c4a4805b1786012c565855705ea0d4c64e80af15c216141438c63127a23640038cdb172e31340c8848514020f24075c2ed148e0602056c00719b60bb2048c949128624ec048893f128210f427380ad13fa2664003829d13d102b649d893f0122012c49e8941000e10f44a38943053a02b43ca80d1047e11c4080886c81a30b844a340ad9276251c4a1893f0122044422a804b00ee24f44a08351087a139c35785a9014202b42d0858d03f2068c28f800516390246025893d128202440688947128624ec0038283017a16bc1b4837706a224fc21e84e7053a2754134807f018e1abc2c3888f10ee2c7418c84890dda04dc2f887a50f6e249a068c091081a24fa048c04b127a250416f8090817b24ec1a88afd02ca1c3a052c79f0f3a266457e407f92761e5403f40a39276004400b82ad12b1024649f843d09ce1abc239858d0102068c04884bd085609cc4c282cd039e247413b872703e62372048c93b111e058c4a1829d0252031c0f584b080ff24ec003829d1432101a03ec8010a0212d421b84bb0339012e49d894100960d4449f84b500ee24ec400893f0a021ac421e84bf0482074c2a1404b928a18cc49f403d9276089c10a837c801f2b2c4544007800e003c1518946802b32cc12a825d0151001e49d8949001201fc49d8c4f0e56001c00a863b007a24f446c843d127e138c565807d077a0d24545800f128e018c54081350e16327c5a5894900022a244a2806f00ea034c5cc8b8317862ce44a1812f06de292c17d885f106e2bfc1d2874110120d641268d1b009603941cf8cb3087a2e643958b83127e24ec30988d909c62ae41c58373021d01fe659893b189e1cac00380150c7600f449e88d9087a24fc2718acb00fa)))) (q (q (ReplayFast.packedGroup 6 0x1dc1a88273145e111421984b9034200f453586c909a601a40838559000a0e6a07dc2db1275035e49d804b1292162c4a088010029032620c84f704f2158422f813480c732cc06b8849056a331c07d8cc8806f012c49d89490b16250403185a9006d018e025893b003600644a4858b1282016c4a2835107e2264c4a140379286012c49d89490b16250402d894500ee0d4401b8b0b009600d449d89490b162f0c0c18b8301d62ce417d82f5128200a456482c712fe2b840cb801b003a212c55c82b500c61d04001894700b6327c65985c90ca203240eb884904dd03ee195893a81db12145238c9f025503ae4a1894908021c6206ec9410892149452a40d7887a12141dc80b281830ef439440b3989e2b6204cc93b070a062451f8638805324ec0038939128500560038015128e2524153893d06da291c24e8944802b00a43958949002a0e1449e841911de02cc4a240298096001c49d8949002a0e0c1c08385127a20fc4cc802914620a942a880c1119100a60258007127600d449e836d12920a9c24e8945193a00e45e18ab9081e2b2c2ab8777170625fc57081971272313441888d9045200a41e1828709c634ac00a83851672016c5a5863b01322b642ea838b17321abc08440c1883226ca029c10d02e2093a00ac007129224f400a894506da0a9c24e4015800e00d449d894900722f0c56585571572103c3bb8717127a23640608b3900b6168c5a58ae10c760e940ea8741002a0b7c5238939193a34746268085078602641438ad9135612145008080802b001c025893b129200e45e18ab9127a030459c805b0c7607545a584e301ae327458a830d08da21e41ca8b830132014c5cc804b127600d40238949127a291c4a388fb00722f0c5658ab911b2155c20787770b462b8442b8d1d0e2e0e943a0805b0c762d2c07989430c26005206bca47009624ec01a894900722f0c5658ab9127a23642ab840f0eee030459c85a315c21c5c1d2805b0c7607543a08b4b09c6347406b8b830132161414389ab052e2804040813b01e6014c5cc40159a56005206bc3d10729030649d8ab9129208a401c8bc3127a236456580c1000e012c49d893d129228c4153836d05be2c542ff846d062203ec0ba83cb1301030664e80c10052014c0c940c18182291c4a340c1927602144a4803917862ae42078acb0aae1ddc5c1897f15c2065c3a08a471a3a001c49d804b12920f9c11782a7127a0db402386b90ac60ff4695889f014102a606b804a80db161403640a18b0a01b204fca010101026e51c804a80db00d41438297015100ae5c1894900b618ec5a581cb1786014c069810d1292016c05e8b4b048a32740158b4b17060dbc52581cb17862b84097830114ae02fc3a0806d07860a1c04d809701a5026e01a8c9d15b2121450083c9010300d4075407d806a2b643a78aad139a291c0c0406d80da16a4447830905ce0542036c93b000e313449c893c8083001c49d8949054e2864025893b12920d4422a806d1292015c2d4827f0856010449e804f05ce017c0a684a080db0794138405f927610641a882770de213643dc892704d2250a02bc93b009625040b984f2809f10642d4806d029a1282020c949000e24ec153835114f500ae49d804b000e01044a0843d1292014c4a283510102015c1c283af07e60d74042805f00fa1a5c517893d00de00ac0258941087a0abc3c885510cae274a015c04910c600ac49d804b127a0db41178401009e0ac409e83d50ace070c06083dd013500ae2d480a10056001425040499276012c02089411292014c4a2843d00fa1a5c02b83f306ba28bc49e8351010a01bc040805f08aa01dc27386f901ba03c4158824310e609fc0248273085613fc18287a1013e057c01540dd9276012c020894100a6251421e807d00ae0d7437c808500ee02042738ac701da03742c6888f014213fc40187270e3e193c0e8810e80fb24ec0258053010201044a28057010a017c22a835d1282252421e84e702160abc03e806f0f220ac407b80ed03ce163427f864e8217012c49d800700a6251402b808106a20fcc02f835d12920cf450c80dd056209fc423843681bb015c1ae804112822b1c07684bd09fe10da02fc93b00be0baa05ec93b04f6012a02bc93b0082250402984e700ae127c4cc808110ce250a02bc93b00960104029808108b225141a88941087a139c05e804b052201044a0836906ee014c04089451292139c06e893d0df201bc02b858d0b52223c2458b1d058a218205ec98b02221a5c550868900ee1e64337831d04ce089c11686c900a2040c48f4057800e012c37c80a309ce03c409e8791017a0f3c240863f00ad037614886d6812b050404a813c81b325044a2894701b202b44a4894509ce10f44a383af01661b5c49e40d992822524273843d075e02cc49e8aa102f2131c3f286ee8167001c49d82a714f20b7c4c540af800e24ec05183510f2209c4059849c810302044a3407d80fa24f2040c88f0b1a0ebc020894109ce22f404084ee80a7001c02980411282252405785a9128102be53380af128502c6119804a814f250421e864708ca047c1f9880680a7279c029406397060aa202bc89110a9014e020894100a60e1437c84c480a710f427388b3128e1f1c4a14041809624ec0b984e7129200e402085ad143a1f1421e868d0b661a2c2da81bb00a6) (q (ReplayFast.packedGroup 6 0x1c49d8949054e170c025893b12922ba420c8025128e0ebc006899907fe1414246849e801b001c49d89490022003402b8015000a010c02a83510cd601dc028802d0156038443182a70b862f0c5a5802b0f0a18ec125887515c21ef41d28b3900360074425802915922ae44d385631966089402d804e80ab2524006801100ae00e41b18025128e281c4a24039804a251c01c814f128900e649d8039002a08541a8807700a100e6025893b002a011c4a086b302ee00e2020c035128e045c566837101da09ba01cc04b127600d45e18039000a2d2c3c28b8312fe2b840cb84e3002a006c00e884b12f218ec0128d1b128e01544a28c9f06a201dc0148ac900822ae40288b99017e20141108741150e2ce442b80f304aa16144d580b9189e0e2a02ac0251282291c4a34039800a295a015c00514ad00560158015128a00944a38a47128100560428007127600ac4a48351054e29ec5648005170600e402a8b4b17860c4c1e387b5032e25fc570801480b724ec1a88cc708820c2c1ed40158056250400285a919660054359804f05ce203a02ac0071276012c4a482a70ac60d4443180771432202c11182210fc2143c1f081df0aa2054c0d9404f806a00944a38a47193e1d0440b826f1092313c1e14041928200540128947081a037201cc00701462522015c025128e250c0158949148e001c025893b06aa09641498563042a251405a80770146057402d81850a7a2832015c02b159200de025893b000e00d45e28065170600145a5836f0f6a25fc5708943189e02243098173004a252450e82d90026051c189840304a60924137402b92760b2402540258096001c49d800516962524153802512822f141648ae90026019410a817300722b2459c8b83143a049432e80bb103e158c0f8831314e60a6c1178147032e08f411d84cb0e820b9c3c68945193a32cc23584190c1200ac020806b0316133401b8891157900de01a80651706252401c863b0d7204041d18c4d1a3a0f0c01b4041800e24ec025800512920a9c0128941178a01940b98a1d042a197457482c9159207c45c183130476207c1178563099602ec09281970e82004c0a3878d128a3274015818b016100de178879a805724ec0a38639079a34ac03580c51a3a0282012c93b004a0d544a14025804a251400a8005012e02140038035000a2d2c4a48025128a045452b87bd0f0a18ec125887517862b841d28029159232cc5238d1d0c1232745c183130e82205c4d58037000e2e0c012894513ce10644a48115178616a431d80150d660a9c086802b014e0cf44d240378b0a0a5c50082030101009649d801512920a9c1a8802507020be4130825b083201dc22a804d0642279c32a402592760d4400a80050d6616a41738949054e00944f380410a4a148401b8985024e0d242b48055067a13a2020c007127600144a480250052279c08a801506a216a43598195084a089c472845501361b24083804f082a1ebc27285530872033a01bc0150a4a14845178453130a10e43c18419093d0096025893b06a22524012808508aa0792012c93b009600544a482a7006e016c1a885a90d6601dc22a8085004a00540028711010a001400a852508321acc517842b00821bdc4008870804b10941138b0b004a0ffc043405b800e24ec2e182fd129d00de49d804b129200a402d83510b52005435982a700ee1154034893b0096115403b8015006e018c04a8a2f14d6041c20a4095927600542928521130a115403b8005129206d420c85a90d660a9c0318a2f082a1624083809b042a11141bb80ad09a2119c2f286e90a7217c423f8a4280d306540318069009624ec0ca822714d6014418186c9020e040c2a8819f01c6105413f833d04c501a6212821502e624ec4a2845500ee0d4458c4037802a14942908985000a252420c85a90d660a9c0b68037015a13dc29a84d114fa18da031c93b000a252420c8351002a1acc1538127083a1bdc02081b110e1016e00a893b0832099c1a8807708aa28140af899904ad00de49d894906a216a400a86b3054e1cac0ab816d085a02b419e8864800b012c49d8949000a162c4a0805b08020a9c01b404d835224ea01bc04b000e24ec0788945143202541e74005800e012c49d8037128e060c4a480eb0b16250402d894500ee0d440148015054e16a406b8419075e00141bb8363015a2864051833b093e04f422c854d00c619c4034880f107a06340f082d51286013428240699276012c01a8cb3129203ac2c5894100b6327c5e1818317062ce417d82f500522b24163897f15c2065c06c80bf0e82205c0eb884904dd018e49d804b128e0ebc20c8941093e116423081b50b521acc21281d301920c1c53586c3020e12940ed834e800b24ec02580351292162c5e18183170603ac59c82fb05ea25040148ac9058e25fc570819700b6005435980d9017e1d045cc89470832035c55c85a9006e346c64f89451966138c0eb824d135603ec4fe806314020774002845f00d2012c49d81831292162c4a0805b128a10644a380fb13fa05ec06b8015005200dc002845f0106166c00083af0cd2116441e845701d2250a034c9dd197602cc54385d115be2b7429784251276106437b83af0cd211644fe817b128a01dc1a8822700d2036c4a14005809624ec1d784190cd211644fe817b12821acc06084610b52) (ReplayFast.packedGroup 6 0x44a38943053a03441f28269102208fa000c943002a0044042800d0026001401a802d17321b540118b4b06de292c0018ac90f6a20dc57f892b127a12fc3598801129200ac6598c9f128a00dc5e180bf0b0a093400b80d30b522b3438180e5197628041e48001044e11f420e86f3037a313c17981dd1a36223c17389bf00bd00060098023000624f43888085001a00540088013009624ec0028035128a01dc001893d004625240168037002e24bc00d8c9f16962b243da8bc3017e0dbc5258b99106e2bfc0698acd01ca1b544958585049a28041e48cb30e0632ec25f86b3100228bc62780010de615440de823705e6024200dc013009624ec0168003127a25244a28037002e16a4359802b00ee0d4401e819f02aa014411b8044802f24ec4a280771075000e025893b12922514037800302ea1e441a88017128e01342a889430062257a00bc3af1276012c001817b129200ac29f8459128a01dc1a8894301fe09fc0bc8427009d000e02580851276000c021894500ee005c00d85310089005e00a80850022003401a80430006251c68d894300460ebc20c81c70a1a00b45cc86d516960dbc5258bc315c224ac6598c9f041e24c440b89ab189e29bc51288491402005c59c80d303da009a00bc04b002624ec4a4802b128a220c0394003809624ec0428949128a01bc0018791009a11545818271128624ec4a2807706a200c4134801713e5000e001893b009602144a2845501ee03f44a483831276251422a894900ee0d444a183e504d203340454003808600740018011002a00d40168b990daa008c5a5836f14962f0c570892b193e295c05f8585049a251c6598419038e1944424826e803b004400a8035127602140258d1b005a2e6436a802316960dbc525804317862b844958c9f14ae02fc2c2824d1356251c4a28045044203e4695801d051d01160088015010a003400280350026008c4478d1b005a2e6436a8b4b06de292c5e18ae11256327c52b80bf0b0a09344d589471966034c566870301ca32ec50081dd13ba331c664880f0f7e1ee439780468047250c008804b127625242c5802d1786011405f8023120a2512011cb390b95007601a8cb3003a008c41e886b0241011649d8011002a003401a804b005a2e6436a89490b162f0c1938ae11256327c2c2824d1286313c02288a5042609ba027c273002610645504043800e012c49d8949128a028c0378060805b24ec0098945087a139c1a886f9008200b405240418096001431e84f9009100de49d8347006d00e600a8011009624ec5cc8b39058e20dc05f8ad71786162c04e402b800a004c015804100721acc25f8043111e10bc40086f90832023c39a842b037a230c250402b9276012c009801100822b242ab82f50e2e00e435984bf0b162f0c55c8943111e050c0278ae11256004c0258011001a24ec44780291572162c5e18041159200e464f8363100210640158c4f008a251c02980bf0b0a22941268035042609ba029c1ef081217da027c011002624ec002855705ea292c4bf83a702960122020c013000a001c49d803900522514400807706a20d8c49686f912ee28b420d80b70a6e074a01cc0071276012c0148945127a01bc0518075178600e459c863b00822ae40ea404192860044003893b010a004c0258029128a24f403780a300ea2f0c565855705ea00e459c85cb06a6327c4bf8ae10b0a0934020804306a20a74094826900fe031c4478927169634ac02780d309ce1abc45a82b30a0619043d287a106321bb427c88ae809f0034002803519662b343818213197628041e4820d13ba33243df8c4f05e5010602580070052251449e806f014601d45e180391672172c0204047927600d40068b991a36251c31d8b39127a236456589db189e2ae457c88a500a603d2020c00d0022004c4a38acb0aae0bd44bf8ae106a618ec59c897b017e2b8c0208af9021900e6042804b127600a44a2807706a2088401c896502ea03e4441828e808716a40094029802600a41b18a06807324ec025822100ee01bc0574037800e24ec0c7835500ee0ffc01883d68053250c042893b0026004401489470072007c5a5836f1496279c09484b108321be4438829d017a32741f38d1d033600dc5e18a571a562b8405f835300d9007e009829d13ce0d8c00f840b015100e649d80130022279c68e894700522ce417d82f51496066c37c84191786172c57080bf06a6250c14e83e5025212c443887b11a5600dc0508c9d01a209a40a480e6806f001449d80130f561be444785a906ee34dc43784a30d6a294c25082bd07221f1a016c013000a1abc27380490b1a06940df402b8026001449e84bf0d5e01242c681b9057100a600280130d5e1244024401380262522012c50108b9004e003804b127600944a08173002628740a3840312850096025893b128a25040b9821504160b24103865d127a16b411e888f1002024a00ac4e3009500460428b82801b318c002c04b127600141648ac9006e2502002c025128e00145238944800b001c49d8949054e170c025893b000e00540238005007225241538a1905f2015c1b181d306a201dc0284005800e24ec0028b4b00722524153835114f62b243da87bd078e02145c1897f001a07c41d28b3900ee286465980150ac6028c2e1886300ae1a3c0f68051043a089402d804e801b))) (q (ReplayFast.packedGroup 5 0x202c3c8893b0abe00fa006c0851276251c11081050c9203bc03d88710f42200c0194005810a003401a8005002600040698acd0e0603945008080802b00d40088015000a004c042893b0002012c00480170d5e2e64007893d11b22b2c01584191a3a000c64e8bc316960dbc52b8353000e25fc5708585050e26ac30489e70cc619d41c2863b15720914086870305162adc4a18b39092e1b2c0174017806a004400080090056002c00c800f1a3a000c64e8bc316960dbc52b8353000e25fc5708585050e26ac01a8013000218ec5a58c9d002e1214500808080330004009867708321be44f3843d10da1634165823907821fb42d48858802f00140088bc30e060914086400b802200d400080091a3a000c64e8bc316960dbc0058a5706a6001c4bf8ae10b0a0a1c4d58035001a00040098943189e0b444528ac5090a2804040400f8022001449d8001006a0214009800d0012223c20c86f91a3a000c64e8bc316960dbc0058a5706a6001c4bf8ae10b0a0a1c4d5802b0c12279c4a38801097e1acc4bb881b0e6a01244a18c4f05a21df41aa88a50faa2b1401d828b01a62ab2005c011010a00d449d800d002600040048b4b06de001c0018c9d17863474142800b0196037c49e8ac9056e22a45cc832706a62b842c28ab9050e1cfc4d58acd01ca280444785a9189e296403e400b802200d40008005002624ec042804b0036019c3d88071004200245a5800b0056001c4a3822f000632745e1860913ce3474659800f15c224ac2c28953052e26ac5008d2b0df2106425884d90f42200c49e80410186091c00c808101aa1c0c1a5808d01a5003e0088b4b06de292c4bf8017001d006e49d804b0002078c00d8879010624f4400837a80370b7449d401980022b84495806c801334ac008800d0002006c59c82fb05ea1c5c0038003193a2f0c4f38d1d128e313c452833315c224ac00e800901422b1400c8a2a8013003400088a5000632745e18d1d128e007400480a0803b00440098001006a327430489e719660ccc40b8ae11356092404f401b8002012c042893b0832279c4a38221020a0f9c099894306aa0a7400f8903007601744914017800220040124007800e2b2c37c8013000a00040148058800f004400080051276004c0428bc313ce251c0038017000a000400984910d5e012200bc0bf115204cc01586f90832016449e894302620a74481809902b62432003c0010026001401c84910d5e0122001c9491276001c000894712860a74068802b002e004c000829d04fe000c169816a802f039c1a087b1100600044f384b08007004c000829d13ce10644c282d3093d000649d89451292) (q (ReplayFast.packedGroup 2 0x4c01a8009002e1abc68e8003193a2f0c5a5836f14ae0d4c003897f15c2161414389ab000900360088001006a004c00a817b0012005c357823d0016003c20c86f91a3a000c64e8bc316960dbc52b8353000e25fc5708585050e26ac002804b12760214000894716061ebc49e89e707ce232400683810706) (ReplayFast.packedGroup 1 0x6004c52380008007004c00081cb129224ec000800313ce002c3d7800d08b2001421a80791076250a002c0110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x480008090000000a0001000000004040040084000000020000004000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x480008090000000a0001000000004040040084000000020000004000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x480008090000000a0001000000004040040084000000020000004000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 53, 86, 91, 102, 114, 122, 156, 173, 175, 204, 207, 215, 231, 234] 0x480008090000000a0001000000004040040084000000020000004000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j14.mp hpred)
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
    exact (j13.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j12.mpr trivial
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

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1d21c434865) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x120890)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x12222408809)) (.fork (leaf 0x1a228448889) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1308b0)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1021e43b859) (leaf 0x1458da))) (.fork (.fork (leaf 0x105145) (leaf 0xe5dc4250)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba354668c5)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762726c)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x10716d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd8daa248)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xda19426845)) (.fork (leaf 0x1722644a889) (leaf 0x15587a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x10ce12266)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1f63cc758db)) (.fork (leaf 0x18628c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xba14426845) (leaf 0xf3de0258)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xb956b236)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x126645274)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(bitC h 53 0 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 26 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(inc h 19 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 33 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f63ac718ab)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd159b244)) (leaf 0x1822c457831))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x7a0d416825)) (.fork (leaf 0x1aa2d44e895) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x106e06262)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x102a03) (leaf 0x1478de))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x12a8a4)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xb155b2b4)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x11ee36270)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xdf5b736c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a2544681d) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x11161b434)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x6604c)) (.fork (leaf 0x19a2744688b) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xfb5ef3dc)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x11e88c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13d84a)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 9 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 0 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 31 5 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 27 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c64869)) (.fork (leaf 0x1d61b43584b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcd593242)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc214426811) (leaf 0x103e00260)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x14d693524))) (.fork (.fork (leaf 0xa212423809) (leaf 0x129822)) (leaf 0x1f62ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11ae2e26e)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1de1bc3584f) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xdc5b1360)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xd219c32863)) (.fork (leaf 0x1762744d88b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x134838)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x19623445883) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf7de825a)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x11d80a)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12a64d276)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 23 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xe21b43284d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd55a3246)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1622b41882d)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x153876))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x109e0c416)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1021fc3783f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x12b8a6)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xb5563234)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x10218428821) (leaf 0x122e3e272)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1ea1d432855) (leaf 0x148689288))) (.fork (.fork (leaf 0xca13424845) (leaf 0xe25bd24e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1de39c578a7)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x114621440)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2444788b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xfedf625e)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x11f88e)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13e8cc)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 14 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 28 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 22 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d239c728a9)) (.fork (leaf 0x1d21a432849) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcb58f240)) (leaf 0x3b8580af1542984702e))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x7a0b40e80d)) (.fork (leaf 0x16625449883) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x102dfe260)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1021e42c839) (leaf 0x14c691520))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xe6dc638a)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1f63ac6d8cb)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xfe1bc35867) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdb5af24a)) (leaf 0x17a2d459835))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xba16c2684b)) (.fork (leaf 0x1b22e44c889) (leaf 0x185703604))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10de14266)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x15226444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xda1442680d) (leaf 0xf5de4258)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xbc5712e0)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x128649276)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 7 6 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(prev h 15 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 26 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 34 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1f63ac658ab)) (.fork (leaf 0xda1ac3282d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x123816)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xee19c1b827)) (.fork (leaf 0x16e2644b893) (leaf 0x152874))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x108e0a264)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1021f43685d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee5d5254)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb355f2bc)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x1398c2)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023c4768e9)) (.fork (leaf 0xfa1d432855) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe05b9370)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x2bf))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11361f26a)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x72064)) (.fork (leaf 0x19a2b44e88d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xfcdf225c)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc3d802fe)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x13065927a)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 28 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 5 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 36 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1d61bc3584b) (leaf 0x140850))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xcf597242)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x13a2540e815)) (.fork (leaf 0x1aa2744a893) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x107151) (leaf 0x105603262)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd212422809) (leaf 0xea5cd252)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1de3ac738e3)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x10815d) (leaf 0x138840)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3945686d)) (.fork (leaf 0xfe1bc2782f) (leaf 0x144681286))) (.fork (.fork (leaf 0x9611421803) (leaf 0x12681c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023e440879)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x110619430)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x87)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12e82c)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xde1a433827) (leaf 0x12c651278)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 16 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 27 4 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1da1b43284d) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x124818)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1422644b889) (leaf 0x154878))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x10ae0e41a)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x14622c41803) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xf1ddc256)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x11b806)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xce19431823) (leaf 0x124e42274)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xe3dc037e)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1de3ac578ab)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x115623444)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x11620c05803)) (.fork (leaf 0x1a224447889) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xffdf825e)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xc758730c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x133e6027c)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(prev h 25 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 18 6 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 33 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 37 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf21a432829) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xca58d240)) (leaf 0x3b85f0b015e2984702e))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x15222414809)) (.fork (leaf 0x340580a012223846010) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1025fd260)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x1021e43a869) (leaf 0x14be9051e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe65c5388)) (leaf 0x1f62fc5d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1ee39c6b8c7)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x117e2826c)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1da3ac728ad)) (.fork (leaf 0xe21bc3384f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd9dac248)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xde19c27847)) (.fork (leaf 0x1722844c889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x10d613266)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15224444809) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xda1742884d) (leaf 0xf4de2258)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xba56d236)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x13b846)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 7 4 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 23 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 26 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1d638c6586b)) (.fork (leaf 0xfa1b435865) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xd259d338)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x15a29416825)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x10760740c)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021f43d875) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xed5d3254)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xb255d2b8)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x11fe38270)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1de39c5786f)) (.fork (leaf 0xf21d432835) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdfdb836e)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1ba3544e895)) (.fork (leaf 0x1ba2744a81d) (leaf 0x2bb))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x111e1c436)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x6a054)) (.fork (leaf 0x15a2744888d) (leaf 0x14c868))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xfbdf03de)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc357f23c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x12f65727a)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 9 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 31 7 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 21 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 36 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3ac718ab)) (.fork (leaf 0x1d61bc35863) (leaf 0x13866927e))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xce595242)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x7a0d40e815)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x150870))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x131832)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1468dc))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe95cb252)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1da3ac728e3)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x11be3026e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da394668ad)) (.fork (leaf 0xde19c2782f) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xdcdb2362)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xde1ac33863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x10fe18268)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x85)) (.fork (leaf 0x19623c45883) (leaf 0x14b866))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf8dea25a)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbf57723a)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x13c8c8)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 16 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 27 3 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xfa1b43282d) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd5da4346)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x720dc1a833)) (.fork (leaf 0x10d197) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x10a60d418)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xf0dda256)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0xb6565234)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13a844)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f63cc698b3)) (.fork (leaf 0xf21dc33837) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca15426845) (leaf 0xe2dbe37a)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1622bc568ab)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x114e22442)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x14224447889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xff5f725e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc6d8623e)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x13365f27c)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 1 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 22 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 6 4 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e23a473869)) (.fork (leaf 0x1d61bc3686b) (leaf 0x13766727e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x121812)) (leaf 0x2f8580af1542984702e))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xda1341680d)) (.fork (leaf 0x16625c49883) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1035ff260)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xfa1ec3585b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x107147) (leaf 0xe7dc8250)) (leaf 0x1f62ec5983b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1378be)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac6686d)) (.fork (leaf 0xfe1bc3584f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdbdb035e)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xba16c2a853)) (.fork (leaf 0x1762744d893) (leaf 0x1568fc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x10e615266)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1922a444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d8aa)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xbd5732e4)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12964b276)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 26 7 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 3 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f63ac5586b)) (.fork (leaf 0xda1ac2682d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd45a1246)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x10960b414)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1021fc3d877) (leaf 0x1488e0))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xeedd63aa)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb4561234)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x121e3c272)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0xfa1d42a835) (leaf 0x1448d8))) (.fork (.fork (leaf 0xca15422843) (leaf 0xe0dba372)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x1da394568a5)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x113e2043e)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2744680d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12f82e)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0xc4d82302)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x13165b27a)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 1 2 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(prev h 28 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 5 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 36 7 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x1d61ac3182b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x122894)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2744c895) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb615429813) (leaf 0x105e04406)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1f61ec3583b) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xeb5cf252)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1f63cc758e3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x11de34270)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e23bc758af)) (.fork (leaf 0x1021c437869) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xdedb624c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc4087f)) (.fork (leaf 0x17a2744d81d) (leaf 0x2b3))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x110e1a432)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x5602c)) (.fork (leaf 0x19a2444688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xfadee25c)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc157b2f4)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x12d653278)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 16 7 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 27 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 4 7 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 35 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1da1b42682d) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd7da8248)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x20230440841)) (.fork (leaf 0x1b22644b889) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1338b6)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14624c41803) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x12c828)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb8569236)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xd619431823) (leaf 0x125643484)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x106a0b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x128820)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1ee3cc5b8b3)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1368bc)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x14620c11803)) (.fork (leaf 0x1a224446889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1005f93f0)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xc8589310)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13466127c)) (leaf 0x3d8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 33 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(prev h 6 7 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf21a432849) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc9d8c240)) (leaf 0x3b85f0af1542984702e))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1322240c809)) (.fork (leaf 0x1a22c448889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc214427811) (leaf 0x101dfc260)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1021e43b839) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xe65c5250)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1ea3946a8c5)) (leaf 0x16629451883)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x11762744c)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1da3ac728cd)) (.fork (leaf 0xe21bc3584f) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xd95ab248)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xea1942a845)) (.fork (leaf 0x1b22644a889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x10ce12422)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f63cc758bb)) (.fork (leaf 0x13224444809) (leaf 0x14a864))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xf45e1258)) (leaf 0x1a631c61883))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb9d6c236)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x126e46274)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 7 3 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 81 [82, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 29 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 26 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 19 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 33 7 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f63ac7186b)) (.fork (leaf 0xe21b435865) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xd1d9c244)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xda19416825)) (.fork (leaf 0x1aa2744a815) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x101153) (leaf 0x107607262)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x104a07) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xecdd2254)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xb1d5c2b6)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x11f637270)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1fe3bc758af)) (.fork (leaf 0xf21d432855) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1da3345688d)) (.fork (leaf 0x17a2744a81d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x111e1c268)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x6704e)) (.fork (leaf 0x19a2b44688b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xfbdf025c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc2d7e23c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x13d8ca)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 9 5 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 0 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 31 6 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 27 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x1d61b43582b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xcdd94242)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xde13c1780f)) (.fork (leaf 0x1a62cc49883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xe214426811) (leaf 0x103e003fe)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ea3cc72875)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14685c))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1f63cc6d8d3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x11b62f26e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xfe1bc3384f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xdcdb224a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xda1ac32863)) (.fork (leaf 0x1b62744d88b) (leaf 0x15787e))) (.fork (.fork (leaf 0x102159) (leaf 0x1348b8)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x5)) (.fork (leaf 0x13623c45883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf85e925a)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x11d88a)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13c848)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 23 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xe21b43282d) (leaf 0x13d673282))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd5da4246)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1622bc1882f)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x10a60d264)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023e47a8b9)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xf05d9256)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb5d64234)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x12363f272)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1f63d4798b3)) (.fork (leaf 0x1ea1d432835) (leaf 0x148689510))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1ee39c5b8a7)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x114e2226a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x640a813024043084)) (.fork (leaf 0x12223c46889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfedf63ea)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xc658523e)) (leaf 0x17e2c4578ab)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 1 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 121 [122, 125, 89] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 28 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 22 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 6 3 (by decide))⟩,(up h 87 [88, 85, 95] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d239c72869)) (.fork (leaf 0x1d21a432829) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcbd9031e)) (leaf 0x3b85f0b015e2a85302e))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0xba1340e80d)) (.fork (leaf 0x13625c49883) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x102dfe3fa)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xe75c738c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x1b235c6a8d3)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0xde1ac3384f) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x15687c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x10de14426)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x10ea1b)) (.fork (leaf 0x19226444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x12d82a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xbcd722e2)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x128e4a276)) (leaf 0x2023846f8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 23 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 3 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 34 4 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1f63ac6586b)) (.fork (leaf 0xfa1b43582d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x123896)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ae2644b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x10960b264)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x148860))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xee5d53a8)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x11a804)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x12163b272)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x2023c4748b1)) (.fork (leaf 0xfa1d432835) (leaf 0x144858))) (.fork (.fork (leaf 0xca13422843) (leaf 0xe0dba24c)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x63e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x113e2026a)) (leaf 0x1be35c63897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x79072)) (.fork (leaf 0x15a2744680d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xfcdf23e2)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xc4581300)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x130e5a27a)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 25 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(finish h)⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 21 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 5 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 36 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x122814)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea1541a815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb615429843) (leaf 0x105e04262)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1f61ec3585b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb214424809) (leaf 0xeadce252)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3cc738e3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1388c0)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x108a0f) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa611421803) (leaf 0x12689c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023f44087d)) (.fork (leaf 0x13a26c4a81d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x110e1a268)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x4e01c)) (.fork (leaf 0x13a2444688b) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12e8ac)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc0d7a2f2)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x12ce52278)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 27 5 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 35 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0xfa1b42682d) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x124898)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1722dc1c837)) (.fork (leaf 0x1722644b889) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x133836)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x18622c41803) (leaf 0x159eac292))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xf25dd256)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0xb7d68236)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xd619431843) (leaf 0x125643274)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x101177) (leaf 0x14968b514))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xe45c124e)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ea3cc5a8b3)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x13683c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x12620c09803)) (.fork (leaf 0x14224446889) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xffdf83ee)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xf60f41d833) (leaf 0xc7d8830e)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x133e604be)) (leaf 0x3d8770e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 18 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 22 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 37 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d239c728c9)) (.fork (leaf 0x1d21e434865) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xcad8e240)) (leaf 0x3b85f0b015e2a84702e))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x19222424809)) (.fork (leaf 0x12e25449883) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1025fd3f8)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1021e43a859) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe6dc6250)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1da3ac668cb)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x11862926c)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1fa3b4758cd)) (.fork (leaf 0xe21bc2782f) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12581a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xa213c2684b)) (.fork (leaf 0x1b22844c889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x10d613424)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x19224444809) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf55e3258)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbbd702de)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13b8c6)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 7 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(prev h 23 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 19 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d638c5586b)) (.fork (leaf 0xda1ac3284d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xd2d9e33a)) (leaf 0x1e22c457831))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xea1941a825)) (.fork (leaf 0x10e195) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xea15429845) (leaf 0x1328b4)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1021f43d83d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xeddd4254)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb2d5e2ba)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x139842)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x2023c4778b1)) (.fork (leaf 0xf21d42a835) (leaf 0x146685286))) (.fork (.fork (leaf 0xca12422843) (leaf 0xe05b924c)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x2bd))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1358ba)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x6b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xfc5f13e0)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xc357f2fc)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12fe5827a)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 5 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 36 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f63b47586b)) (.fork (leaf 0x1d61ec3786b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xced96242)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xba1540e815)) (.fork (leaf 0x13a2644a893) (leaf 0x1508f0))) (.fork (.fork (leaf 0x104151) (leaf 0x1318b2)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3cc6a875)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe9dcc252)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1ea3cc728e3)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x10615d) (leaf 0x11c63126e)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3946686d)) (.fork (leaf 0x1de1bc3384f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xdd5b324a)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023c440871)) (.fork (leaf 0x1b62ec4d893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x110619268)) (leaf 0x1ea35462895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x7)) (.fork (leaf 0x19626c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xf95eb25a)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbfd782ee)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xde1a433847) (leaf 0x12be50278)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 1 (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 16 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 27 4 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xda1942682d) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xd65a5348)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x7a0ec1a833)) (.fork (leaf 0x13225c4a889) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x10ae0e264)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x12622c41803) (leaf 0x149862))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xf15db256)) (leaf 0x17e2dc5783f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb6d66234)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x13a8c4)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xfe1dc33837) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe35bf24e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1da3ac568ab)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x11562326a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16224447889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xff5f73ec)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x1721e41c835) (leaf 0xc758723e)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13365f4bc)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 28 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 22 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 6 5 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 37 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1f23a473869)) (.fork (leaf 0x1d61b435863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x121892)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1a625c49883) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe214426849) (leaf 0x1035ff3fc)) (leaf 0x1a23346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xfa1ec3583b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe7dc838e)) (leaf 0x1f62ec5583b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1be36c6b8d3)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x11a62d26e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac5686d)) (.fork (leaf 0xde1ac2782f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xdc5b124a)) (leaf 0x17e2dc59897))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x20238440861)) (.fork (leaf 0x1b62744d893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x10e615428)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x11e23445883) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xf75e725a)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xbdd742e6)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x129e4c276)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(prev h 23 6 (by decide))⟩,(up h 102 [101, 104, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 26 7 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 3 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1da1b43584d) (leaf 0x141852))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd4da2246)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x109e0c264)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x12b826)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb4d62234)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x12263d272)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3d4798e3)) (.fork (leaf 0xea1942a835) (leaf 0x147e88288))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x12789e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x17e2dc578a7)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x11462126a)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44680d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xfe5f525e)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x11f80e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x13e84c)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 10 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 1 3 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 28 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d61ac2582b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd0d9a244)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1422741081d)) (.fork (leaf 0x1aa2d44c895) (leaf 0x151872))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x14785e))) (.fork (.fork (leaf 0xd216424809) (leaf 0x12a824)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xb0d5a2b2)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x11e635270)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1de3ac738af)) (.fork (leaf 0x1021c428831) (leaf 0x145683286))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xdf5b724c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17a2844e81d) (leaf 0x2b5))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0x11161b268)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x5b036)) (.fork (leaf 0x15a2744688b) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xfb5ef25c)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x11e80c)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x12de54278)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(prev h 0 2 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 31 4 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 13 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 27 6 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 21 4 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 35 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x142854))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd85a9248)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xba15426845)) (.fork (leaf 0x1422644a889) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x10c611266)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1fe3ec758db)) (.fork (leaf 0x18624c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x12c8a8)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb8d6a236)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x125e44274)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1021e43b869) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x102145) (leaf 0x1288a0)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1f63cc5d8b3)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x116e2626c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x108121) (leaf 0x18620c21803)) (.fork (leaf 0x16228448889) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe214427849) (leaf 0x130830)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x120810)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x1346614c0)) (leaf 0x3b8740e71c431853066))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 26 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 33 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 3 (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(prev h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12f6365871689772374274884b0bc90a9e15382a104ad12e647483c907a2027c1f9825a896f237c454865a8967098c31c858b0b1112c6314862d090112be0d1821e895b239c371876c89531dd44c2877288db16dc23644a791b6023411380c8894b1f943f382588913229447544878ada236a242c7c70f9223da240c77b0901120e112876309031dfc12e447f8ae2236a236c59f0fce1622233c60d12e2181a230c0e501ce096a22fc72f0e66096222ec8df03b224a40ea4457812e237c45488e6844b23943af82250ec510f618e831b04ad0df6155837c88770bcc17c825a886f356c6b5433f867e2eca21ac33f176110ce19f8bae88630cfc5d6442d867e2eaa14cc299159110ae14c8ac688530a64562441185322b0a207c29915810b461688aba87ff0b4455c43fb85a22ada1fcc2d115690fae1688ab285bb0b7454e43e585ba2a6a1eec2dd15310f6e16e8a9687b30b7454a43d780162a32189c31314850f561898a4087a70c4c51f43c5862628f2167c2cf14450b7e16f8a1287630b7c508430d861a281214fc30d14050a6e4fa829b053e279a1d7c29b13c50eb646c853287572354292428b91ae0a2a04dc8d70135010e469804284f309e436e88e887271cc4473437d86f60da21bac5990c150d86307858f0bd50d665e28bc706831b94473433f974e00045d4433991c60134176803d01b90cde46f824b0b461972196c7e90fd60962194c8c1105d0c9e47082d300720b6a18cc8dd0bd6257c2f4430f94362874048c5230122239216eca9104c62a4a168caaf0b4a2ac2159cacb159a0a762df88dc85332af41418abe852f29fc53e8a59123e296a005c00b14de29ea005c319064e0c4c5228311146e0c3c51382df14320b7414c829d05660b4414b800b1ad2359c4d4400b801626da14bc29713890b4616889ce85670acc4ee429d853a27b214cc29913f90b7616e8a0a864f291c52b431986260c441678a6b14da296452d8a4714a6290c51a8a231436246450e429b8536274412f89d285370a6c4ea43139472099c51d4311859e0c3c51242cf86220c4c167829f053627dc4fc89f113ca279c4f089d5025e274a189c30d140d0c4616f8a14861f0c3c18682dd14110c3e16f8a16861b27fc0018a0085bf28341308a0e85bb0a6416789fa85330a7414c89ea853b0acc14e89da85670b4415989cc85a30b4416e8d671aca269a16ec00b13690b4614b89c2859f0a6414f89e885330a7414c89d8853b0acc14e89ca85670acc1678d651ac62692167c00b13650ace14b89c0853f0a6414d89d685330a7414c89c8853b0a7414f8d631ac2268a14fc00b13610a7614b89be85370a644e3829b053a357c6ae899e853b002c4d6429b852e26ea14cc299053635846af89a08537002c4d74299937a0a5e46b89b88017234c4d540098012257400542958012256c00542938012256400542918012255c005428f8012253c0054007801224f40054005800a241c0034283800a24140034267800a240c0034003800a24040034001800223fc0014263800223f40014261800223ec001425f800223e4001425d91b22354479425b91ae234c478425991aa2364477425791a6235c4764255919a002a129c8b1001508f6434800a846f1f2c00542358df2001a119c6f7000d08c637a800684571bcc00342258de2001a10ec6ef000d08263768006840f1bac00341cf8dd2001a0dbc6e7000d06d6362800283671b0400141af8d7e000a0d0c6bd0005067e35d8002833b1ae4001419b8b66001a0cac5b1000d064e2d78006832316b400341858b56001a0c1c5a9000d06062c3800282ff1614001417d8b06000a0bdc549000d05e62a3800682ef151400341758a86001a0b9c541000d05c629f800682df14f4003416d8a76001a0b5c539000d05a629b800682cf144c00141658a22000a0b1c50d000505862858002829f1424001414d8a0e000a0a5c503000d05262808006828f13fc003414589fa001a0a1c4fb000d050627c8006827f13dc003413d89ea001a09cc4f3000d04de26b8002826b1354001413389a6000a098c4d1000504be2678002825b001c26680048257001c2658004823b001c2648004822f001c2638004822b001c26280048223001c2618004821f000c26080008217000c25e80008213000c25d8000820b000c25c80008207000c25b80008203121400440ff8902002207ec47f001103d622e800881e70eb400440db853e001206bc29d0009030e14d800481630a5400240af85220012056c28f000902ae13180008153097c00040a784ba0002052c25b0001028e09c8004814304dc002409f82660012044c131000901ee096800480f304ac00240778206000203ac101000101ce058800480e302bc002406d815a0012035c0ab000901a6053800480cf0294002406581460012031c0a10009018604f800480bf01ec000405d80f2000202dc0770001011e0398000808301c4000403d80d6001201dc069000900e60338004806b018c002403380c20012017c05f000900ae02d8004805300a40004027804e0002012c0250001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x97c01643d187a223a21e3c3c711d10f361e688e887970f2c47443cf879e23a209dc283027501be001806e8b13098c2c441d383a6237a0eac1d511bd075e0eb88de85cf0b9c47142db85b6238216cc2d911c11be616a88e08bd317a446e45eb8bd6237237bc71511c117962f288dc8deb1c5c47046f38e362382177c2ef11c50b9617288e28de31dcc47346ef8eda239a376c87b11d51bae43f88ea8dd321dc47546e7910223aa28ac87d11d513be43c88ea895312a447344b584c214521eec00909690f4e46e85bd109617a201fc03f11c213bc46e430d87ba0f4c5438297151229bc5398a5f148e0c321e9ca6f07a51b960d186dd848a08822accc6b0ab231b236dc8eb114e18fc31046d395fe185c58046cd877a095a1bac60f06e91b263c6879311ed1b1642f86c3906e261c41746778cee27ca1e9c3d314ed11c62388d2e8d8311c4696430f861e287a334c66914591afe38c88e08d7b06ac31e44538386249c0e3444588a6111447a46bb8dae1d9a35ccd0b10c2343235bcc1905f6306a31ec261063a18f2338cb510ce22d4a359cc6b0f0231b233acb510cea2d4a356c43d06fe0dba353cb8d04962e2a350cb5f16c22d445a98b4512762cf232dc65b11bd0b5e16b88e088a31144471469f91c20b6c34bc90b05ad1a5647182a307421812347c8e904ea11bc1e4468d8efa1de447b468591d209c41f983cc8bab236c066890b0191174e39888e48b931c14271871689b3170c2e4825887af168c301434b8232167a188c34b0f022392175c2eb11c50b762e985d504b10b4612f84d8859f173c2e582588233046446e429998320c2c60d400b8d0a1a3414c82d105be2ab416e800b148e0b3c52783d7052e298a005c3d7052e0c445338a7900162a3a346c2b315ad1a165748ad887cb0acc56a42df87ca1a141e98a7905be0c44534468595160f4c5378a7687a70b7c5328a47061b0a6c52542df85360b3c528429b87a61a1434682df061a19dc14d468d861e2882342c669145d19de4f7805913e119ce5cc8007173519be5e9800517a919b64718be105722f8a1d2cc9f074a32822f8c8dd0be223a468088591a0517c668084391a0511c62388d2b0be234a2238c8e908e223aa1eacd4b052a3532189cd5300123552188c2cf14aa0c4c334831114650b3e1ea866d061e0b3a336c66914610c3e50d830f11b6023c50e41f796a207dc5a9466994520264515466794fa29fc332c57d0aee0972266c8df0b461ac4266463d810a01f2318c8eb10fe22043a484f68c5b099c12d462b89ca17b2314c5990c1115c646d838506f615c4243440199ca10046734627908a20d2312c14b04b9188e4728623131a1d92311c75d11c918864758877131a21fa0ecc1d911bd187e4188979107118762f888e88c0b238c21d825b0c03013426445fd91d622943ee88768beb1f543eb82588bcf179c46e45f3870623822f8c89311d517861d0836a81af238416d832711d20f441e480d70bc1178e44787cf1101178604f825a8adf15bc46d41a7834e01f22efc3f307ea096a2edc8e305d6244417745bf8e4a1cac12e45b391ca1d8c4c187648b6310ec16a45af8ebe23920e8c7f511d101e60e881d500f216b60ef825a8b57212c422884f11d209d416945a999ca202c67345a78f221e5412e459f838224540e2443988722134470405980b2238a2cac25d000a11822c5c5190ad1132e3a584ca8b0f1bf412c44719a5234ac238889711c9161633b867311ed15663c4878504b9151e37f87e9106113b6237833c82d3236c2a384ed02d205ac2b3402989e621da012c035004a00a42ac80e08b071dc447345818fc21f7c12c45718a3a2392174c2e911c515965828b1a8ac32d440f18b528ab30e84471417d8ece23920a7c14f02fa09622abc77712ce1dd20d0c8e70d92068412e852d0ed9152628b84ce8a8f236c0bb81730acd151620388f48a8723742fe86010bcd0a4668a82911a2d135634e86ab09aa150649c821681c70914071450b99ca339c408881304b900a60148025006a142c29d453f84ba1b443b3453d8d6e037229dc91d01b914e643d897f1101026e1b5894d06cd00e62de8834805302642858039003a006401480250022003404d4537987a3142292ccab051e32b204ecd350a49026e04e809a8a67091c06e428d89021dc2145c66511bd0276145809d08b60a32298c8e3089e0ba2280c5011a7d14962808d3c896716dc2cf84b28a47238411582330e29144610c89370429143e46e869d0a2109ee13d850e8a27229c2cd87fa8a23171c0c2450f8db623a20c2c8dd0bce06142f2450d8b8e230c41b44f989f2237a285c3a111c51426308860a8a0f20d44ce88328a07184430a88f687ef33941fb8ce688e334a42388d2a8a0334e41498d3a89ff168c3fd44fd8c8e191412c44fb894a21da27cc8a70b46196a279c74509e513de321864104b113d62de883a89e71d0c12c44ed91be19944be865c89af180c4ba860485170bb426483410515135635584ae89a723742f289750bc51346473877513221dba241c48311c9133e3a586430a9e1452266c8df0c7e229c32d44cb8e920962264c8e305da251417444c78932217c262c49f11d61f7441b42ed85da238a261c63f11d5122e149848a89830e8447141198232165447440998132237c29888e6897f237434e85c70975)) (q (ReplayFast.packedGroup 6 0x3620a5cc6318f105060a581410c19219e5da8277176d219607a88f490c30dfc1b44849907e212447b485387a625ac2f3484f90be0f5a426cccd19ba33b2423c3a106cd0c46188825a90830fbc47a4829909616f442f883290470db44a58368904316dc2dd8258902b2cbc5a2480b8d7e2604379480786fe0db23fbc4e70d7e052c2f344dd89ba0b420cdc19b0306198a29fc6f5028a1c3a28fc8e50906120428f853e8feb120412e86d10e351fce47084e910aa1bd23f7c44308411f662de88dc8c3b1a743ec447388e618723edc24501b109de13c827711c91f662dc86928f67191c2e0876309f91ebe27082d08ecb13942b545c5848608822e0c5c50b8209623b1c4e305a11be61dc83b704ad0b6637c894105b11d86403880904b9024604888da8d9b0eec366475f84da09923aec08d06791d26475888f0fa613ba395c03102b600b21c8c3910f7e239215fc2bd057e095a392c7d90fb6096236cc6d90f5e0e3447246d98f6623820d9c1b3036a1fea13cc2790db22382390c72505f62382383ccc719b51a9e6638cd6886332ec64b84308cef31c464143f987f23182339cc4518c119be6228c5a8cdb307c61a435986b23022334cbf5181117c65fa8c0e8a9319cc336452996ae2daa293cb5716e106c60d88b4089472cac5a044a196562d1a23ecadf15ed11c656f8af088b710b43b28c84885b103c3b18c72881f0fe43b08c5c87f30fe43af8c4687f30ec43ae8c3687630ec43538c2087630d643378c0a86b30d641d883f9085a2ef21acc35917ed0ec61f583b10e922e0a1f5c3d90e562db21ecc2b30e422d62159c1b10e0e2d0a0d8c1b10cee2cb20d8c1b10cd22c720d8c083081e2c1a041c08307d62bca041c3d905662b8203ec261010606c403e444184c214a42a444379196149a215c45b08810a0623e8280862f128c18b435389420d4a13fc4a104fd0a6e14d842a861f0a6c539830f0be22a121ecc29b07b210dc53a4291852211c23b7c2910edd1d9e3b3876e8fdb338c67947e599c233ca3f0cce319e11f5e6708cf08fab330466847cb991e10d23e1cc6918fd1eee6338c7e8f7331a463e479598ce31f23c9cc3d18a51e4660a8c2a8f1f305c616478d8852300219fcb77067d1e1e5bc833e8f0b2d3c5b14783969a2d8a3bbcb4f16c91dd65918b368ee72c9459c400b80162c4a215ca7307b10a6e215829b149910ae5248a608627350c18943ff9a820c4a1f2cd431a8d0ebe6a08d4685bf0b7c57d400b85be002c57e430d875e2b8a16fc77307ca10ac1ff830d05be2aaa3b9c3af15cd1dc61d78ae48627351418945019a6e1402238cd2708e11dbe69284708d83348c360476d9a421b02148ccff05211d9e67e82908adb33ec2b6452599f215b2275ccf709d510d664e84348867326c21943a5993214941d28ca48a4b1494658476598de1d8e62c876198861d7e619875d983a1a9e603866f86b22fca214cbc3085110465e0841087f72efc1fd466d97760fe21acc42d0cda19bc5dc8359179119be3378bd68cdb19b45f2433f97120cfa1edcb8707b50f165c283c48ce72e041d8442d8e9210b43398b7f0d4e2e3a339c67317391d265b4872b96aa1c8659f8707965219de58c86699606103e57783eb85662b721ecca83061d0ace2f882b3081e0fac5518a8107b10ace1598ace8be329c421bca4914b90a7e4f0829e87ab277c14f4313886e0c4c1ea8d5086270c4c6ac4437886e17c41ea8d4e8be30c4c6ab42918522344c2f88d0885230a4468e456d8ada34442f88d068adb0a4468d44eb89d6343c2f88d0489d70a4468c4435886a0e9465444358a4a32d2219c433074a329a219c525196510c621883a5194510c62928cae885310a4218835917a110c63378bde885319b45f64411882210a41ac8bce885319bc5ee44118cda2faa1fdc3fb08220d645e644118cde2f6a1fdc66d17d10fe61fc83fb06b22f2a1fdc66f17b10fe63368be6867f0cfc1fc86a7172d0fe63398ba487b710d41ed86a717290f6e3398ba2878b10cc1e286a717250f163398ba0876310c41d886a717210ec63398b9e875f0ebc214830d154e0fea1d7c2b315a50c3e187841107f20f6c552430f85662b4214fc3c50cd20c3c1d8829f075e19da260c4eb007e236a1d4cc95070a324a16ac3a911c5068601a88e101ce00f407b88db05aa0e142b6419d833a06820d3c7010e0e13041b3407980f2237a091c261012e069a083c26302a6048c08346298c1e18a22b8c3830ae118ae46e86130c55178e2f188ea824b098c0a88125020d162e46d854d0b15133e13084ce898b1264262436186c2237219bc245066d12be11384ae88db098c236456b91b615ac4b2847e8e3f085c496821a8a7714ec07044b38fce12ca059c2670165198e33188de8cbf197c46f46618cc2237a32ec65d11bd1bee2f688dc867b0cf447246c780021b1a149c293116912ae00286fa852b0a5425540c98192236a2b4c56911b5159e2b388da8e3b15ac46d454b84ce152a38dc76511c91c663b788e68e2f1ddc47347158ec223921d6c0990759099600082648e271d8c472450580061412387c71f11c11c3638e88e087930f2447443b384c6041a19dc33b11c90d0e1a188e4851f0a3c1d945b5850616d237ec26100f9033606688da818b031446d40c7818e236a065c0cb11b50b4e16988e0805b) (q (ReplayFast.packedGroup 6 0x27461d08372939f09141d080de8fe71b5c3f9490f81be243c07043918722124a4e6c5ad123926fe182830911e901964df88e70d662392030c06100ca070a2eac8db010e17524e5c44305d1272663a89c788ee321c1d2453380ae14ca4e2c06b00e6070a4e1c0a704ad01a6034806d03852706010801911be091403c495f91b6121c4af856e9197184c46549bf98d60d3c63649bd94fe03c453e430998320c2460d43059836306418288e286130c2447146778cee10c22c3c7030b0d26ee2d48cd91373331466449b78f5a1e9a4dac37b11c9198646f852d0cf6197e330896f0cbd26ce12280de9363217c167882e85730ae447149af91ba13a435585e48187030c12d484d8a4a112442649ad99da14922d6c1dd0b5926ae474859103a1218e30785970c151d0642e88630d1912de46f852f0c8612da39ec73d0e8209624d4c15f001a0abc01889a0934f00c416946a196c21a8459d8b4482831afc10e814104b926963e787611001268e45285e2934300b412b499f8b76137c168499d8536220412e478191b61ec4274871c8a8b339467384010a89122e3c0848a8b63238421385b092eb102412d881112e926562248ccc9327147412e498d8c7e220e45488829317114422588a510051a5e47088e9084e0a9421d869701ad09e628c86cf04b109de13b827911c125c602b85308ffb200c4b887fc8123013429d408f811e02424c1c2e905da11441a087fa930318dc44a88828f031e0447345b191c20a942d8497f806e032a4bcc10d037d25d6001825c899b0264266496d91c223a413a80d692d71b8c363491d91be075c48e81d292cb0e2c46c4963860e23d24aec70111a9256e01b825a8db31b643d5833c92b3092c33149578dc2160a031c0dd00c60362387c0df0a76025402685de8a7f0dfc18f882284631c3c29f823104b9255645386e8818f031403480c691b3238413a842705a518c647588a70c6109be0df8089038503ae470826f05b503a607480eb11e9235e46e8593108a1792420c8e9084e1a3a27dc8eb114e13ea3eac43d10c11f2e472889511b11ae647288d70e290e461c887ca886321041c8843089d71ae427543a587220e923b8c3d50ee115261d4854887f70ea41fd4411875210423c6c3a90f190c361ea830c85bf0f5416f4359853e0f541d4835883630f5414f81b085670f5414f82b2881f0a7c1d483d5081d0ec614f83d507520ec461a43eb87aa0a7c1f543d9853e0f541ec8b6a81070f5414f8082852f0f5414f82968eeb002c3ba477380161dca1fcc3d507520a7c1fc47678d721d9a148c6b905211dbe35c876e8adb1ae42b645258d721492249c8410fa910ce1c88432886b0e44648843488ef210465e4449908232fa1d1c54d0aa2096213dc8db06f2032213cc27904f62392127c47708920e8c127849307b90ece2a685510659049e09383b2895f0914257494f91d2096c2ef8273079525260a8815504ad251e0ae815f04ad25162b08b5e926b237431584e50c2624d24a1c05304ad0a3e484828f11e924fe38a89810e2524f645388d1911e234249cc8dd0df624d64b685e69263238401882d892572d440fa8b52924b236c11385d485130a2438b42ad893e230c38f42a985520ab412b492391ca0234237833a924323ac31f88a90dd1247e29685829233089c38f491791be229c2d18662922b12641be48678e4a219c12c490d848a086a485c29f07aa020c369856492130bd417b88f4920f10ec14282ee8197236c06389150195241660288e3184e30a4481c6b7181a24065f78bf891ff308c61286b717de19a247dc6b919be0c3c3f6876f0a4a23e6280876d013a23ea43ac49f0c41219e474888f0d9e0742005c3d515b223e40054841996e1f8c65c43d5953e0464550429f91ba0a7c26083d487532104472886710ea23821c8cc95192623f41d4839111c123f60a488da91f7352418948f9861a0b7a3fac7f511c923ce2258420809716fc26440258096009401640ed94fe03b453e420984122002436c8e510da2382478c8dd0c26214e2de885291df23043e9888291db23ac454887091b3239413c85210b5d235e4b2817c80930094024802c91ab212c27a4827905a209c37448d382ae215e12385108f8b215c3e0c43911d1136646e84e9109613640c2426584da099210ec6bf043a1bd21c6c8dd0b7a2332132c28704c905260a487c5071a23820a4c7c111c905160a481450acd082610487fa91a31f3c37648cf8602096a03ec09700f9233646e860f0b1e0d844b186fa9197183c12e430f99da33bc1fb8cd519b10a6e5a8867916a50a5e14d8297061d22fe15682a910ed22e661188b597f23032459c8490bcd22c62cc8801032a182a455ccc919b1228e33d825c913b1b8412e427d91ca09e4469827c912f212c46e4893810e07ac229488d875e0ffa09fc3d70b4604fa444cb45110f2c9c597419391be165c33181930c1521f60b6825c8fd31fa443e488196a219ec5a945a798d6169c636417382f605cc389487f909620c20bac17d02ea16ba43ec6cb0d8d21ee120824907e108be11788dd10960d8243cc2b70562095a43bc1a90356095a43acbb504f62eda1c8cc9307223252420cbb504f22eda1f8c3f110811fe636b87f890e314544ce86ec90df168c42f83d7027f04fc305486d8da21c3c118817c90d7162412c4869848e) (ReplayFast.packedGroup 6 0x9e647286b904f216ca514c85f0f9a20d2340c23b0d02085a4c2c7ff130a20021bcc39b06f20daa512c035007a0b5a4c1c03300560b5a342c8e904e21a1449383d0900b0ddc4c147af91d2096c13984b8885b154c3d743d5878a2d6c5b743a9944a1ba21d2c5a3100901ae19e806b06850a7e22d83a507aa0ea414f842d19110f1622d83c48853116c214454988b615221edc45b07b51e1e22d8786867f116c19f435988b60d621d8c45b0761289e45389e6944b25ec3734a2387162392510c8db0f7a13a42b44a1f91d6225439886ec920b304c482486980ae21a250ec8eb118e1cfc3744a1b91d2044c1fa83ce910f2d7c3508671110d256610c854112b1286623781be942f15845ad442f885e1f144704a1599d233ac2d48cc50d4d11f66728ce7102611f2509cc1918360a6446744518c1a182c02c845105c9284608b812b0fe91b5636a88e493cb184430a84849383137c12c49a5800a09724c9c8e70902279429684a8913b07740e2486b813e0f4236ac993090517a6472877b0da916de4d287610b32227440141d58c1e17a2071c105021616dc2c6859d10d501b646f8095048a038c03681d483c302544e041db83c2076c47a414f829e15a248ec5bd11b9244646f81dd0242247242ec8e305de2444175483d907a217441d4a0f8c7218ec12c4a0d983216fc60d4a0b8b1e19ac30785b49413238c22a805705c9281e2a9832c940b236c07285d48b4316842c44a0390be103441b4a0191d61d1c3744439887223a442288dc8e6f23ac3e988c10e6d1e2e368878b0e3515ce2b985790a15116e5be823b16f50b7e22d82df12662bd216fc2df161924ce57f8b0112662bb223ecce508fa339a435c72510d527fe0a3825c93fb1144225880093f72384213826b05a527e6471805707420b924fbc519096925de12d85ad011602ce0348061938a01840594839907225dc41749f58932055c110432791c20dec13a83268a83150410c4385870a23824f9c3a110f2026a1b8c2a306e112b64738743095927c64e389ef98ea31dc3598c570cdd27b6113821693d7217c26b49e991ba183c2c885ea93cf168c42f87fa8e8f1d1c47346d58daa1ae24f2c8e709020974370871693af0dec470417982f2159a4c1c38111e925f6113821686e30dec1b8497582260f1a48dc17113ad071e0e2891b038d1cde39b8784927f2d440f88b5292771c2438584f689eb217c27a4785911e124a3bbc7850eee2d445a98b49167a24ec59d493d8f561cdc3d348d58e1620c20b8c71d02e215a2249c8eb09de25f43734125821a049221acc1918361adc39488e087f710d424943c5878a0fea22dc2df161d11262248cce88630e946388c88885310c41d4829f07aa116a208c411075210a460146ab88222ffa23bc41117f90e961d284768867323421945ed898217b211dc8dd04761aac46d48c58992260a405c10902061c2c4d847e990be1f7446a475d91d606b44aa472b844e21dc10d45c58932089c0ab85c484cb0ac418d82648d132394237875c8b9324f447544cf8dfe1fa2157c2af0e55129e2e488e088fb102c4ba43ab927e23921b6c80b11c10b6616c88e0866706b414e868904290cc604783aa864b1dc423e42058a3214bc2674075812a037a033c07100ce01d416a83250662081406f4331864a01d4473833300d601cc033807105aa0db419888eb0e62225445288c50dcd0db60e181f901bd0cc63ee88ea864b01d44738331066601ac039806700e20c941b684a693bf18ec31c89cf8e161c2412c4937914a1b9a253c9df0dfa238c3cc89d1139e21e415188df06be24dc25349e1909608724efc82311c5276e36b88430de924de47087bd0382043449b88dc86db01d44738331064a06b416a836d0e5a23ac46085fc926f1fcc47448d1911e23aa45fc55510e31ac431f861c8aaf155c473475f8dae23823acc8eb0e622294468407580e201d403388708e93322c219434f80aa00b2064c229044623d203ac0c911ce0d3c03a872d0e161c2447588a913ba13dc297816080eb0c94038806700e601ac1a783330662032403a88e713c2238a03ac8e7035a23ac39888a913ba14bc0b082b900ea0da20b0c8eb13121c2c19686e881930cc4199834f00d601cc0338071064a05844ed89e500ea032446e435f93be23aa064c1ad11ce24dc47580c90e6223b43aa875906d222fc0fdc8e1109613a437a4075835a239c24f81fb040a1d2447589df037a23a439888a913ba01d437487170a5e1af43f1832d0682037c12f835f0ebe095a4f2c8e313b60c94038806700e601ac1a78333066205844f088e693c71f4c44786e693c3019c03883a11046037c0fc88eb138a277e39888950c6a23b24eec8e70e6222a437849db80e2019c43849d989d2130416949d7843a09721cfc39f092e0dc23a4c49f0e92275639888ea90eb21d4492c7dd11d523be104825c90e3237c4e788e28beb21c44754161924a058446f89cf11c5058647588e70e5a22a4378816111de06b431a86fd0382129c2a984f70002238c1d085f5021a220c12b48ef91d622a44608621065a154c253488380a60382433c6e110de09722fac8e90bea1cb446088a91106223c0e088ef02322374320884510cd220e44a888293a7089c0e148838c6a220a492c9d30f561eb449288e093a7239c39687a7118223aa26dc4db05a1)))) (q (q (ReplayFast.packedGroup 6 0x91420384aa845728041158c3f129a28f2115c8e701fa0b8420b841b0832103420a88eb018623742de87dd10be05ac4748089053e046425d88e102262294471862b05c611cc0038c81198a315435986b7180a2b6418682df06a21c543698aed15ea2c243628b350eee22545938b2f06861e1c5f8878d0f22116c3ca83911a3e29bc14b84710aca3354439822b0b46289c36d86410c860824371897d04ba0f4412c422b91c62fc44738cc511d21acc62a88df167a158411584a316ea149c1ed83c508ee22e45fc8721120a31243508c5f189a31d463189c718f233243a48cd9132a33743f6830f09a215b4674850b04ce147434b823f0ad112ae46f85a313f90f4626f817085c723fc0c0806c85c3112c47142d78c8216742c441b791ba13a44258184830323742de884513d103f622788e2818703f4061417793b215a207ec8dd0836105c11d869d042d030e473891f128a105c20c800711c60e841b3408990be23ac3ee840d082a105c20d841902d601b447f88a511ba16f439885f501121b9c461881712fa0bec36a825d0a3a05c451089d713b101b60c088e8800f217c20b841b08321034475816b11d222943ee88dd0b7a1cc420a88c112ba1a4c37388e111c604644938113110a222c3f7844d0c560f440db88ff01861e9c41f89e5090a17b437d800705ae2014171843b01fa101c03682e1131505ae45287dd11ba16f439885b70bc6147446184ab02ee05ac19b8510928b112c471491f889e238a2dbc8a5126a16da1aac8cb0c1508fe47089d909820d541c182d7047e10ec17180f10a75242e473877f123d23fe2cc88fb902626122f5c6af0d6a2122255c535044e085a17dc8dd0c2613942f341b791c223742068419104a20642f285eb0982183c16b848105f610ec133825d036e1b84243c8110955050e0a18486873b0e741bb836a9173301447188e117e21adc45c48f98a5e27da2d9c4810a3a16ca446c1490f5a0daa432c56d09a11db614886c10ed9218660288e317f6303447f480f96a207d45a944db85ba136c12c480591c220145254121824204ea29ac56b148208fe11f8535090d203639886e3099d1e4e09e85668eeb203440788f685c30b84171843b04ce018c12588668ee7090447a476d8a020274446476199aa336450a43538eda027214fc473111e0f220f3c35303ce291c14f442986a6291c0f3842886fb0df447d474383ce291c485466d86a619b229bc3530f25116e1a9853686b3291c0f383588363291c0f381b08567291c0f382b2881f0d4c0f38a4708b6103a1f5ca4703ce0faa1ecca4703ce0f62041ca4701050a5e52382968acb079c2b2473583ce1dd2005c1e700162c8c59c43f986a6079c523845b07f114061be8500813b0df404e472186a630e238ac1e716411b160f38b1e8d430d4c61d46938fba229437385e308e60f222d2c3a106cd14d60a482d289c322b44f343cd919215543494101879a21941e4810107990ec60f38353148e30141d844d186fa1dbc47c449b8ac22cea23fc1ed11e911ee3ee86c488f3149c1e244378fba1b6a1d6c6450fd628021cfc10d14310e6e42187d31061030e3ee885f107501c6038803d01850df64738d31115e34ca1a9cc2f06a630bc473873518610d4e472831f18610d460f38b210ee50d0e5a586a0866325c4471423f890e258423f42078742026a0fac1f503e2096a0f3cb15035a2c5a0f2c8df167a2d244a241d987060da20e9cc190e42306a0c0c3d1124e0f320b1c383147503fe0438452811302244728163147e081c51581ad036e04ac47386e10e620eb438b85830e2a1ae429a82d50132236c21b83310c6e293c4d9890d0172238c1b582b9056a0a8c51988e08113058c1be885f0412060404488e1146200e446e4089947e239c37088eb040e0dec04487470e2e293c16a836b0546238a044ca3f06f6058c473812b022e1b843fe876110220df442f820911d606041038a2b035a0014044849f09350226474827506f616944f3885f11ce238c37382a3073e1cc43a184f306de0b3c51a82d5073620dc268843901320c9c16d808908c611a4484823f03ca0762044c34300d60f1c12d808903a603fc23c835106a611ea0f2c1e503ce096a24dc82311c50df64758a3f11ce1b84528820706fa1d1c38b86e705aa126c04d437d893228fc0db81cf02c629441b382d506d20df4470886111b60524529810509c228c43864a5391ce081c370871709e6060442f820894a30ad44714163840e058a527c49f0dcd059e63c8166949b265466e4a4b94820b4a4d3c38b134d28fe51f88ea8073212c01c4a498b9a1b1251fc8c1147d058e47386e102c529163348a438a5215222d8c8e104b600dc2d84a3f947e1b9a1d6c5830cae0eb2520c4c111b928fe39f88e6846709d416d41cf839e08cc3fe4207840e08d43fe4a3d87420daa51dc3a106dd263e5238a6f01da020a38cc8e70b06263c38c473d84b21cf436343ad875a160a51cc8e3089e0a941724a378b06026406c49b58e8e1cfc39889b506dd041e0868106946b1c144d84a2d8b5a076250bca47145908ae5988b45142d06de0db822b0ff928ce42f8245066620d442588dc909b11dc60841678e9221320b1c16702c6160a518c6ff0e0a09620f5c43b03d62422517c113038128b653782969457237c2d1885f0411262641b89891069) (q (ReplayFast.packedGroup 6 0x212c51580ad11b61a7427487bd1382061437b83310682285213fc941089e055c21040b991d6223c2fa40ad889e0e8402b80ad11d6239c3988847147a0294195827d04fe0c8c190808100ba017c4878461017209ba515c4730be9289641f883a942b242c2df41ef83e607bc12d49c18742015c22782e489831ca447b439789ca15ac0a389388087130402140cd810e0332140c281072d211e15a8846934b23244e787a68167021c05940b1864a1b4c45c40ad815a02c4178415b83ba26920a9c0ad01622172091c15b02a6048c12b49a58226167a4c6c7d31319266e39888e692e7230c47548fb8a2a266c27741f596b60f6a07cc679134a07d207bca7f14fa03dc4de89c101f11ffe40189730ffd166e2cd88fa938b271412d49f590ee27d24c7c8db14b6263a508cc270a6d283e521867103d506c60f581b10ce2290a4f6c24706651d7e3af86f4922f1f7443a48f991be168c09f819b8cb6066c331487591be229c2d184f9122e04fc0cdc16d03351db6509826714191ae645388748cdb19b436a469b91c6301435b88f88a9714742a54369887a0da20bec6b10b9a05f2336c6d10d710826187876c83372004104819b04b905360a6878a88d721dc4f6440d8cda19a452183e5933a000c40743cd88d61032189c3e5062505f634d83cc81f303e453f417582ea08c40be4a0398ea10ca14dc29b0ccd27f63558c1092cf31dc219494d929a2832145c9670515159628e85648ed314743bf87688d9f16fc37b449b980a238c5fd849b181a2fbc35b88b28c371b3c4b543ff8b4608221d7c3af07fd16be28c85ae8c33186430d88f693ef016430449f1854627424f4c29708e1279e613871486d30dec1b449a997de126a4d3c67313e11ed66328c78893717c43908c050cd10276674809c83d72c9c1598a4309360f620f4c1eb03d2242203cc09500f11e3608e81110da911fe5a88b5303ee11fa2a5c25d0902152a3c5c8e50f6a1e2a071c10f0c82038a092c3b9035204923c3c011001e26a2208c78708210cfe19f84108d431e1c3c64501867e1e321f2c50107c90ebe28083ae8a6f1a8429b49818d42313a38ac6a118990b7e16f871487b72dd41ed46c596161b1229ac53511b525c64b888ea8e73260447542af855e2392103c555040d0eb61d688ea8e07269c47045c583461712340c1ad0d0110b6381842c8e3710e450145ed823217b2132c3b704c9133e39c84ce82cf318c0b345818b021c6a048c0e70121275e04081be89bb13c426e48b1915a22c2332c8db0ace284433247758eea339a31ec63d13e5152602680f701b9136e63c8c5518c504f61d1813d09b5048e04b80d881270214091407f812601fa1ecc3d90a912706202840304b521864308ce488f32d6c23c49839306289429d463d812e18f24c3c05901b11c3638689870ded26ce6258c5518bd262e1bf843d104522c6458823e8e3728c417182588acb1dfc38d44a18aca12824c2c2a30bc1260645b888b0dcd25c65078a1e8edb33a4275c52509d61db24b7c8ad0dc61f7c4f349698572273c1b74721984a1c824b0c37b06dd1b0602c82d081f729fc07b8a7c813b0a4427585010d820f9404e831281f329f407c80fa929b0a0c50945298a5215224a2cce519ce142c316c40b081218b2493c8431451247e3338358818b093406c4047808e0312482c44919b914a640285288ad32fc447088e3180a1adc1a84143828615a247ccc0d116523be5b983da91732c2436240eb85e603aa3c2c8eb0fa61e12459cc230e41226e47588a709ee18821e2cb5b078921f6238856490cf312462f43c5981a2dbc1e28bf890c311b467348278aca2cc2402c565094510d660c8c1b086a1c9c47b4437886e23aa3f7ca450cd91fb65fd8c0c8ed7128c521475d98461c84624430198320c0460d46e590c21c8234bc13f09551a4e40780051339181e62f89c88bc72dbc1e245b78aca2cc45a2407f80fe1bf22c4c8eb0fba2304453893b0c4103ee07d88f48a4f11ac47a44d191721c821f5c3eb0a9112ae45888ee88db1024205825a855f1b5c447817480a301441574419844e1b921acc359076219b420bc6b717dd10361c3829487a31f7446188a513010d46334866c85c71b2c4b542e193ca182a11fc8ad10ce279a0a4c96f0c0d001e47580070896238a003c007089e238a003c85f082e106c2068415000e0e4c46e87dd0b7a052447382e3047e1444461868b0bf908fe47388a50fba092c12288df144e213c09f89930dc604cc3b584f709f1052611d896909aa086410b88df049606b42d1813f114e0dd427c8917041221f2003c8e3000e1eb420c8149082e1782115c09504b505ae44d86e681fb237428188b281eb068c3ae88de8187091410a4089910a17d2003c8eb11ba1054206841b082e217c4738731000e06b4044869d0346237c45488ed104e0a7c08c80c30896238a061c7dd0bfa168c40b82090632232c288852d018502264758007035a23744738731082a10340d188df11f223b414f811901121f7423685fd144e205c37189c109a5030e12584f88113112c471400791ba106c20b800704761a7410b400791ba16f4206841511d6239c06180fd05c2022414f81190976217c20b841b083205ac474806d0fba229447180070456113407a87dd11ba16f420684190836105c4618817042e17941118511100a) (ReplayFast.packedGroup 6 0x1ba2466c8a5021225ec37448af844e21dc10f4585866224bc257434f8b7a0d3a149c585052522062b9855090fb15ac0b889fe894f238415584a68093012412b4847942e21f23e2c46f11f91d0e3a188dc8cbb23a450d8941015905ee45788e682df05ec0b7865c8f1b158444088de8a9704ac088811d0a951e0616f830d15b10e564728385072910fe47087c5087d010e02188dc8b170e0c2c547258e4a23a2336c78111b918ce47287bd0cd90e5e1cb88dc8b4304142d043018602237214cc29911c50e6e15a839a815b02b447445658aca23920bec63302f91bae095878c85c71cbc17143d18e620f42277c8eb0dd62644277465f8cbe237a29cc53911d519ee15c88cc8517237c1458662820f0ef408342d585aa211a07cc67b01f10c461888c6a816302c446e4109926e23aa014c109021e23ac452802893df16f431349e388721dd2488c84b0b7a141a28bc2ef00660b9225ac517096901e6488801d11be01e434a44fb91d613dc27d426984d22392246c48d11d5270608981c4886727bc21949b9850615624d5c5910631268e21d891391c60bb448982ee933308ec34e821a8e4f0e84393486599d2347c4324989856a2362287c8dd109613a4287431198da0194188496591ca09d4344433d8eda0d42134c2690679258e47182b5089e27e2487c499121d25561d0805700c5243e15a85a485fb11bc17e48fd8116070247dc22713e923d613683ca9067016417247758eea20ca46cc37f1475233e51688de919b0d04172423391c2109c119437d9a3e112419089b906f921fe2e3887e90b311cc37547c190b21f02443c8430c3d21f657688dd15b21b4c43e4191832a064418c449b8936160a1a7c7cd069d0a6e0d8829b148521ae42f87dd12b921a6471844b050e0b9225cc8e904b609c425c47f798ee271a3dfc17111950bf613683c883b70bf40ed4775933220c21a7c85f13110a9e12b82a712920d3a0f2cb2f03ca2d2c443476985721c0404d475f84ea0d121c2c7bf07091c9e12b805300c504862ef825b0b5a048236dc05d06cd0e6e15c82a307362382367c8dd0b722332343c37f13a1199642288308bcb0e8443445c58f7a1da22c5c7bf06fe05d21eccb3d07b115463ba8ce4818b025c062454d91b61ef42c5414791b614740a3452b91861fa225ac52b09690e261c488fc8a6b1b4c46e44c191d618fc4aa44a791c20dec46c448d8c7e1ba222fc8eb11821cfc2fe441991d6229450e41998332179a1e6c96511c10cd6248849711e90cc611381a312190a3652d88db14de03b40f5401d8032006c00e869484ff251c20c40a1856a02820bfc30b050a0b9a050c8eb01421d7c4cd8334828f236c3de84e90acd02b608983f5079502862e3817f04fe028413f88db0d3a23ac47383a10ebe05fc12380570fee113c51084e90f7a14742b588a50d9e051c1e684a6814323843af88e711b61a7422786cf11d622943fb84270e620e841238057015a0cc405082f9094e0f3429a806301ba036412d857d01320a0c14643cd91d6239c39887e30dce1d4451b4147885e109c0c285e7028e097436885c484ff1d7c1d0805711ce113c3fb88eb0e621f7422f86db11bd08e639384c08167056c05941b5884a123411c83cc82ff23ac3fb875f015a113c0bf87e30776254c36d88df00ae0e8412688e700c6036409187310642229404b86e70d9a11cc01280a104b601ee089807b078d05fe22784a700ae06d422788e70d9e23ac39883a1049a036404c88a50b0614ec3fb875f085e109c470817f089e1d7c4758057036a239c39883a108be1fda0bfc8db0d3a15342a8817f09d21ef413f86e70d0e1d443a981850cc9117e47588a5049a17f43ee81ad0dce117c239815a8b8313a42f341b591d61d7c46f87dd0db505fe47087bd09d205fc36581b482ff153434e85c1074605fc2f241b5836a1bd22c0c47f05fa176a13fc8eb094a09fa22fc0dd01421182201c10d0b3d0c2e18588ce87fb117c2c040e987fa100c074485190d60f22050c851066101ee050807b031d168625285a090b70ba4428c0af05c9211e1a082e480c3021c03047f78fee23a2406c8eb114a1b9a3fbc8e70ebe0c823e8c45b0f2907a617982f903d10bc614282f305e10c0e2d6830303b5176e5a88b5303ee203c0f6830312c507a60f781e889370d042ed43018fee238214cc8b309360c0414c880f1485186e3e8861a8ebf230c475451f912a147a392c8e10dae223c3af823109c61c944d5478191b6238451084e90f0214740c285e7043a27fa3f9c8e10f7a1fcc47046cf868227e22e2c2c30a6102b615a80ac866b23ac31b889511f502ce2d680b304b50b0e47081850d9d09fe4528620820f069408340ad8b8e02b413f83350b8a093402b826b0742048c06c80970d9a00b416183308b8b09fc19a8941089e129e0ab849908410cd619a88e7064223a219ac8c311d50cae0ee81df0b610c864758731134509fe470827f11b61ef4473827706410c8e42d885111ed0c8647088eb0e62230c42584a70bfa203427e428193c623aa13fc5c5015909f604f81bc815b02b447588e711be22a431f87dd143902b605688e706be237a056c8df093202b205cc8e111b61ef419a80f304fa0a041ca40ad91ce23ac454863f0e6202b405c88e904fe1f8c4618920815b23ac4738731115223841d0863f04ee))) (q (ReplayFast.packedGroup 6 0xc945358ada806f0e0c01b468f91d2095c37c810d0d1d28be36989e9100907760ee8a2e888b1114483473595da1cd254ec5351009295e38a8a47980a30324e6c2eb12960b9a4e3c74918ea271c1be40918742024234fc8e105e61a7a2d7c8e50e7616ba142c28507ce0f8c4e6493391c6005c00a8879148d149e0ef85df14ad11962328526917323a41da806c8e1b0ae4151870c8d8b230c21b4325864a22e4362893308e1046e30b811b027500de01b82d8953712643fc4a99878e10140644a9789420f542f18a958ac22a42344c37f0d111ea627988cc8f4f1ea43d347f99096127c4bd460390aa1fe2183c0570c05076e0ed83070b590c0e4778a8083b7076c18146c98d92232a38cc8e709021c62549c47110092a4659d88048cb7237c358865a94e30e844714a5b91c213a43d886be92830f3c4a083ca9447237c59e8561168a07d214bc29711721b1449989e88e6b0d0c57a86c514d62b6c4f4433f8e6a0cfa38acc290e29260661489808a6f30a429b478f984e2602355c6ab0f1d285e3558c1288ef11dc3c743db96ba0f6a2f1cb5d0bc51e063c08b3280171e0400542df85be2cca3a1c2df0015128e3a184a2864b285c1924771942e1dc214bc297064917be08e85ee920f241c4714a0f8582283a33cc67911d50e5e1cb88da917f231c45f4887856a221a044c08911d527ee1518a2292ef0af44fd48fd803e25da25ec4bd11c1049e0d2812681d703ac47047df8e7e1f7a2d0c6410b411cbe54888ea87530ea447546df8fc623f2171c6ff05c5186e397861a8aaf239c3bd86df0aad17be465858f0bdd0cfe3bb8a71067d26462de878390962304380883086870a5c3b840ed91ca10f44b240b195b20c3416f800b0162238c07682a3152a23ac31b88c302c6239c3a385fc81632c9c59987770d42079450b80b082fb237c59e856114a503b656c830d05be1e0c56c830d05be002c4c88a9501da2b6418682df14de0a5c0588a93166a1a841a18b310e8605f452d4991964e2ccc3bb86a103ca285c058478391be2cf43c185610d422d7c5a48b3313222c9a338c8df167619c4529469f84e21a7a54acad9061a0b7c5b385011526285c0584783967a237c00585610f052a4e0058b350eed2a4646187dd0981264647588c10fba26444734a8f88e614e241dc7dd10151e4e4e7883a87b3028446e42b385660f62049c31d012503161d080c4827304e43c94a0f88760b1442843dd84ce21821d3c38305560daa128c251074e0f72386c87f11c10f6650783d8818b015c06246f38e1a23822cfc0a30b3d1b6647086f30d7e09dc36c4a8d9196114247ac8f511d12a2e0108019044e16b404381a308a52a260d681a311da237a543c08d143100ce019803d0a751c863a388ea8cd31c84602866894470e0c4e8496591ca0e2c4b2491790be245a134ca2304d1189e3e6862689db239404284ec950b1294475479d893225f233cc8a909ee1ba224ec3af093a0c4a1b7c2b90f3a0dba0f1c67903c6237a541c2b50bc121ae460886a94f32374422831893c323843de89e087c30f8453c4a81980a238c3c78791082e11da443c2b90546221c4704a7b84e2096a53cc3e905c929de17f81da915f062c45749db93b6238247dc24711f529d6239826e913f0e0c1518a3c8113227c0444a738932234a523c8e30742291a4b1c7dd01e902be4718963056a0e8402b80af0a6129ae57686d314d529c60f288ee832b06540c186088f7f1efc2f34173844a05cc4654977803200844bb4847908e128a4dcc85f10751cf6371873c862326e41884a6d8b8e23723c7c78f180a3042238ca1708e126de39689b694d72bd445c43bf99ca16a41df88e894d3194432a860294cf1d1c39f890e94cb11bc0ad4a6390f223620e6c1cd0392063a530c2b50546238452fc8c314931f7452449fb91c20e0c4fd4a5d8346089c10d4a578d0a16b252ac8eb118612324f0c8e109d22782180c8e10e022374470884b0601118e152846294a72d245af45c190961702349c0fb0d25282e38088869237165c505476b908e1daa180c8db11c21ec427481b70602246a528cb270ac20faa1d2c85f0749143642f844f0a19233646688ea94971c6c17441e183c2237a523c8e3050e2822522c8c311d52636461898c948313f420c43dd88b20f7251fc8e3180a284c3c84a3b91d6191420c4a3791d6191c22f44ef89de23aa51ac2f305f225da44ec1131139268e47182a3134528ce08c8a18943b17344f1c85f105d12f63de84bc91e70c0412e46f790962872231c42711e508ce470827505b608cc4f1434d8872109c41b433b91ca118c1a6833a800f109c00384208a5728c4295466391d61f7408442d18e160b42093c10d024d1896010802311c60a9421d8285089621720b6c66302da196a1f6c3ed19a9134e08c84d28ba704ac088811d08e611bc36a85d311d5148e0ca86f70a461892516c87712f928ae12f88769443184c27886088be7045c08888dd11960bec2f388db09ce17ca3efc7310a7e2392171c7df05c5287638089f4942b0ae438085e111c527fe125824710dd27d62e388c90ee9264639f88cc92f716f449bc7dd10be20da14ac5bd098d08b6116829489df1f4c27745598ab2000c188421984961ac410c48f991be22b447c44ef912213ba0ecc2ab03b1241e483825a86eb217c1ba48fd835a) (q (ReplayFast.packedGroup 6 0x220646e8ad90da62a4a3fbcc4914ed199666288e919aa251433247c58932057c28847618ce61ddc3a488e70d661ee44e4876088933324224476187220df2104c3f70ce61ddc3a488e718aa1acc3b7866f13920822349c66f07221fdc44042098cee33241c882088c6723044b144eb91d2109c4de80fb14f615ca24eccd5198a23a44738c550d661dbc27543c18ec215b4148835309390d162408632853713dc47641df998a23a44738c550d661e540a58c5f07221d244e48880822f339423e83c103be1f12033c29b022e1a4a003c37b05561264474846f084e0ed413a800712da057c0ae8067011610f41a24955865a19e24a0c24b13310c4667684ee83a703ec0e9831088931eec2248994924f21142de883691af21844a287c511fa184c11d85ec8f4f32046208c550ede317c1c887770e921ea43a2831306a6149467687a7199227243fb8ab5062113ae3378391139219dc3f28cc90ec213aa104c4490e0e1eec10444ed91ca0c742764891918617f2349cb2714861a4c159486598aa1dbc62f877713110c963b883248ccb3364277463b859e11ea31cc24712a913be3d488648753126424f8838833f154c4db402991d61f7401441638e7a13ba014c8e711ba00a447588a507521cc4472837f0e8e164c47188231536238415181628053127c0cf802889df0ebc674856d06a507463f289410e8a339467383af08162ab41a940298052215a0cfc8eb0fba00a40cf88e711d61cc44528895149e24b41af8a5d11bd067e473815902ae2374475819f1182074447487d309de277c332459391d61cfc46087dd11990746493815502a203b4470419f91ca239c475815702aa05440ac88dd11c6262c24f819f124e23840a8815501d9067e474859311221f4c42284ef03a2199431d8639033e0964098864911ad249e46e884b02b2249c380815711d623043ba47e18e8a1f824adc3530625249e46e88eb1536249c4738029125a0d7c52e88de924f2374475815502a2239421e837f11c62a6c411409d949a33b429287b913920e44664844919b202721fcc3f913910d3e422834e8bab16f449340cb819617544ad4ac599ea1492561c15702b21dd255acab50cdd1d7e033875e9583103c218402991ce00a4475863708bd2ab62ac8aac92431f8c490476798aa1d9a53bc7b90f6a0fec53b49958e8a26523f0c7e106252afe3dc87b5131126b63b7866f07f6259c4b0465b88fa26b22fbc5f70cb52af614b8ad892831f944a04881999211243d3830f0e8a220255dcc490ecd059e0b3835295730d4c1d74ab78fca1ea41fb8cd4955b27242928cc9061d2a7666487a68ecf1dbc62f83910ece29de3eb87490e8a29344cac31319da1f8234dcc8118aa1dbc1c887d70e8a0c4c1a9852519da29343a4876718be312429a869a93130e443a489618fae29344a0c74519da22061d787e18a4a0d4a0f3c40f18ee079a218cc7508611a9e3538cea889311243f047bb8892337a3d4c9950fc11e9e4ca8cde8eef319463d476f98c61eea3b3cc6318f51d0e3a187768017002c3bb47459a3e1d9a39ecd1f0edd0d4e68f83528bdf1cf412c45278a4e23a2142c28511bd16863d488ea825b04b42f7405f80be237a0edca7703b50bc615182f088c70ed4231438f891e0e3a1b7c94111d1049e1dc81268217042c2d042dd955a238a014c8eb118618dc47383d1114a1f742fe802911ca28043a2837f05ba238c1d0898906de217c41745c18b82237203ec31d00f9117630b85e6812f1f1c3d3405f812e017c22e450b85462582158c2b1056e0312234c4851349109644085750a150e3e2128469071e08b2512c7dd144929fe46d85550b8e0c0253eca9d1485291e4a28ce88afb217c1ff451b948e26020e9ca7f0afa29f20d8cb3b11be1b9445981d30362047428d404990f2012234dc80514862fec34d4ab5822a0d42559cb5303c62d42506c0230042284a08ac111022a28324a6c12b025a2832399c0190036284a1d5c8e509020eaa28dc9bd1299031e063843a8757146c39983aa943f23ac4528a1e956305b412e4aaf89422a92553c669189100de47082a305f200da062c0c504ad016e1d0805b10f10da600b801505520da228fc8b31301016e02d80d8895b2394398851e83a7238c45986e503a62a9a11bc8e70dc608dc2564a258b8e2892556c9fd0e292aae5fc8888904f209c2504aa9886a0d42553c667036129b61b3870d856a1c3252bc3b310fd240e36288ea9113285c52b48318546238a017c02f007614ea015c02b006a14ea2bdc4270f8229b441840bd817a0304229457391d2177c45c455191be2cec31a88888a53237c59e85610a51142e2b9850b0af6154238ac9e712061c52552c56107a9139e27388f095471a6c4d440cd91b6039406644198fc610623e1cbfb180a1b946068c49130231943e183fb18f231ec4f0c6b318ae317a266c53b099a03823d7ca1b0f5d147e28f88e493b728c44ed46718ce22c9c0f248f391ba278447946cf91ba212c17d430780b20c1a344c68911c91a6634c88dc89d70c3c27546998d321b3a2b3c23b0acd2a861c4836a846f08dc2c144ff97f617c213ec8a709fd028e051827c80ff06ac03f492f843e24bc10d42f188aa015c1d082f08457237c11588ce941b283447086b711c5284e50988e28a6f291c29b4a9f91c2096c21d8036864b) (ReplayFast.packedGroup 6 0xb3639f88c112de1f7441d8678830b0b2c16683c881fb03f4472859b0bf6238a07ec8e311ce046c2cd88dd11b609140d1899909d216f442585e70c220bec0c2848109a622a439883b30f7a1f7442f85fb08f61ce401c83451176127450a8473110a03f436886e10e461bcc24382cb059a0f1a2fdc85f07421da448888dc893b1cc442f87dd0346236c12280c3043623742e8823b007211ec2e0849d1176232c44281470aeb15d4281459b91c6238415185fb0ac21dc459382df064a07944718cf511ce046c2cd88dd0da62cbc57688e911c22b6423884a103ea2fc415183a1013630fc398872f16ce0f5455587430d4211dc22d83f71902134462481de8bf723941bd85e08767230c43883b314a9166e47188e1054617ec46d811b11ce1f7442f88dd0e621cbc56c8cc51902238c52c8771164e0b7c19281e50e862fc435088e10d6e30143c88b2f15da1ecc3698b67152e23bc42688050d662fe4268851b0f720e4445483ff19aa0a8c67a88e90742026c61f8c49157e1ed467287490b36293433381d10ce615a453782b28bf723941bd85e082372c9c59e88df0ac20c945978b45023611e42a1caed1101127615c84e9109616f412283a1142a026c4cc85f3030a0d1208dc8dd093a21ac4718b27064a2cbc3b882df03ca288c3a184110d56237424e8c0513fa201446d84e91096150c5b386d311ce33d457687b30a522fec372851b0bf61b4c5938529180a236c274884b0b7a23a4471861d0d2631246258c3f02362fbc151837b0bc11a4e47483f7190233d40ef461d91ce1acc3dc8c0519ea238c66a87dd10be00e415c861d1892312c61f869317de0dec2f0469391d2320466283510e6604544a2898918aa052a30ec85f19aa331464088e70d661ee41c88cf511d21ed455f874919ca293447f81d118aa317a2fdc8e5188231242fd87dd10be00e415c861d17de0dec2f0461d8b7a23a4471811b19ea331464088e907ee19cc3bb874918aa1dbc34945fb990233144748cd50fba217c4328ce519ce23fc20585590f720e442fd8c5518bd046e46f81a311b60d4450687330b5a091400f863d1332284c2ef810d0236179a24ec54311ba237c47188e1093a239430e87f711ba150c4708bf117f2238c5938325165e1dc416f81e514461d0c20886ab142e201424e88e518822aac30e88c111d216f466a87dd10be24dc194834d09a2312415c88e908de238446f81a316ce16f43698cf5198a238c5938aed0f660dec19385290b5603ac62a85690b5a317c3bb88d7135911263dc89c9072211223fbc8e9118223844728275034616f4151837b04ca13b43ee885f126e0d342d5868f004e030a30ec8e305460dec2f045fb8eee1d2466288e919aa17ec432449d91c62c9c1928b2f0ee20b7c0f28a230e8610443558bf117f2285c402854311ba127430e88c111c6238435b8bf116ce1b4c5938aed0f6614a42f888b30a3615a462587f7187e23841bd88e908de0a8c46f81a30b7a00744f8801f065e1f7442f81dd069a03ac34a47f7998a239c35987b90f6a0fec46088e919ea19cc501837d08623154337461d91c62c9c1928b2f0ee20b7c0f28a2317e22fe450b88e10d6e150c5b388dd0da62bb43d985290be222cc28d88e311c22fc45fc854311ba1b4c5938aed093a0c94597877105be0794511874308221aac50b880519ea18723d9c47115b118761518c8111d20fdc5fc86b716ce0e8456c809b08e230fc29485f1116631240ef449d8fba239c398885f0d66238c5938325165e1dc416f81e514461d0c20886ab17e22fe450b880511c21adc46f854303462d9c46e85bd0da6158459e8cf5198a23a457688db0546127446087ad0652198c1a68c0509a21e8c28d8ad90f7211c4294856918961ed41fd861d048a266230ec6d311d205dc61f8a6f0c39127647386b311c62c9c1928b2f0ee20b7c0f28a230e8610443558bf117f2285c402854311ba1b4c67a8aed09a2146c64088e1054633545b38cc507422b6404d8471187e14a462485690f6a26cc3a48a4d093905de46d827506f61d6c0bb461d99aa1acc66288e915da296446d8673140625841be8ce519ce10c447f88110cce103a2fdcce5149a23fc0e8454391ba16f447188db11861a743fb88e5108e212c27485c10a8e0e843b4891110fe150c2fd83b30f661872423c8e7136e1fdc47288e111c60a8c1bd85e08fef237446185bd08f6239c4db88e311c20a8c3fb8c3f0742026a3fbcb27064a2cbc3b882df03ca288c5f88bf9142e238c3fb874308221aac40284d10a36320447483f719ea31240ef47f7918623742de88e711c61f7423d89b7143a238415c89c711c6239c46e8aed14b22b6466a85bd118611ec5f88bf9164e0c94597877105be07945118a170e86104435588050fba287415c89b70da633d435984d10a36211c6408b3d11be33144748a6f0742294404d89bd01f630fc3fb49c791ca0dec2f048479902230c67a8cc511d21acc3dc83910ad2312c4d987b5138d07865938299108d00864de83b0803f237c12281a3003e00840f08929045526de46087dd146e287451d89ce8fef21843fb49018a5215a2402ca110a6e1adc4804067964e2964238880500ce236a260c8c30fba298426087470b4916ce2d9825c932b2c9c1928b2f168a1dc416f81e507b6211a0c9c193156123b60fa8a9507b5))))) (q (q (q (ReplayFast.packedGroup 6 0x239447388dd11b613a4398854d06b1073e06185d1083a212c20981b70d9e134c1a28481053e11cc13b83cf0aca073c12e4359918614ac32285fc80131f74004413f84d6251a004c8e511ce236c0048359040a237407e813f05c3208440f82d18dc609f209fc2e111b623740048359117e168c47287ad11ce22941c0824b074604fc47288e706b2236c46e800901fa238c15283a105a104fe42f821704fa23e409f84ab04761b8c1bb43a3849606b442f88f88703238c07e88e706b20e8446d88dd001222fc47282a50a220b46460896f144e106c44d83410aa6137c41982d085c3236c47288dd11ce00241ac85a3114a1cc4460845f12de16f442f85890e72226c0b5865105c2067a1acc7dd0ee22c9c16f832503ca1d0c5978a2308222cf45a288df0ac2002447186b711ce23943598cd511ba1b4c61f8cc515da23044358bf108ee116c09e8b6707aa2b642a18bf91556290c3dc85f1116631243da83fb180a15a43398a0306b233242188c550cdd0d666628a4d0fca2cf453788e914b2236c66c830f0e7a13bc1d78ce519ce0d4c40888130ada199c3538c55085104f6452873111821b9c0b587390b7a117c46d87ad0d3a15541d08a3b146e1a0c4d289cf08d227942338059099a15fc4af856b0eae137c2f740098fba04f400480fd11c62a0c1c483a111ce23741ac88da86ef13dc26f816886b322942d185fb054a23a42de885f144e0ffc400834106b216f4474842708361074172885d00b20b04304806d0c5a232a1acc511049622c418382670ba623141728415141d04f666a8cc51902238c07e800911be068c62a88e511ce1acc61f8a590ee22c9c16f832503ca2d9c477833f165e23743698aed0f662abc355845b0f2a0e442948bfb1112052c3a48a4d0fca091406185d115b2236c4cc8561167a29bc4748c050dca312462f89c91992336418783c10e7a19dc1d7866f06a615a41ac856d0d9e291a004c7dd11b6237434e85b901fa238c54188e7114a23943988539110a222c42f80090b461ac424686970c1622f434885750ae1002609e88e311d203f447288dd18aa2a0c1bb83810742243c6408427054a239c3598c3f198a2c9c1928b2f0ee20b7c0f2874311be2cf4511856103461b745a285430822088c23c86ab08b61e541c888e5114a1cc429c888b11d2315446d869d0d66335461f8cc511860eb42fe86470d1614ac5f88aab02961d2452684d11892317c4e48cc919b20c3c2778545001211342128421077e260a09ec8e30982237407e88e318aa2a0c1c4890f1902239c66288e50d6630fc593877105be0c940f286d315da2b642388b2f094223b43a1841111be158459e854308f21aac22d879507222294398853911c60e844748427054a3354461841b083a0eb42fe86470a5604f45f88aab09a2052c624874918be29341d1442591b610943b2894488d3231c42f89cf144a11a22fdc2a50bf50e8e4e48cc9061e199402682f905d104f646d869d0b721cc427282fb0c56206408c829f04ee25ac1d1813d0e3917ee02682f9118907866028c0d03c1121e2d18613027e18241258986839f1b840e78486888b1cc447343598a6a03ec1ac416b910a05aa07ec0fd11d5046e5938325165e2d142f186d30ee20b7c0f288ef15da222408d8bfa87b70704229823b09a50a4e1148908841328c4488411b94de019a07ec11b11ce03f40fb88dc80432c9c1a88a0d0e66284c407802083ef23043ee885f08be24ec41c41df83220a4a0e8c8c10fba217c2c4882e81fb238c1d088dd03ee237447183a10bf603f461f876910be244207ec8db11ba17ec0f68b2701fa2cec2a18325165e2d1408d88e711521cc41d98b670bc61dc416f81e507b630144fe88e319ea07443a184110d5620140ef8bef17f2303414c851b15b216f43698c81198a23a45768c4904121f7442f847b05c61ce448888bb0e0a29bc27b806701122aa20fbc8e501360ae415188e110be24420f6c5bd0d4618442e041df980a0e84640898505460e7400e837b070230fc16e81df18921b945218b5116a607dc495893f03d9077e47483f703bd07b60f684448bf7238c47086b711b6046c4c2837b187e2c9c07e8b3b0a860c945978b4511ce22a446e873107662d9c2f1877105be07941ed8bf117f2285c4f3874308221aac29b8ad90da6320447481d107ee33d45768a6f00ce2a8c62481de8b37230c52b8870893b279c38a8a0d0e66203c1ea41d18236239c3ee84e1068230142d1885f12de33545938325165e03f459d8b4519ea331447488e30ee20b7c0f28aed059a320426083a116ce0cfc4778a8111ba1b4c2de81d112220ae4382876914de13dc4728c3f11f21acc22d824b06722b642a180670bc61b9416e8c49157e21844a280630c2627da0e8c771164e0b7c19288e30236239c16684c116ce0cfc3ee81e511de2a046408c0510be335459780fd16762d1467a8cc511d223845f886b7130a21341bd8a1111ca30fc35989e70f720e442a185e309a2312455f87b519ca1d2447f8a4d03a2315462f43c989720b4e38d890681fb03f446e82d30e02217c48842d391b6238c473811b01fa0b3446e88bf0e7e068c45482d301fa1f741e442d391ca1f7447088e904ea2304374893b0c3e10e415180c306f6024c13282d3004f009c34743c98236239c46e88c11152188449d885f1071) (q (ReplayFast.packedGroup 6 0x22fc3f185a3114e239c39f80f101fa107406440f190be144413e83ff04961b8c07884b7042e0b8411d88750d2e13dc296816f09be12a43cb816881df0ad403a40c9819201bc46f88e301fa001446e886b01dd03c646f85a3096e229c0d6887702da097c46584a50c1609f4371882081df0ad4474846f11c2109c1bd88410b7a25b44e8810d11ce099c18d831d0e4e1f741258375047d032647180fd056a001403ac3a1013501be03a88dd10d6238c07e800500de01d447483bb077a238447388a504ea254c15a837b05b61f8c2378093048a02e436687270832097c21d84fd02261b8c1e3840b0ff9030e0ee843a80eb23a407e806f077a068c471863d000901be47180fd000a2374037886b00e902e60d18093128e030a017c02f0a92096a03cc1a308de13544cc8947010a1af40e483da80eb238c07e8005056a0e8404d406f91ba068c15a88e908de23842538275084e0dec420806d0b7a25b413388fd0476239c2f688a511961b8440887dd0ff9009e474826511c2129c2318427004d019e1d0809a80430f7408b4005800a23aa004c0670041001647183a111ba236c07e8005001201bc15a844b11c2212c27488e50f7a16f40f6839300ea2304380821d097a1afc47388a9040a25542a9842d09ba067c33680590f921f1c35482d5099208e44858729110a1df40ef825c80eb239447180fd11b600141c98a6f187e29643b88b2705be0c940f2874311ba1b4c57688e900122b642388b2f094223b4208806f17de11dc22d88e107ee3314640890f1506239c62a86b311521e541d9839116ce2a5c5fc8aab02961d243d48c05181a01d447282b5072616f41d0844b11d20ed4470884b11b613a40d182450186266449784130d9e06dc2698229068a11cc14f83cf014a054c05c870e80eb2cec0d880671892008462f866f139219dc66487070f7633bc0b1406f8fba239447180fd056a236c002800911d20e4c1d088dd0b7a0ed403781ed00ea2304380801d12ba124c41e8473110a222c32e83c911ce099c4548741090a18840cf89dd051213dc329864f0aae2a3203ac00911c623a403780fd056a109c2258a83058e0b2c45c83df10b901be47288e301fa236c002800911d20e4c53786b714b21dc459382df064a07943a188dd0da62bb456c8471165e12844768411076a0fdc61f8cc517e211dc22d8075167601e445f88c116ce124c54b806708e62aac5fc8aa30cba285c62484eb11ce3154359814b18be301400e86250f86280c40781e700dd01e659388e311d203f4002800911ba1b4c1928b2f15da2b6423884a10ee20b7c0f288ed17e230fc3a1841108ee116c03a8b3b0a8623941c98a6f07ee331464088e718aa1acc454879514aa0e445b38a9700ce046c5fc8aa3029631243a48c5f0f52272466487bb19da1cf41d783530ada33a438386770ad219ba037c429199201ba03ac8e911ca0e4c1d08427076a239c0d18245115229544978223045201d446084930c42007423986550ca2197425c806300b227aa03ac8e511d2118c473824f0742109c15a844b073a2a0c1f888b904d60b044a386db0fb601642de885f090e213c31486590902126a002c7dd0009017e46f8079003a05ec4948a8f0cba08aa002c8dd000a21ac61f8b2714b20c94597877105be079451187430822237c2b08b3d168a23a4471800901fa239446e8445000a150c23c86ab08b6239c3598ad914de0ed41fb86d3198a2bb44708bf10d6e2aac5fc813d118231543dc814b16ce04241fd8a4308e6197455184eb18920ec462f866f140610c466487bb19da13bc3838c050851001646f80fd11c6239422288dd11b632040d182451506239c4cc805f09d2212c269800516ce15341ac405f987e2c9c52c8325165e1dc416f81e514461d0c20888df0ac22cf45a288e911c6002407e854308f21aac22d88e711ca1acc56c890f190229bc1fb88dd0da6331457688e117e2118c5558bf918aa1ee40a583910e921ea402f83eb1546312462f89c919921eec676873d075e0d4c2b68ce90e0e19dc2b4866e800b3154474800907ee331461f8b2714b20c94597877105be079451187430822237c2b08b3d168a150c23c86ab08b623943598a4317f622243dc839102961d243d48ad9088a29bc07e83b511ba1b4c57688db0b7a06dc36785c1068a185c239818517de26a46248c5f139233243dd8ced0e7a0ebc1a9856d19d21c1c33b866f076226f407d8667000a048202fc8e9084e237c12283b5137a03ec293857300be04fa037c7070f760c42017c0f100e900ae4708ce519ce1004203840b00d211f421d846d0a3a0134015802f034201ba034c24500ea03bc064806880131f7400488e111ba21ac0b84021964e296446d835100422534141893f123d05c647381cf0b46301452c8771164e0b7c19281e50e8600245f786a111c229bc45288e50e621acc66a88dd0da630fc66288e911c62cbc57688db190205c45b388ef08ee116c1bb87b9072216f442f884b07fe200462a8ad90322052c23886670e922a5c1598a4d0dca1f946248c5f1392332466c830f0e7a0ebc1a9856d19d21a9c672867708160cf433741e197f207821bbcb6705ba2a5c3d941718b46236c27487bd0b721a7424686b10d2205c442f8696839f002446f82450346237446d88e109d223943de88e7114a1cc407e8999039e) (ReplayFast.packedGroup 6 0xb7c19281e50d422d9c4778477180a213450880210236127c1d082a3136a01943598cf5165e331447485bd006630fc4f387b90116238c02588e116ce046c0108005093e0e8415189b500ca16f40e8408b91be2cf42b08b4518aa0f540a584d107f6312462f8a0306fa10c433785691486150a019c8e1054623a413a846f011623a42378275003a0e8415184390e36187c46a87090cf2237c00f81a30126241c01980ac811703ac034808b0ebd01a600e88e90bbe25d434a406594b21dc459382df064a07944778c4100962fc459788e111ba1b4c5378aed15b227a454b8aab02ce1a8423b845b11d2001447183f719ea331446d8c05003a1344624806911c20074472837b11d211bc13a83a105460d8c03585df01ae239446e85bd11d209d41bd84ed07420a8c21c871b0c3e235403287090cf2237c0d1803281af0f1c07581130c0901a664087a718aa07ac62f81d301dd00be4a184c88057238435b8771164e0b7c19281e511de2fc4602884d11be15845978b3d168a0f54268878f02ce1a8423b8a1111d20fdc6628543148615a462587b50e92112462a8c5e804f10e414a88dc8043046c67a88a510be1f7401089730b9a287415c8027005e1cc45478621136e14e43458c8111ba012c470897310be23a42e6834d19aa236c34e8069187e238c02588e10d6e2c9c1928b2f0ee20b7c0f2800512e610dc5118bf1180a21344f388db0d3a059c350847714222cf45a281ad0d6615841d08cc511d2125c0158a771892134423c854280d31d540bb402f90be1f7401085cd004e238c025800511d2239423789730422125c034402791be18fc46f86b110e9008646e88e30096046c42f87dd000a127c24b83a111c20a8c4da80f5114a1b9c239812111be01a42b08b3d16ce1adc59380270236217c02588e1000a127c3ee88e90b7a0d3441c80d711c6125c1d082a3136a03d445286e708e6048446f8069048a2cf45b38cd514de296446d82750eaa1d6c1bd89d901d6008464087a302ee15bc11d889d005d009e61f86d30d662fc452c877102ce0b7c19281e50d4223bc23b8b2f168a0f545fc8a170a6e33d45378aed198a23a446d8ad90a86290c2f888b30f1e1ee462487b507f630142b480270ce604740958a030cce2b041be40d791ba238c1d0804b11c20a8c4da88a502361f74002849f0dce03d409088df048a217c24b849108e601a447485bd069a035c23988e30742012c47082a311d2236c13a87550eb60dec42882db13b203ac51a802f0acd035e61f86d30d66158459e8b6719aa33d453786b717e233145938a5911b603dc64087ad06b6035c01340698742238415188e911ca09d41bd88dd0b7a0d3416d82f705ea04c4472808b067601a2098c43b02262a6444e412191c60e8402588e1054626d4452811b0fba001424f86e70dd22c9c5b3885f19ea236c32185a3059a0ffc4b782cf024226c44008c81106e04dc098813504a6065411e825507ae29a4304864b0d5e1ad459d8b5311ee04fc3db887d0bb22372010ccc511c21adc5f88771164e059c16f832503ca1a844778477180a213450886b30ac22cbc5a283d509a21e3c3dc839119ea2bb447486d315b2150c521856918961ed453b874902c600820b3c2df0e8504364708427054a09c417982da81ef33143b882df064a07943a186a111de11dc5978b4507aa2fe450b853713ce1ee41c88a6f11d22bb456c8543148617c44598c4914ee0434672840101ee0ec2013c77105be0c940f2874317e21a844778477165e2d141ea8bf9142e14dc35989e70f72134462487b507f6301466a8aed15b2150c52185690ce6280c526837d0fca10c43a2840f062626f401340d791d2099c2e9856504ee035a0b1c37d01f60fe209fc77105be0c940f288ef18822fc45978b4507aa2aac3a186a108ee116c66a8cc509a231243b38ce5022e15a43b5413d80b21832090c4a505a213ea08dc499000900ce1d083b90df221e40298033050a0b92019c0330c01045e6208cc511d21d9c6738813081615643dc8391021b331447487b50ce61d244e48a4d19921f9418787e081fb2fe40a58c0d0e9222cc43384488097012c46e40f1989219cc077c7b51406112203cc8a9076501be3a2831318aa059a025c8eb000a012c2de849f08f5009646f88a9109616f4274859b0d3a0ecc31f86b10402084c10882b90e0a1b3c26984f31432071c131859d010a095c145802501f1019647488e508de197400e827500d6241a025c499000900265378008804f196c1a9400799aa33144748c6b18da0194359878908fa310455d400591c603f4002806f11b6012c47488e104ea001c013837b09d9012e47180fd000a01fc03788dd11d2236c274804b1096099404980790172251c2318a7e80ff0ad403a404b91ba23ac00280fd00de23a41da88e308de236c274804b02ba057c15a8265074210f4425894700fe2744042837b0e02104c36c8a1b0f5e0c2c300404b91b6237c27487b101fa23a403788e3000a118c425870114b61bd410e826511ce236c45f85110496238c15a88c1074216f439f88a901de08ec34082170dd221dc40d81af0fd6097c029886304b2110402540ef91521cfc460884b0b7a236c27487b1036e1b3c3df85530a9e1e6c0ce8954819316e414e851080df23ac46d88e301fa001403788e901920eec07788df11ba))) (q (ReplayFast.packedGroup 6 0x14471805700421f7400488c3074200d446e85c700ca0a8c1bd804b08de001c46f825b113a080403a406591c60a8c17c8a4b064d012e471885b0e3603aa01ac021114a238c1d0802f00120a8c46187dd11b6237425f86f70d3a171c274884b10fe2a6c1b885470e221c14103814f1401008e3ee88c3143a1c2c3848a40801300bc3ee8cf511c6008435b8005000e237c12685610ee22c9c16f817d167a29bc66a8c05198a23a40b38b6711de104454082a30742179446e8ad90132025414b802311ce315459788a5136a2d141ea89fd100a01ac4718771164e0b7c003817d02ce2d9c47784111502301446f8561167a29bc0028ad9052e2cbc5a283d513fa201401082a30742179447389b5114a31544748cc519aa00bc01180570a76025404c88dd03461f7467a824d08de0dec2fe8109006a006c29a81dd10c2012c268806518821acc3a9832f0de22744004879910be0ea201ac8e305460e8447389b50fba0dec0848a6f052e2cbc5a283d5114a179404c8cf50d6e335452c88db0876268c1a0885f0dde160c41c88030ff61d4c11a879903063104333898513ce020c54d869b05b200d4430406b91ca30fc4f3806b11c60a8c1d089b5114a012c2fe406b89a2312462f806b003614d4430806480d7239c3598c550296280c67a8cd513460d0442f86ef0b0620e43bf879908fa320404e406591c629643b88b2705be05f40b388ef08222a0460288df0ac22cf45378297165e2d141ea89fd100a2fc45fc84d10a361dbc46d8c4918be1ddc1fd87d70e8a0c4c1a9852519da2934501896703a619bc041890080971f7454d803306661e0a017c005000e237c474810711c6113c0108427054a093402b88dd074229cc057853101420be4472827508de0dec049805f04b6044c017804a80bf2394393831b00d5012e03d88e8805f0e84126805711d2107420983d902460bf4472402191b6008446e869d11c200144618a7f1492238c54d80a100fe2392010c00711be068c470800511c6015c46d88dd005e0a740ab815102aa1f7442587830742179454d82b1018a1c7c31e83670a7600842f08229044626bc05580a508b2111c079839502320e64080842b087d00be46e88e1000a2a6c42b402b893e215a013c3a10a15007e15c885a800f229c471801f000e18fc01380070c7e117c473402787421f7446186c51402142c472400791ce0014453801f0fba23a456c80230056238c31c85e50066009c10681fd0922125c46e8a9b013229cc67a83a105462d9c5378b27136a1ba45278473005e0d042c18c5510be238c35b8c0514b21dc416f8297067e1e440f288ef17e221345088c81114e335466288e911b61fec28987ff0caa193411a8b3b0aa22d4c33383d509461344521878f000e15a40048c4b19ca11f43bf8116805f238c1518913134607a44e0402790be239c002801f11c600ac15183a10c72179445387dd15b2008c01989b5149e11cc1238963043e088c5b388dd153629cc0138341144d009e47186b7180a29643b88b2705be29bc14b833f0f2207944778bf1109a2844248849719ea001431c83a10546091c5978cd5198a23a446d89130672268c4848861050614d40898405004e1acc00484d1152e00bc041402791d2239413a8027078d00ce47183a10546091c288898506ce1b6c3a389490dce029c0558473141e244a015c8e30742001400f802b11ba07dc473402f87fe199a015c7dd11c6015c51c8341144d008e471849f11820a8c2f2885702aa05440c48020803f237445388e311b6238400f863f0d3a1f744618a7f14022a6c1d08a6c803f239c002824711c223743ee884b00462a6c5398511003e0a743ba402391ba2384002884b0fba091c24f88d30a220a7400f885f1069008647183a10b4a1b6c4e189f8803f001447183a1048e144402b84e1031219ea002c00511d5003e39881088013320435b878f0f720e443eb806e800b239c46e80210096238c002811b001200ac359873112e633d446d820b0402084403c800f023626dc004400f8fba320447086b717e21dc4593816705be0c940f286a1180a1e445978a23109a284459e8b4511be158400e801f07420a8c2e688e907ee3314011802f001e315461f89e702961d242248c5f1892134423c8542804723a400e85df00be008c1698684805f1c6c1e1889d120d00ae00480210096238400288e311d2236c472827508de0a8c1d0801d06f6099427682010422084c4da807911be007c44e8127087600ba004c7dd0011003e46f81a307422384151827508de0dec285832705b60cbc00f80c2801323740198c8111c6012c4708b6702360084002849f07420a8c4da80650d6633d4015808b00663204010804b11c2046c5b38005093e238c1d082a3136a019447483f719ea22a4249862108e606b40078c3f15b216f436988e30096238435b8bf114b21dc4593816705be0c940f286a111de11dc602884d14221acc5378b2f15da331447488db13d22a5c268878f0012312459d87610ca2195c2b4837510de07ac333848112ad0026602899515561dc459382df064a07943a184110d56116c4718aed03c20024078400f8922125c1d088e1054623a413a837b04ca142c07582db065e0c7403481e90d1e070c00781f90e4d022e002802680672374002836306b6238c02588e10d6e2fc43b88b2702ce) (q (ReplayFast.packedGroup 6 0x2860088368813b13c44cf40958b662392045c5bd0b22183c53c40858af21412041c8dd11ca211444c807b91ca14841b082fb090501e64cc893480df1d1c39f891480d7184430a86c880d32244475406589d21a9442585bd0259010647587dd0081017e43c807480771f4c01d402f91d600bc374405d91d623043e986e880b7276c470405791d622943e7888f0e6214e200fc8e1003e237443588ea805f265c28a401f80ae1264471807f005e239c00188eb003e236a02bc8eb11c223743fc88e3005e000c47088dd11b623ac473801f0baa0ae403a401f8fa6238446e885509d2239400f87bd0e62223c36b85c50b1a170c30185230631013e472888f0d750086010825880930f941e24007941a001a017c02f0b26239a017c02f0fba23aa017c02f0932127c47088e7008323ac23d85cb0b9e1682017c8e311c2236c46e84e90d4a239c475884b071a23c4017807f11b6238447388eb11ba1a941c6884b09d223c4017885f12220ae403a403d90be12cc104403b9182282a019c24712920852017c8e50f7a12b2015c76d081900960f188a280472c9c5398542804313dc27984b4803f238447287f30dae1ef444785af146100761a288e4803712c434640198e9a1b1a004c43d06f60dca003c73303de26fa002c5e507421b6a001c8eb11ce23a400380050046006400d89510fc6000c39888e3054611542f2863900ae00741d08a090132241c264834107ce0f8c08982f705ea002424b849103d2203409d8473032e0cd424588a50b05002600188e30546001c00e83a1000a115447480230032006c1db8639120e0a0c50483e30682015c26485e50132091c3f188db11ba1cc4446825100122484454849300661b7c2c186ef0e321e6c4cc87510285006e47183a10035002617c82f311be090c0d181290b5a233c0eb84750012114c11080411291006e00280070006008c00c88e308aa1cc41518639003a241c32e84730cc500660018007000a238c460849f0546015c1d08a09130a132416282c107d20f7c036400984460a4a001c8eb00121ccc00d801917de29643b88b2702ce0b7c0028a6f01f62af40f286a1147e301459788e9000e0494471804f074214cc01e84c905622cec5a288df0006008c473845505ce0d0439885e5013221e422b85830ef626740fa884d1422120413082b519ea2384267824700b60ae43598c550a6a236c3de83f7198a237456c850f09b207ec0418b6700ca08ec3a78a9719020ab461f805e801323ac011800511c6238400f88dd125a05540ab8159000e179402b8933074203744a4887700ba1fe446e88db11c21ef40d389990012008200fc005004a008c00388db11c22374274884b0d3a00bc2a688dd11c6115431c80570742091c037806b04b6007c1b6402591ba2384002885714e61fe2011c007000a238c22a8025009e008c17c802b11ca23a413a837b09da252409280488057238c14382a105d5008e47588dd0046001c4748005004a236c47088e511c6099422a812511ce00ac10781ff129212fc0428a32805713a434e884b0b8e0664027846f009206ac04286bd097e179c04c81190382073446f863f115217da011cc41004a1ccc6028a590ee22c9c0b38bef16ce14043c8845b11d2001c002812511c62384027845507ee331416f88db14de0e8453980fb048e2af42998cf5165e079401e803b11de0ba44e6884d0572016c158887913ce2cec13088dd15b22d1425184e91096008c6248069000a237412388db093e00ac4cc81590bce17fc283406980ca32045618247031e0fb43b3406594e60d9442b815900f1017e16e80fc804b2394474802504ea0014471805708de001c092824705e224cc151837b07421324276805f054e0b24034402581162394002800711d601ec46188e31266238447488db0c72239c46e8065097e171c42581190a8e009410781ff012a2522012c8e911c6015c1d088dd09d21a74092893311d611bc04e82110402125c24881c51432021443c84c903b6009204ec8dd00ea27cc38682610fc601bc4a74095810a286203dc8db11c60ad447483b50742126403d809a8117236c4748005000e239447588e114e6022c04a87f911b9025609288e30742091c470805700ea215c3b4805b11ba056442584e91332141c2ff85e68117236c002800711ca23ac4708a7311c60e8403d87e31322237203dc8e300ae091c474846f08aa237447088970f621c040fd8a5b04ee02b4035407991c2236c38f88dd04761e0c503830080df091c02b8455023e063c410845c80d7238c031817f04b5019646d88dd0d3a29fa025c93b02c100d63b687ee805f238437f84bc804730142f188b50531008647088dd109606dc47940098aee051a003c8eb11ce238c1d08005000e237c126805700c6238c0108035000e001402b83a111ca1cc445287dd11be093400480030036268c1a0885f10061fec0c184810b06026406c4009806a30fc3b88b2705be001c0be816714de2b6414b8b2f14461044540845b11ca1acc47180210d6e30140028057005e00241d088dd00962fc442689e70f72230c67a8cd5198a23a44308c5502960fec3eb802319021d245268ced0a4a0a441a983128097238c15187dd0dee212c54d850d05d20b1c1b54035800e237c0d188e30742001400388df049a015c0318035001200bc011403591d2) (ReplayFast.packedGroup 6 0x6f405181ad034607c432f8129024e14bc473412991821ba439f88e6824f23a423787e3065a23d4515405f804e089c046811f0742017c3e981270742026c44f82b911c2210c3ec885f0a0d017e47480c7022611bc54381bd035a068c0d581f100be21e4531865f093e1ab450088e704be04da093c027044e023424f888711b21d1c5008a4f035a29d2091c08d04de21dc500862104d1047e45488e6816323845f886b701621e4207ec87712f2095a079c58105fe176a075c29715da1b4c09340e391ca09b434440c783520e7a04fc24b0d6224ba04ac0e311b9021604f859e8007003c001407d91ca239c39688db0f5a003c0018077823a04ac04a4075893201d2032c7ed0a3e105c075404195da04c2014c3af093e0c4a013c02911c6009c4734029805223ac3ee8747093e233447340278052126424f804111c2164c47587dd119a1cc401388e480c71fb404284170eb9011e39888e6807b1f4408f402991ce23ac031807d0c6a238c46e8029007a183c07e803f0b7a08bc03286990b2e19ac454835f12b2239403b837f008e164c4f9406380fa00f446e85bd005208bc34c821b0496239c31a85970cd624341454029807a0a0c01488dd0b7a238447182a301e6031c21c869f153e217c1ba8629049601641d0806281e7237401e88e9024601f647588df11ba00f430785bd10be239c0948699045e03f4435854109c603cc472837f00fa2854488412991c2239c2c9889f11c5031e47082a3070623742c7860f050616f40948361063200fc11d80c705b104ee42f8306807b238c46e88e7007a04ec09e835f11c904f6425885f0b7a0dfc09e859311cd04f647587dd1506285441a413b91c6238444f859311cd03f646e884b10a500f647588e711c623742c9813b109603f401e813b06fe2854473859311c60dfc411831b063a237409d87df0fba2334461885f11be24444a382270a8100f647284ad112a0e241d58a83007904ee47388e30b26227c470407d82ba057c24c87d500fa0afa09cc43d0d0d04de297832c8263237456c8a2e825b1c04414412991ba163c0ea412793d200ca092c613144213c40a44121890a264a07ec4e711b90286357850880f71cd457688dd15b21b4c4f485b680df1ed44f08776801f239c2c980050932048400788e706be2392007c00f0b26239a007c8df11ce001400f8499001e23ac05080b900de18dc034400f91d623944738005114a225439887dd001e1bb407e882d0c92238c0028499003e0aac47388db0bc20e2403d41239012246a07ec8e7000a205c33140f591d6230407a40fb8fba15f207ac8eb01c6229c3e788450b7a217c27a879312761d2c02e401b953a03d400d40f7824e29f200dc0f70fca040400d831281171f9407b8101075e006e1a980fb19d2006c353406b923a21ba00dc5a91989002e3c0800a800b001400f82a311c50016092806b000623ac00288c111ce117c49d86430c82048a002c00500d6000c4718075093e03f446e400591d60014141812500d6000c00f88db11ca223c47383210eb21cc42f488dd093e22dc45d81ad0c82238c1d08985111a1b5404584e5048e27b44cc8397127218bc00d8279026e217c313400591ce0014092806b000623ac22f88c10c86190449d81228067209c0194005800a23aa019caa51522178a002c12911ce0494035800311ba229c3e6801f11b61cc4447898d149e2a2447183a100ea26142d2888d0116001431c8033014e268a094c8e500d6000c46e884511c60a5403a408b91b61bac03580030bd22a24422812510be16f42d188cb0116182c36a824b133217ca093ca0d0e66203a092c85f00d6000c3e6812513de2372092c06b11ba000c1a78845052a0ae4471807511d601ac46f88dd00060d3c422829511c6239c2de82b90346236c4728731111e17a412285e107122664375893503020972035c8e70b26239c035801f11d60f4446186370fba22944728a01004e238a091c7cd115a202c4d8861f0bde1b8c3f883a48243007c1bd898511c5047e1c88120808b011454e8cd5156e0fdc09240f599aa03d41fb831081fb217c3e6892680d701ac2c988e680d701ac00f88e711d61f7447182a300ea009c24f831f119903ce47588a50fba0b8c4b84045920a1f94079831306a601144dd80fc810b13fc553408391d2330c2d4812280d7239c2c988e511ce237400f88eb06be1f7444a8731114a237c50f811f0e72293c12281ad043601ac1c2898511c501ae4728731112a236c35285bd0a421c4c3e586eb044a020c03d87790efa01ac21c8849010a097409385990cfe16d40dd81b910260f1a042c8db09ca04e40a28084824f236c352858f0bba05e412e412581e601144ad411582961d2461f88e5022a29343ae8ab718be03cc4e483af115603f41a941158e660454092411b953a2adc07983af02360d4a092c5a7128a04860a587d70e9203cc526812082471ea454e80f30243011455c411f91d61f7445d88a10dcd046e02280fd07ee3354455411791ba2114086c8dd119626ac12e410799d203ea080ccef0e7903f66778ac481f733bc2b6404599da2b12021c045008503de6658cd881eb332438340f399ea1d12078c45b0edd03be50887b881d719a44c040dd8cd2312a06bc24b031604f2062c10d0655030e14d88ea815f04342d8400f801e23aa056c16b11d5)))) (q (q (ReplayFast.packedGroup 6 0x118406588e117de213424e814b07f602fc001822711d20fd41f98461019623841f783a1014e02a400881b5089621a446e82ef0a2e01642de85df04ce021c066827b008621ec18b821b062a06b42df803f0c51028e02d831b187e23945b3800f164e1e0419281e511de0cfc5408c0500060cc411383a1014a02a4055806d012a23845f780a310d2104c46e8059043216f442740a398aa239c35987d1198a003c5938b3b064a20545b3878103ca23bc426849d02960fec036843911d2028c64080b6817f2cec66288e911ba02dc42580a3190102de5b3800f164e2bb43c0832503ca23bc40a8ad90a8611c42f181c6814704ac38089250c3d025621c800311d2227c213812b0342237201fc81d10362802010c16502d2060c518889f11c1007646e85bd16ce003c5938aed0f02237456c830d14d60794477805b00060cc459d8815067e0c6c4728cc511d2239c3598c3f18aa05cc46e805b0006168c18d88e501520e8444688e9014a029c05580010e4200740b78177007e025405185630abe15742d18331044e003c47388e5023e051c30786130bae2794240810b113e28f40be88e1017e1b443fa852d0042152c081802508a606b40b685f914621d8a051c4510146168c2288003044e08641e9811908260652051c977016e217c4fb853c812b016c46e803f0636239400e817702de11cc00185a301520e844468331044e003c473811f014a029c05587210186051c307861313ca120444f8a3d11c202fc0ba842f09a60f2c0df81bd014606b433088cb0dc21b442c182c3012a0bb4125813a82eb065408c84ba82e7217c4928a6f01d627a435587d1180a0b740a583fb02e616240c7417386622cec640889f17de071a097c2cf0ba208640bf403f800623a401f84e912ed030e46e85e70df61f0408c8194803b016c00188dd0b460c6c47280a907422234198811f11ce029c0008721025e239c390831b11ca02a41d0888d0dd6016c474800311ba168c08f80a709be030c0a3860f1196184c24186e10ef600742ad858311c225dc04c889f016e03843cc86c0825f05e43768a850a5e146432f81730187000c11384511512027a02dc31b11ca239c05380a900021c84468812f0636239446888e70e42030c02d412f91b6001409881610eb229cc0d6817911c623742d183a10b76137c44686eb119624e44a084508187047c0d285f5035a246202dc31b11ca047c39082810256016c44f88e280b7239c390831b11ca23440d28227023e17d40d6821b049600040618281025602a402d8385147a238a02dc8e10e0a210c47286d70b9e234408f85f502ca05a4140816302b2016c0278175025e1de43be85970c3218320e4c8e9001e238404282f303d22a7c04389d2838f003c5b388e70d663154426849d02961d2445a811b00c601a2013c9470f39003e013800e838b009c007405780ae23aa0e1c05711d505560aa88ea8287050c4754131826223aa025c04b11d504de09b88ea823f047c4754047808e23aa027c04f11d5008601088ea838318ec47541bb8c6623aa0dcc23711d506de54d88ea8363245c47541af94ce23aa0d3c86b11d506964c688ea834325ec475419f85ae23aa0cec47b11d5042e08588ea83330e6c4754197933623aa0cac29f11d5064615788ea831f0ca44754185944e23aa0c1c93b11d5060649e88ea82ff12dc475417d8c4623aa0bdc4f911d505e627b88ea82ef221447541718e7623aa0b7c88b11d505ae43988ea82d3190447541658c8623aa0b1c8b711d5056645d88ea81231f9c475406982b2239a02bc06914be058448188df11c6230c3ee81270b8e009c113870d0122011c02b88e9027e02cc239866311cd04fe47088e30d3e217c1a6405780ae239a034c069027e21ac470413f82ca059c47188e702c2109c01381a302c604fc4618227012205a4435806882d31a7c05984730cc5059e48188de80d304fc0b3806911cd059e471816102ce0e0c24c898482cf1914323852b11c10596474805711cd058e15a88e282c3239c02b800282b33154359860682af09bc4e240cb8706032a0aac7dd13c50516013800e8267230427a4019828a1a2c0a281ad0f3a057c0ae8019087a126447182b50d0d0066472815511be23ac0a281650f3e1e8c3d2879b003223940aa88df11d6047c0a281ad044e24bc125849912321e7414e879f0f362374099814708cd006627b88e711d6047c25286310dc600620aac1450d1616120a2c14511d622944734151834a100a073c0e712fd053e3398432829322d403141478c26183c4c9401980321c5a0a2c8eb0f3e1e943ee86e881f31f3407c41438e62239a09fc73111cd04f636988dc826f127c461897c8263239444785e88257230447541218242239a089c7dd11d500be47581ad0346044c017412992c623aa093c8eb035a068c3108113823e237a076c22711ca044c07641238e7e23aa089c08d018d03de14e85b9042d018e5938062802b003400a846a80c71d7407b806281f316e446488451371037e1c3822c810b23a4042811306dd025604c852d0b2a037a03ec11100f9017e475811f0919017630980f88077009c113808d023e017c093805f1182009c113811f00761f4c4708129035a216402e812304be0254265412980be1f4c4608027044e023408f826f08e61b9c39f88e6824f23a4089846f150e) (q (ReplayFast.packedGroup 6 0x89c0024029806200a402b88dc8053007446f8029093e2432014c02900620c844734029803a237c00288e90052003c492803111ce2754486849f021211cc44e80370056055415c88e3027e2a7a01bc01d11be00ac0ce849f121900ae00e88df000a1744257401d803a16f446e401d80920594002803911c20e0c5f88031120600ac00e8a71001e2c9c1138b67124a217c02f88310076055441b87850926012c4718c05087223a4662847306d61a7c01b88dd00b6125c059880f1676294c477884d007a00c44818005007223841c18a71124a017c4188047007601240b2815500960dac24b885f106e10e4249847300b625a400088e30f0a00ac0078227023e168c0d98063008a01540c388ae808b0014018800f044e00ac538803911c2249402f8831009205941c1803b0f0a124c239885f106e10e402d815500960dac24b85a3023e06cc031805911ba02b426b864f037217aa01ec179007a019403181850cf606240c6821e807b04d447088e30d6e001460280b119022fc401881250c5229bc2d3807b00820f5452188b50ad200f406e80ef00de0e443a48069008901960c58187043d018e47488e307c21324042843b03d203fa02fc005007223841c18a71093e04ac1b582a311c50126002803911c20e0c0188a71023e2494310809502560dac15188e2808f001401c88e1070600c4538802b001e089c08f8925020a043c13181690b96067c44d8095023204ac0a1836b0bea0aa423989d68073001401889030056089c007811f0b46217c023849f02c6056405487d90436092c305886f007205a40858119028602242fa85c908e623a41a581bf150e23740e5808f0a061e2c0c940398062240c01580470152001424f87d9044e086c125886f10be168c305815902c629c408f89250092017c0b8808911ba00e42818769066205ec0a6819280bf249442f8a3100722372024c92510be0594518803911b9011e018811f124a217c31086c302d205942e783fd11cd00ee02380308057238c0028031124a049c095849f035206ac43c83a106d60e0c47083a1124a00c44818127025600140d581a910f2127c1b5838317de0d9c0008877013630fc0d681970b9233140448c8103462cec0ac8163001e2c9c113813d16ce29bc029834311ba2b6416f8297180a19c440a802b11de213424e803b013231540bd80f10d5e086429e8391086a252405d8aed01d6263c14688b500c60d44037814f134e020a01dc1a90356038406c80b504062682018c8e3038a0194474800511ca00c401d88df03462992018c8e5000a0124470838b00ca23a413a8923011a0a8c01840498092019c09688dc80932374002806511d201244b288e111ca0dfc0db8822809302ac03288e911ca11bc002808d00ce237418e82270092028c43c805f1096068202fc005044e003c03288e911ca11bc046837f11c200dc498827505e6248c0ab80310346017a018c8e111ca00141bf806511d20244498803100e2022a024c227009102ae03288e9000a239418d80e280cf0014113806511d2239424f808d009204ac471898b056e019a054c005093e2462032c8e50152238c05588dd0b7a0194422885f098a28f2055c8e311ba16f44a5819911ca237442280a90b7a026c15c8a288137127c04d40a9869e237202fc03b11bd010e4738009946e010c4e788dd016e069c05488db00ae23941bf88c911c6249438685c70246017c46f866308e628dc02189cf028a2384055823312ca09d42bd82f306c60d7438185ad02a2002205bc0f911d102a649288e3119202f4474800311ce048c0a2845f146e010c244805f035a273c54788df02b602a402b88dc815323941bf88dd0b8e1c3405481a711b902a647080b7046602a40608a34817b239c51b8043139e03e446e40b791c20a944748003079a0e2c06280bc815700dc47140a98b5627d2053c7ab15410296492813311d5028e00780fc812b1ae44754085810a000a03bc11100ed012e08f804a8123003c07640838236020a045c227019d01961bf80048077001401d88ea80b7124406f4049801e031a021c091147500fe0d586fc807b01944714029801e2a2a00ec00f164e1dc416f400191c6007424f872111ce000424c803d0052237201ec5fd02ca0702015c1e5067e0c0a014c5bd003a124424b831b11ca239c24f811f0e420a0400188e906ae029405480ab11c2217c49281290cc60d3423981c905b5007605380a9003a00a4390872e8053215c0c489f8803b238c00e87210e5d007602d800311d2047c05280ab044e007401f85a310be2494400802907062814073809508da01b2014c11f007e217c2d18925100200a407d88ea8053335462a831b187e239c47286b316ce003c5938aed0f020c940f288ef067e2a043e88c0500b6000c1988b3b102a3314474800111c22fbc426849d02960fec01e802311ba2b642f181a708e222d464080630e9201a452688ab01161f940808677005219bc1a9810719ca204c204840b005500f662a8c3f11ce239435987d1198a003c5938b3b064a20545b3878103ca23bc5f7884d093a052c1fd88e10b46000c11388e9025e06740958c81007a339440984090092045201fcc55063630fc47388e50d662d9c0078b270f02007419281e511de0cfc54087d1180a016c0018331167620541138cc511d2047c05183f307ea) (ReplayFast.packedGroup 6 0x238c1d08009044e047c4258013002e00742d181a7006e249442f84c7121e2a0c1d38001001a21dc516872b013e104c20e800b13fe066c50d84730be90036001801d056a0e8411388df001a057c02980270432268405a8054802f237c004872e8027002446f872f0026007200ac00311ba238c00382830012237c08f88d10e6e0a04422849f113e238436b858b15060072008c01114e60072008c8df00121cba003c01d000e0054001800f0022001c00b80190086237400d822711be12641c182ab036a238c05783a113f6021c072800110ee1cac04f80f71126114c12481e903e601cc147844305d201644274017800623a4003801711be238c24c8737113d006e00388dd034e00660018499113e238a00ac00311be126401e8a730002010c0ec40078006004446f8499000e23ec46980010086243c471400791c6004400b8007002a000c46e88e111d2215424c83a1056a029c00488df0986059400981390322013c0108038802b005c00388e911a2002446f811f0be9001e00b88df002a130c00c8a45000d0056001849911c20e8400b82b5014e004446e8009044e237c08f80130272006c001849900221b3420e80148037007c36b88550322013c00c81ad013e03dc00d8280803f000c00b8011000e089c00f81ad125e04ac005401f8006126400882b511ba23a400383a1036a089c46f8023000221dc516872b013e03dc095837902f6000c47488df103a06c4209841b10f601b40a98461003d008e003812b121d006e40e8863105608c200cc8d10012237c08f85f48017000c0078499056a2374474800b0272089c0d680f711be027c0b588e10032239c1d080a70012243c2f0800104ae0204229801b0a5a194c40b8021103a21b41aa401b8006089c24c81ad01ee237c04f816b02d223841d082b5014e002408f88170042207443688630b161b2c12c8125004a0cda00cc00b11be098412b8001007e243a005c0030352057409b40078006239c474800f036a00b40d6822711be130c49782410492001c0098b670932005c00888dd01ee027c0b2816915b20c345358aed17de23840048b27027a2cec47183a1056a04e4053803b0016006c00c8587012e06043e48a6f051a01042748a43005e2d445a98ab30cea193433e83230281006e00188e117de2bb456c830d14d6237c2618b67035a089c497803b11c6003c24c82b5074209244be80f711d206d41bc890f0002251c040845300362d4c024864d009a017406b401b96ce003c59d80231485002e61f88e3001e2c9c00587810ce21a84477847718aa2cec40a8c05109a00cc662849d00520fec47386b311d204f4337803f19021d2433b801b00d200d4015404991c603cc4e5847e807730fc471800f164e002c3c086710d4223bc23b8c5516762054602884d0066331424e802907f6239c35988e9027a0d44337803f19021d2433b801b00d200ac01aca6f13d1001e001800f044e0c141848a0d1426001c232846100c100be60288e317de238408e878d006900b600b88df023e044c310401f8132168c18380e08023000c0088461003e23840af88e30576014c01688dd016a12640d38a3c803f000c0af878701a6034400f804309320e9a00fc003044e007c288892f0076127c24788e901d2109c138802e8023000c0af8011001a089c46f88e30932009c1d0821900a9011e001803111ca1264002822711be06b42618027125e003402340458006089c0d4815d042d00fe42587010149005e02880430062126400980170022011447140178006005c23088e50062014402180130932012446f803f001a009c001849911be089c0af821911c60e8402a403f80060dfc0468257087a1cac01f80d506e501560bd80991105009e00181ad0986009a028c03111ca012403a88e280930124018404b8006127c522841f002a0afa024c2b511c5005e00b8048805f002446f811f005e1b7c036404980062394018800911be047c1bf8499009606a40d5802f0dbe23a41c7827312461a241a3834901b6000421e806d128e108c024804300fe238a025c00300621264113804b00621264472804300fe238a025c013042e057c02288e280931f1400f8772808f00c424c88e5000a000c046843d04ae201c06a803e808b000c01888e5056a04e200bc49f11ca00c4095807f11c5004e0018013002e06a4013403d8006014447d403b80060024113821f0a22127c017401f892a092428840098012050c472400991c6002409188e68013000c29f8499028600c2002c0030022005c15e87d48007001400188e711b6238c0d788dd003e011c01d801f00122374001803d01ea237a01dc8e5026201f41908759008a1e843d2803b108a0432023c5bd11b9011600188e706421e8430d401f800a238c473801f0556000c03a88e5064220b4002801f0556238c03a88e711b606bc001813109322a0c1c48077008a001400f82ab001229cc471807511ca239c46d81af000604c43ac81ad09322a0c1c4807711ba2664125824511be01ac08b4045926a045a004c16111ca239c0048005003e0aac03a88e2807b007c1bd80050556126447180b90636274201dc1ad11ba001424c800311b602740bc88df048a032403c40398e4a23aa01bc7e911d500ce24e80f0805300a4473402b964e00cc0a440298d66136a00ec01d11be00ac0d180288057))) (q (ReplayFast.packedGroup 2 0x243978925000200c408f85f50926127c0958045008d000600e80030002238c46f811f093220ac41280210c410006001800111c2004446e85bd11c60e8400382830012089c46f811f003a168c0b3892510be12641d38739014204ac05281bb015a20fc49789ff02410006001801511ba004400388df0b7a) (q (ReplayFast.packedGroup 1 0x2600180010b0a0072003c01d0002000c02185848003000c007800111ca023401880070012089c005847304de06a409481bb009601d4471400b91be) (ReplayFast.packedGroup 0 0x90002070c46e4001800e0004001803111ca1264002809304fd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x88000004000000080004000000000040000084000000820100084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x88000004000000080004000000000040000084000000820100084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x88000004000000080004000000000040000084000000820100084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 44, 53, 59, 86, 91, 114, 158, 175, 206, 231, 235] 0x88000004000000080004000000000040000084000000820100084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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

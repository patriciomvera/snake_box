import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x106a0b) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xecdd2254)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0xb355f2bc)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11de34270)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ae27c4c897) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x107607262)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd2d9e33a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x1408d0)) (leaf 0x3d8770e81ce38853066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x5602c)) (.fork (leaf 0x19224444809) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xfbdf025c)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xc3d802fe)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12ce52278)) (leaf 0x1ba36c6685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3545a895)) (.fork (leaf 0x15a2a4528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x11161b434)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe05b924c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1e61d439853) (leaf 0x144e82502)) (leaf 0x3d83f0780ed1c83305606c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 17 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 31 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 5 5 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 13 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 121] (by decide)),(prev h 42 4 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x102a03) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xf45e1258)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbc5712e0)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1021842c851) (leaf 0x125643484)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x10ce12266)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12581a)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x13ee76282)) (leaf 0x1d632c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11620c05803)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x101147) (leaf 0x101dfc260)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcb58f240)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x133e604be)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ba354668c5)) (.fork (leaf 0x1722c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0xb215422815) (leaf 0x116e2626c)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xe65c5250)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x149e8c288)) (leaf 0x1ea3cc59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 33 4 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 40 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 43 7 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1021e42c839) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x10313d) (leaf 0xf05d9256)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11b806)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x121e3c272)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x7a0ec1682b)) (.fork (leaf 0x110197) (leaf 0x150870))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xd65a5348)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13be70280)) (leaf 0x1d239c54869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x73066)) (.fork (leaf 0x19626c45883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfedf63ea)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc758730c)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x130e5a27a)) (leaf 0x1fe37c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1578fe))) (.fork (.fork (leaf 0xb215429845) (leaf 0x11462126a)) (leaf 0x1ba3646a895))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xe35bf37c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1448d8)) (leaf 0x1fe3bc738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(bitC h 29 0 1 (by decide)),(inc h 18 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 39 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 36 6 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 14 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 119 [115, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x12622c41803) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1021041f839) (leaf 0xf85e925a)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc05792f0)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x128e4a276)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0xea1cc32863)) (.fork (leaf 0x13e26c4b81f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x134838)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xdcdb2362)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x141e7c4f6)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x7a0b40e80d)) (.fork (leaf 0x12e25449883) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x103e003fe)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xcf597242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x136e664ca)) (leaf 0x1de3a4738a7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1378be)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1298a2)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14ce9228a)) (leaf 0x3e87b0f41e638869072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 5 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(prev h 41 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(prev h 38 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1021e43b859) (leaf 0x14785e))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xee5d53a8)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb5563234)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x102159) (leaf 0x11fe38270)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x14227c1081f)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0x108e0a264)) (leaf 0x1da3746688d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd4da2246)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13ae6e280)) (leaf 0x1f23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x6604c)) (.fork (leaf 0x11e23445883) (leaf 0x14b866))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfcdf23e2)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11f88e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x13d8ca)) (leaf 0x1c237c6d89f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1be36c4f89b)) (.fork (leaf 0x16a2b452825) (leaf 0x1568fc))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0x1358ba)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xe25bd24e)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x145e84506)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 39 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 7 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 14 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 42 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10ea1b)) (.fork (leaf 0x1021fc3b86f) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x12d82a)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x11d80a)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x126e46274)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xa213c2684b)) (.fork (leaf 0x17e2844f89b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x10de14266)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xdbdb035e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x10716f) (leaf 0x140e7a284)) (leaf 0x3b8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12222408809)) (.fork (leaf 0x16224447889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xd212423809) (leaf 0x102dfe3fa)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcd593242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x134e624c2)) (leaf 0x1ee3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1b235c6a8d3)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x117e2844e)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xe75c738c)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x14be9028a)) (leaf 0x3e87b0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 33 7 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 79 [80, 77, 95] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 12 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 41 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 37 7 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 29 5 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 44 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x1488e0))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xf25dd256)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x101127) (leaf 0xb956b236)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x13a844)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x10ae0e41a)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xd85a9248)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x13d673282)) (leaf 0x1de3ac5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x2402803004003004)) (.fork (leaf 0x19a2b44680d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xffdf83ee)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x120890)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x132e5e27c)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x2b3))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11562326a)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x104139) (leaf 0xe45c1380)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x148e8a288)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 0 (by decide)),(inc h 2 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 11 4 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 40 3 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 22 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 37 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 1 (by decide)),(prev h 14 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 43 5 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x85)) (.fork (leaf 0x18624c41803) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x12e8ac)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x11e88c)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13c848)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x2023f44087d)) (.fork (leaf 0x1be27c4781f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x110619430)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xdedb624c)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xee1d439853) (leaf 0x142e7e4fa)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xde13c1780f)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04262)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xd159b244)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x137e684ce)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb155b2b4)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11be3026e)) (leaf 0x3d86c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeadce252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x14685c)) (leaf 0x1ea3cc6a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 13 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(prev h 41 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(prev h 38 6 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1f23dc798e7)) (.fork (leaf 0x10c177) (leaf 0x15069928c))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xeddd4254)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0xb4561234)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11ee36270)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x16e27c4b893) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xba14426845) (leaf 0x132834)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x123896)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x13a66d280)) (leaf 0x1e23a4738c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x5b036)) (.fork (leaf 0x19226444809) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xfc5f13e0)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12de54278)) (leaf 0x1ba3546685d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ee35c5b897)) (.fork (leaf 0x16a2b4528a3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x111e1c436)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe0dba24c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x145683504)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 13 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 42 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x149862))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xf55e3258)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbd5732e4)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x125e44486)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xda19426845)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xdb5af24a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x142854)) (leaf 0x3e8760eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14620c11803)) (.fork (leaf 0x11018f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1025fd3f8)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121812)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x1346614c0)) (leaf 0x1e63ac718c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c668cb)) (.fork (leaf 0x1d22e454889) (leaf 0x2bf))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x11762744c)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xe6dc6250)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x14585a)) (leaf 0x1e638c69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 33 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 12 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xfa1ec3986b) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xf15db256)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb8569236)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x122e3e272)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1622b41882d)) (.fork (leaf 0x1b22644b889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10a60d418)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x2602c03803105c0b014010) (leaf 0x124898)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x141852)) (leaf 0x1da3ac7186b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x2102202402803004)) (.fork (leaf 0x19a2b44688b) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xca15426845) (leaf 0xff5f73ec)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc8589310)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13e84c)) (leaf 0x2023846f8dd)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xba15429845) (leaf 0x114e2226a)) (leaf 0x1ea3646a8c5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xe3dc037e)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x148689288)) (leaf 0x2023c4768e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 24 [23, 22, 20, 8, 56, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 117 [118, 113, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 22 5 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 14 6 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 43 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x2023fc60881)) (.fork (leaf 0x18622c41803) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xf95eb25a)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xc157b2f4)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x129e4c276)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x2023c440871)) (.fork (leaf 0x13e25c4781f) (leaf 0x154878))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x10fe18268)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xdd5b3364)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x14267d4f8)) (leaf 0x1fa3b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x13625c49883) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1318b2)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x122894)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1376674cc)) (leaf 0x1ee3bc738a7)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3cc738e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d71a43184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe9dcc252)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x14d69328a)) (leaf 0x1f23d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 20 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 4 7 (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 12 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 41 6 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 38 5 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1021e434859) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x12b826)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0xb6565234)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1398c2)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x15a29416825)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10960b414)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xd5da4246)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13b66f280)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x6a054)) (.fork (leaf 0x13623c45883) (leaf 0x160eba296))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfe5f525e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc6d8623e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12fe5827a)) (leaf 0x1be36c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x17e2dc578a7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xe615429843) (leaf 0x113e2026a)) (leaf 0x1ba3646a8c5))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xe2dbe37a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x146685508)) (leaf 0x1de3ac7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 25 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 39 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 14 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(prev h 42 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x159eac556))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf75e725a)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x17e2c4578a7)) (.fork (.fork (leaf 0xe619431823) (leaf 0x13b8c6)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d80d) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x153876))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x10e615266)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xdc5b1360)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x14167b4f4)) (leaf 0x3e8770ec1d63886506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x15222414809)) (.fork (leaf 0x1a224446889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff3fc)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x13666527e)) (leaf 0x1d239c718a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8d3)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x118e2a26c)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xe7dc838e)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x14c69128a)) (leaf 0x3e87b0f41e634859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 87 [88, 83, 95] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 30] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(prev h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 38 3 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x12c8a8)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xba56d236)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x124e42274)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b627c4d893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1338b6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xd95ab248)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13de744e6)) (leaf 0x1d638c6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x15e27c4888f) (leaf 0x14c868))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x130830)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xca58d240)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x13365f4bc)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1622a453889) (leaf 0x2b7))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x13683c)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1288a0)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x14968b288)) (leaf 0x1ea3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 40 4 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 61] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 43 6 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x87)) (.fork (leaf 0x13224444809) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa611421803) (leaf 0xfb5ef25c)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xc357f23c)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x12be50278)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1da3345688d)) (.fork (leaf 0x1662ac51883) (leaf 0x15587a))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x110e1a432)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xdf5b736c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x144681286)) (leaf 0x1e23b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106605262)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd1d9c336)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x1386694d0)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb255d2b8)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x138840)) (leaf 0x3786c0d71a43184b056))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x12a824)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14ee9628c)) (leaf 0x1ea3cc5a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 13 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 42 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 38 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 45 3 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3545a875)) (.fork (leaf 0x108177) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xed5d3254)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x11a804)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11e635270)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10760740c)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x123816)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x139e6c280)) (leaf 0x3d8770e81ce38863066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x5a034)) (.fork (leaf 0x15226444809) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xfbdf03de)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc4581300)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x12d653278)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1be35c4f897)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe214427811) (leaf 0x111e1c268)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe05b9370)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x145683286)) (leaf 0x10f1ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 24 7 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 39 3 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 13 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x104a07) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xf4de2258)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbcd722e2)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x125e44274)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xba15426845)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x10ce12422)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12589a)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13f677282)) (leaf 0x3e8770eb1c43285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x12620c09803)) (.fork (leaf 0x10d18f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd260)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xcbd9031e)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x13466127c)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee39c6b8c7)) (.fork (leaf 0x1d22c454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x11762726c)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xe65c5388)) (leaf 0x17e2f45d89b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x149e8c516)) (leaf 0x1ee3cc71873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 40 7 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 15 4 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 43 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x10813d) (leaf 0xf0dda256)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb7d68236)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x12263d272)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1722644b889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10a60d264)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x124818)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x13be704de)) (leaf 0x1da3ac718cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x79072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xca15424845) (leaf 0xff5f725e)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc7d8830e)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x13165b27a)) (leaf 0x1fe37c6b89f)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16e2bc538a3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x114621440)) (leaf 0x1ba3646a855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xe3dc024e)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x147e88288)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(bitC h 29 0 3 (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 2 2 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 39 7 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 36 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 14 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 43 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14622c41803) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf8dea25a)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc0d7a2f2)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12964b276)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0xf61cc35863)) (.fork (leaf 0x13e26c4781f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1348b8)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0xdd5b324a)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x14267d284)) (leaf 0x1e23b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba1340e80d)) (.fork (leaf 0x13625449883) (leaf 0x1686c9590))) (.fork (.fork (leaf 0xd216424809) (leaf 0x131832)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x122814)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x13766727e)) (leaf 0x1d239c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac738e3)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11a62d26e)) (leaf 0x1be35c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe95cb252)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x14ce92522)) (leaf 0x3e87b0f41e6388690b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 6 (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 34 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 12 7 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(inc h 41 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 38 5 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 107 [111, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 16 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(prev h 44 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1021e43a869) (leaf 0x1478de))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xeedd63aa)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0xb5d64234)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x139842)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xda19416825)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x10960b264)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd55a3246)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13ae6e4da)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x6704e)) (.fork (leaf 0x13623445883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xca13422843) (leaf 0x12f82e)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc658523e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x12f65727a)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x107151) (leaf 0x11361f26a)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xe2dbe24e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x146685286)) (leaf 0x1de3ac738af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 39 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(inc h 28 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 42 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x110a1f)) (.fork (leaf 0x1021fc3783f) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12d8aa)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe619431843) (leaf 0x13b846)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xea1cc2a853)) (.fork (leaf 0x14227c4781f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xdc5b124a)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14167b284)) (leaf 0x3e8770ec1d63885506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1322240c809)) (.fork (leaf 0x16224446889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1035ff260)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xcdd94242)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13f8ce)) (leaf 0x1d239c718c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ba36c6a8d3)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11862926c)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xe7dc8250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x14be9051e)) (leaf 0x3e87a0f31c434859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(inc h 12 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 41 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 29 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 44 4 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1ec3986b) (leaf 0x155ea4290))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x12c828)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x105127) (leaf 0xb9d6c236)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13a8c4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xee1cc1b833)) (.fork (leaf 0x17627c4d893) (leaf 0x1518f2))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x133836)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xd8daa248)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x13de74282)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x640a813024043084)) (.fork (leaf 0x15e2444788b) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1005f93f0)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xc9d8c240)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x102169) (leaf 0x13365f27c)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1ce2bc53827) (leaf 0x2b5))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x115623444)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0x128820)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x148e8a512)) (leaf 0x1ee3d479873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 2 (by decide)),(inc h 2 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 40 4 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 37 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 43 5 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x7)) (.fork (leaf 0x18628c41803) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0x9611421803) (leaf 0xfadee25c)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc2d7e23c)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13c8c8)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x110e1a268)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xdf5b724c)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x143856)) (leaf 0x1da3ac6686d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xba1540e815)) (.fork (leaf 0x1aa2d44a893) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x105e04406)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd1d9c244)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x13866927e)) (leaf 0x3d8770e81ce31853066)))) (.fork (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xb1d5c2b6)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11c63126e)) (leaf 0x3d86f0d81ae3484b056))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xeb5cf252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1468dc)) (leaf 0x1ea3cc6a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 21 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 13 4 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 38 7 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 16 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1021e43b869) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xee5d5254)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb4d62234)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x11f637270)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f86e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1328b4)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xd45a1246)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x13a66d4d8)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x5d03a)) (.fork (leaf 0x1922a444809) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfcdf225c)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x11f80e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x13583a)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x12789e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x145e84286)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 17 6 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 42 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1021fc3d86f) (leaf 0x1498e2))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xf5de4258)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbdd742e6)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x126645274)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xea1942a845)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x10d613424)) (leaf 0x1e234466851))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xdbdb024a)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x10616f) (leaf 0x1428d4)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x18620c21803)) (.fork (leaf 0x12223c46889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x121892)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x134e6227c)) (leaf 0x1e63ac718a3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da3ac668cb)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x63e))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xe75c7250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x14b68f28a)) (leaf 0x1e638c59873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 33 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 12 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(pinD h 41 1 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(finish h)⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 44 3 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe3dc738d7)) (.fork (leaf 0xfa1ec3983b) (leaf 0x148860))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xf1ddc256)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x24c2983302e05009c11006) (leaf 0xb8d6a236)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x12363f272)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1622bc1882f)) (.fork (leaf 0x1b22e44c889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10ae0e264)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x102131) (leaf 0xd7da8248)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1418d2)) (leaf 0x1da3ac6586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x610a212422843084)) (.fork (leaf 0x19a2b44888d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xffdf825e)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x120810)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13e8cc)) (leaf 0x2023846e8d9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x114e22442)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0xe45c124e)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x148689510)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 3, 51, 83] (by decide)),(inc h 2 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 22 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(inc h 14 7 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 43 4 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x5)) (.fork (leaf 0x14624c41803) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12e82c)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e80c)) (leaf 0x17e2bc5588f)) (.fork (.fork (leaf 0xd219422825) (leaf 0x12a64d276)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x2023e440879)) (.fork (leaf 0x17e27c4b81f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x110619268)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x12689c)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x142e7e284)) (leaf 0x1fa3b4758ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xbe13c0f80f)) (.fork (leaf 0x16626c49883) (leaf 0x168eca592))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0xd0d9a244)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x137e6827e)) (leaf 0x1de39c638a7)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb0d5a2b2)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xea5cd252)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x14d693524)) (leaf 0x1fa3d4798b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 87 [85, 95, 71] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(inc h 41 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 38 6 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 44 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1021e434839) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x12b8a6)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xb6d66234)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x12163b272)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x620bc1682b)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x109e0c264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xd5da4346)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13b66f4dc)) (leaf 0x1d239c64869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x72064)) (.fork (leaf 0x19623c45883) (leaf 0x160eba572))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfedf625e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc758723e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13065927a)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c578a7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x15787e))) (.fork (.fork (leaf 0xe615429813) (leaf 0x113e2043e)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xe35bf24e)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x144858)) (leaf 0x1fe3bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 25 5 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 39 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 14 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x20220438841) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0xf7de825a)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xbfd782ee)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x128649276)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xda1ac32863)) (.fork (leaf 0x17e27c4d897) (leaf 0x1538f6))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xdcdb224a)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x141e7c284)) (leaf 0x3e8770ec1d6388650aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x19222424809)) (.fork (leaf 0x340580a012223846010) (leaf 0x14d86a))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e00260)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xced96242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x136e6627e)) (leaf 0x1de3a4738c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1be36c6b8d3)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x13783e)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x129822)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14c691520)) (leaf 0x3e87b0f41e638859072))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 34 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 12 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 41 5 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 38 4 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 44 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee39c6b877)) (.fork (leaf 0xf61cc3583b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf3de0258)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xbbd702de)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x125643274)) (leaf 0x1be3746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x10c611266)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xd9dac248)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13e675282)) (leaf 0x1d638c5586b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x15e27c4788b) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1308b0)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xcad8e240)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x133e6027c)) (leaf 0x1d639c71863)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1d22a453889) (leaf 0x2b9))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1368bc)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xe5dc4250)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x14968b514)) (leaf 0x1ea3cc69873))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 19 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 33 4 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 40 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 15 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 43 6 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x4e01c)) (.fork (leaf 0x15224444809) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xfb5ef3dc)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xc357f2fc)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12c651278)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc214427811) (leaf 0x11161b268)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdfdb824c)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x144e82286)) (leaf 0x1fa3b4668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x13e25c0f817)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x106e06262)) (leaf 0x1da344668c5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd259d338)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x140850)) (leaf 0x3b8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xb2d5e2ba)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x12a8a4)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x14f69728c)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 13 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 42 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 0 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 45 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfa60bd86430dc90efe3a682e6877321f406e43b789da1ea21dacba3176d0ece60b818d18310de665883788763089406e43af91560f821d6c32507b50e2642583a3055106ae0d58cba86f306ac65c437789d21354190436d87de0f8a1b5c77f10a10d96424816d02e21a420d4c84503520d94421425984b2213a1b2c5cd0b8d0d6640e835886c715442a443618aa2155442f435d994a0fdc65341ab996a06ac65b435b85c21fa21acc4d90b790d2e2c5858902ed0d0e423819d03dd0cee27687ae8673195442841cb9562072c55941f383e6211a168c2d1109907be0f78846866f1b240bb43358ce21e9a156c2ad109501ee03d848d108907e60fc884686670f74429407d908a123403e432984f609dc0ba407380e611fc42642c384fe0b0a193c6f502a21bea190c1850afe131425f431990a615fc185c7f90fd50c262b1856705890c1e26a854085e7061426284f3097d0bc632986f485d307e444e81f285cf1bf447186fa85c31d843b1817685bb211c20f81a502a607ba16dc7470e96217a16cc3fd10462112162c70505890b5e39d873510bd0b5642888090ca21e243bd42d182d21b84162c70902f50b0e13e81748583152c4678544857f039407381788563200c3fc83e082d3213436e81690dc10abe41f831100da030a155c2cf059a05d2153c2b3057205e2144ccd719cd086e10d8b16850f086c58a428584362c4a139c21b162109c610d8b0e81af035c513426f81ae2892136c0d7144509ae06b8a2084d3035c50f41bd837a2862133c1bd142d09960de8a1484c706f45094261837a28420ebc1d713f5097e0eb89f884af075c4fb424f83ae27d2121c1d713e50906108899c847f08444cd423d8422266211dc211132d08e60ec897a83db07b44b5423583da25a2104c20912b9084e104895a837f253410981bf127d08ce109893a822f20ec08b407d907601f2118c257109d08be26785488457153c2638528843b2cac32a8b2c84372c2c0008b0c841727f426489fe83d7211411384d90b7d07a63b2876702ed057e0af852a804b212414680250529075e4f7818513e106f65068a0f036f136c42841b393fa22344ff41b1945228ac0a0c14109de210206bca1b03122872068c0d1138d002e00589d7138e06c4005820f0422275c06b898d133a26bc00589d9136e27020d8c9a1110e268a06bc9c7130621fc4c2400b8436035c108899f041e2644105898103da25c40db81b3037a075c0f481b10016339467189008017002c48741b1836224720f4c1e9124d075e0eb8934837b06f44a241b3836625520dbc1eb12c5035e108820f03b207b410489b3136a26844d1899d131a263c4c1897d12d6257406b81bf036e24f449f8939125a048449540d7929a035c4a3421b936e2712109c213125205fc4954213836e24b2108c993030e2652107c1d9041625fa0ecc20f042207640df81b7129e25444a4893d127e24e4496811f12550846104895e841f07b44b6420b841608240f58960841707b44b7420992ae000c4ac41ed92ca06044b341eb836607644a941b3837a06cc4a141bd83ae06f449941d783d2075c49241e983d207ac6718ce111fd07ae005890c83d306c448d41d9836606fc4a041b3837a06cc49841bd83ae06f449141d783ae07646708cdf11f90766005890a83af06c448c41bf836606dc49741b3837a06cc49041bd837a06fc66f8cdd11f506fe0058908837b06c448b41b78366247c0db81bd19b6336447b41bd801624120dbc1b1122506ce0d981b719ba336c47c41b78016241a0d9c915036320ec488400b906e240a004c0091176002a0d6c0091172002a0d5c009116e002a0c8c009116a002a0c6c009115a002a003c0091142002a002c00510de001a0c4c00510da001a0c3c00510d6001a001c00510d2001a000c00110ce000a0c2c00110ca000a0c0c00110c6000a0bfc00110c2000a0bdc83d1072216a0bcc83b106e21620bbc839107a215a0bac837107621520b9c669000d05c6333800682db198c00341698cc2001a0b3c65f000d058632e800682a3196c00341478cb2001a09dc657000d04de2718006826b13740034133897a000a096c477000504ae23a8002825311cc001412788d2001a092c467000d048e22680028243112c001411f8892000a08ec007088e0012088c007088a0012086c00708860012085c00708820012082c007087e001207fc007087a001207dc0030876000207cc0030872000207bc003086e000207ac003086a0002079c0030866000206ac00308620002069c009085e002a060c42b001102fe2148008816f109c00440b388220022058c40f001102be2058008815b10240044093880e0022048c3b50011023e1d78008811b0eb4004408b84e60012044c2710009021e1378004810b09ac002408384ca001203ac243000101be120800080d708f40004067845e0022032c1290009018e092800480c30484002405d81ee000202dc0f500010166049800480af02440024055811e0012029c08b0009011e04480048083021c002402d810a0012014c0830009009e02e8004804b016c0024023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e0028019000d005600080170005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x11842338c1488c30ecc6114287850e119c609428787663082142c28508ce303a142c3b3183909ce1398285043a2cda142c46b168909ce2348b5284db09b4139821d166909ce2358b4284db11a45a8426b84d609b410e8b3284db11ac5a0426b88d22d3a132c26504d60874598426b88d62cfa132c4691699086e10d826509262bea132c46d1611098e143826309262be2131c46d160d093e142824f09262bda127c46d160908ee139823b09262bd211dc46d160508d611a826d041228141324235836228c2119c23304d6098c1278a02846706c45174213847611842318235042608cc238447f807a20fa228cbfb17f211445fc831317f5114639e884c863f0c7c425440f908e04fc11c43658a9e11421a2c84f0ffa1fe423f8344812f060404b807900d10026004840e835306740d4422b845621020f5c22103d500fe0b6884902e200fc1b245358e52232439843e3908616bc46085ac87bb214c1f1889d07b90ee61dc80e086ef1d8c1bb4095830e02521f0c3e110a50f661ec88528a670f8c42945318b8a2112297c5c1108914b62d588428a5716a442145298b862112293c5bf1089149600386328a4714ac42042ed85da2132290c0010c75147e3bd88508a3b1e0c42845198efa2142289c0050cd514463bc88508a1f1e044284425835a1092063c0c7107d12660c384988a1b1b8c426450b8dbe213208bc1b7022d091600082448a0b1b84426446f800611ba19ec33d109d03f60c280fc85d70bac42642ef85de213217ac2f510990c8e0c6832289cf06242734503830201a2065c0cb107d030e061883e818b031441f40c9819220fa146c28d109114060bf802a85170a2c42444fd868a213a1a0c341109d0cfe19f884e82d705ac420416582ca210202fc00300bd12fe0c284be838307044224237800e08da0e1c1c310890a5614a884885270a4c424428f851e212227cc527108113de290884089eb14a442044f38a462102278c693109113be0d6882e854b0a9442544eb801220ca274c7e910a513962d3884288f31fc442944598fda214a1edc3db10a507d60fa884683ef07dc42342e985d2211a12bc18108f108f642084ed0f72149a01fc8e50d2d00f601f803d10921164420420984ae08244f289dd13b603b441f4209847a20fc4db89bb0412268404e89a289c72f3c2178bd082c7058c420428185020a0c0ba44e18ad60b1226fc72711ca1cb226eca5d0aae297a117c54f045d112616084490aa605ea26dc7cb09a31eac47387a288e311c44a5435d86ba32aa25ec35d195108f611e89d088c7118c4bb446188c2261a25dc7c50f55129e34a8848894b214464387cd1911128e5bf82bb1701128655885d31565126e42185cd098e16ba24bcbcf0e162f42042c849051a02141474495800a05e2249caf1044e2bba248cabf15822ac45598aa5113e2a72247c5bd10890a461488848891b212414a8873052111fe12a884c88ef1fdc3fa885e88eb213c3fc87fd109a095419e447385ae1cb2229c7070e06217a183c83f019621cc06342c7909e09541f7833c847f13cc27d8176844f089c4234239908e080420a41f1908e08040f88211834e06940ba420f89b215020ecc7cb060d075e17f870b109906f6427832507060cf20d9c17f08a5035e28384ff02ed034635b86b302ed033e5bf82c7170102a639588eb0e4d002e0d9847301ae06f40f68a0b03ae08fc11c800b03b2083c10889eb13b627b44d089b7019e26844ed8973015220fa067c97b131e03444d089db019e260a068c99d1316266c4d889c101a2274a11cc239135626dc4df423f936e08fc4e089d5001627b2239c1b1146906ce5248a4708e628dc0d98a3888e707b4503826704de097e0d88a3283db097c239823d13aa07b411f89c288e727a411e89cf138e279c4ee888913b508f60f689b7137d08260df89a683db06fc11c89ac837f08f4239847503da082423881be88eb118c4bc447388c22622238c94700a22522236cafd000e2bfa235cb39000a2cea234cb470cf62d22233cc0b0e9e30221f8c84f18fa0e5c63f435d909e0d7465383f119490d761ae885288cb331c0d68cc88483333c0048cd0847f08e44d8824108c2083c4c64239847e1194231823888cb11844c5446392e6210c4ba8073107d06c60d88846843b087442841bb83762112230c98300f6261222dc18702f111462678546889f16b4421434d98ba0d3462f444d836e01ec2dd81ba8897169442144498a8204d42a2444795622acc2f08842888b21140e081bb00c2045a0e2c1c510890fc61f8884e87bf0f7c42944438a4a21020a0c141108d11064248295004a213c1a2833d011201940bc438786fe0e1c42e4275813e02840ba40b38d421aa40bd40b1800a02cc0588274887f0a9c147443d87de0c941f2443b8e361c740bd44398f461d7c4284397872e1eec4244437908e089421ac13105d10146028884a83ab2ac40ea8ab288672e943698ba6866f1b2c19b435d994a329c1ae87fb109910c62a488bf0a8d10be38c871302f510b6329885088571d743ad817685530aa4425440f8ea2103a214ca6314f1109e32984238dfe230c37c441b8ca605da20ac1f1108d104e1a9885c88230894071440f8c5a20ca206c4d50ef1064664881911925102e44c81f0881308840714407908e087c1a143fd98ba317c3c7879102f5)) (q (ReplayFast.packedGroup 6 0x26c1f4465d90261d643f941b382ee035c24f845f0365196e4ee80ed13b505860b0850e8cb3028c3944657893a127c0bb4603908a185c26c860301ad08f6420855309da08f232ac1770856135c17940b5817602d4176464d809600bc280445990a6205422c44f18f720cea253c397109d059e253816709e1192e01985008c93022c182817882c305842884647908e080409f81f2857b0af40bc46459082153c263822b117a148a304c847043e1822321c54f02f517e662b85c10bf218fe6348c4918a118f631f85208a5b0e4c29642899086173c23e82888b97210c30685cb07c514b61fa84248a572ebc5e18bd88513210c29588cb0a5906fe4db81be84270a2401e82128c772e2431ccb5f16e5159652e856514bd060e52e818314bd18de267850f026e152231ac70909021bea319cc3d18a118c63ee87a48c5f110c27c45ff840e08042ff4127841e1364093462794ba157c52f4625950e2a3a21dcbcf08762f420cdc207040221043dc822a833306640cd8174812b01dc04a444f90861734227462394ba156452f46219632096458d461f9022214218bcbf9062e2fea30ecb1904622c6a30dc20503fe2172260c4c1097d185e26c87cb041e049e0938548889f210c1038201089e131c4204615844a0362309cbc717b9182e42382250c13052c0f7425d84ba091227bc841088613dc423460784420d0a302c08d10b9180e244848e847b08f4221c8cb088518063e5820e8bff210422b87b90aa6110a2fecc4118aa319a2fdc1d702f117e62be857b0356160c12f837904dd0fa61f48846886f1f3c27543e9840210da0d4c19d108a0fa446281a88bef173c0bd45f58f7217ce27687cb0f4d17c65478aa489ef13dc27c820702820ba22f7c47b04ad17b642381ef112207d21f4c845099a173429842d1909a0b44162847d07d117ae162817b0c8614320d4c19d035221122f4c48704ad0e761ce837a8bcf13b428482391081085e42381ff042e0ba22f2c84703fe08540fa41a9899a06a22f1c84509b2122c40e848e87ef200c1fb884c8bc321241c5803b051905ae4208165111605aa2eec75f10a10a3e14788a50525176612482448bab212401985c28ba3093412245c7849605d4081832d0342171608a80fc8b87212412a8395051915de196856d87de0f921fbc3f7109d053e018814f0a010c5e18b8745109915a633c8726862715a439e8313109915a63a08848846308c432288488acf2e945d740cb907e032c43d80c488c7318423145639872314a2adcc3918990a166158bff0509152e5ea8be88a8b09945e2454397562f1229fcbab177d14f65c28b9a8a7708745b7453996b62dba236cb5b16e911a623684688a6f2adc5664493956e2b4a235c2691541119e5458aa088cb2a2c553426184c229e20d8c1b114a9108651e8a54880306c452743f1947a293a1d5c3ab0aee313a1d5c3f1075615b461643f188ce30ea1d5c3ab050a15a460043ab84e2159c5f5427184e2158c5eb427184ca156c5e0426584ca152c5d64265847615145ce423b8476124c5c3423b843a11ac5b8421d843a08ec13282711641087610e8b5c84770eac11d854315c90eae1d4853f159d0ea61ae853d15710d76134853b154509a61348539151909a6130853714f50986116826914c908b60d8826114a106c612181b1147d00ae007800d02fe012c194802a80d3060404f806d033601a20d6c60f035a1d0c3df8801105d0206116808085970eac1d4423387560b2a08dc4010235065e2108196837f06fc4e5823308ca278a121c1bf04860fc44e6419183220d722c2c1910b0915f62be85848b83316c63645bf98b231b22decc5b18d516c662c8c6a8b5f30cc62345ad986631122d5cbf508c116a65e68be28b4f2f2c5f145a5979a2f822d1cbcb17c116865d18bb88b3f2dec5c8459d96fa2e4a2cdc27316cd086e56c821a8b332b6c10d4597955e2b0a2cacaad158516465578ac48b1f2a0454b458d95062a62005c00b14e116260058a6e837f16240df89a88b1326944de4241997e0902137ccbd0481099e65f8cc284bf32f466141ed83da296211ac1ed14ad002e0f6800b14b5082611a8a4083db162412f826f04ce08240f68a088b1308d45224587846a290a120ccc1048106ae65981aa86bb328c1ae458599420d7225ecc9f0979160e64e84bc832331ec0c8457d98f20642238cc7708e115ee63a847088c731cc231457998e2118a2bbcc3708cf15b46144461980e1182143cc05050d0ece60183b308ce30421d9c3b3183d15b62b4856d17fa119c606456d8766306a2b4cbe70acf2f4c2b1cbbd0ab72ea42a5cb990a8b2e0c249cb6d08d708745ac4273965209ca136cb2704d909ae591826a88d32c7c132421d84e211a42358b1d043a2cba235c46b167911a62348b4a84372bb410d426395d6098a127cae7049d11b6571823a84e3150c138846d15c2124c579446d88da2c022a1cacb0a7f2ad429eca9f0a772a2429cca770a6f2984134ca4d04c306c451d424393c208ca0d8c465036209a41308a0113be090a0d8c1b1145911964e483f1934a26e2109c93904250a2649b821284830a241208465199909061208cd485130a241f8846519950fc61208cd28323064464783f1190906460c88c9888e311c464683f1190511c60c88c9688c7118c64583f11901118e0c88c9488c3) (ReplayFast.packedGroup 6 0x28e2e8817481231abc3fc857308b1016e35788150df5008e35780908043187c41f87050d56028c38c88430042107444e87310a06031c39c86d90db6077430d88490062213c103857700b50086421871901461aac010884301461aac011884301461aac24f871b0e2a1d644284023804616040958129033e1bec40a871a80471fe405186ab03d21c54422819d0d2a2104276884f083615b421e868f0871008601180a30d561c8437d848b004205fc063884f02ce076c06f80e310ee212a010c6ab0e421bec095848b0dfe00842b7842d02ed008635580a30dfa076435580a30dfa1c843868021042200040bb83df10e22104378885087bf028c06341d98e261a544204023908a1c6c0ce849d093e0f7c34a82d910821bfc37d8851095a12bc3298177047e076442784070046059a30fc8530c3e1d64428461f90a61aac42187f90c3e11e2397c80109dd1c96328861702f514c640e8850812307a438a405b90920e3419e84fd021202442258295038a016c194884a82cf0f6c2818576826b069c2bb884e804300f40188021005e212407188410e721ee411384ed02ce08f40bd8841108a173426381350a611c8640e88508dfb04ac37e471f867e13f4084839709e5106e16c86ff0fe621442bf841a8e2b1fe438a471b908a102436e887710951c6605180c88e2b15cc35c471387be0b6442886ff0ca61c4637881768e1b102436e887710951c1635587268aef0cac196817489cb15b42bb832b02e9112e421844b09c91bf617388508823012420846f181ee03cc2b786548ddb029405381748b5b11fc279409d813a20fa2d5c5ab0b591bae116869f0852060c52546e18dc2125c42646e78dba21dc20446e581be21dc071469d97b20ece34e8bed07650ec602783b08c87154c32146e3909219ec14a86811095138652e8a5f0aca1382370cbcf060a2f422a5c54b05091b7e36087268a5314a4466852e87ef0fdc42144ff89fe1f2c3ae87aa8dbb088406f46d7827204f40ba46958d2a20fa36ac7cb01ae1e8a225c8d90895021e04381788da7211454d84a10cd32a9455d4243907e26dc12145fd8b362b542cf8263076a09b42d18b630b562ddc2d68b8d0b622e842be8bb303562f1c3348bdd06f22fc42c1828703ab15ec12c85fc839707540e5885c812b0afc04a435986b22112368c6bb0d7e05da367c0310519021605c80bb010a0afa248cac109222a6c55246c983ee220c0f7467d8d6a19f2363c249052d13260ba82750a010d6e2b9835a8827317462f834d08250df655885db15650596420820102c90b86170837c887f21241c1843e8213042426488408d530d5442881790f1e1aa2359c7f90d651b1612c8c408d8701ec37a46b9902a1fca177c84d05ea21ec17746b3909a1acc12a884e8d67213418882f48713013c1c4451d90a214744678518877301141dc407380e620fa21fc84904f210fa354c00302f51a9e424884f04aa1102352c6530a41188618884a48bf31f2c2f4c67109e10cde19b87f28aeb089c298437d90221fca016c0dd005a0362084c109109d067e24e85e8818715d40cf884480a7030c02980c483270df41ce418b94ba297c0c5819302f11296424825507060a32031c16300c60592200c0e901d62172045c08b02f10eb642983ef07590eae09e816286b7214c409835a8487196c1214261894a17e2109c20b149620fc10989b7080210a43308260862f0c5c310861d08a2082c1d545ab862e16aa142c621062e0a12231c4a508c515e6252857887670c5c1d945878416161a234c45108d1087610584510c3a08745ba426b88a209aa1d4c20b0c3a0ea4569426d88a209b22cdc4510b3508d610582348413082c10441b18c3a082c0d841ed841607b2132c61d08a2082c1328bbe8a77187410584510a7511ae105861d08d50d76105861d06b908ee30e820b08a208ec5cd46a38c3a082c20046a18c3a082c1d48acc8d3f082c30e8260845b082c30e822c8487082c30e8242837f082c30e81be84d3082c30e8269154d163e005858e8b1b002c2c645458416114430e85448afb12942be4191894a06422c2c4a50b0911c625284708af712942bd45af8c4216ba2d6c6210b590a1e18b828688c30c5c5fb84608d3b188461742598c4230c2118c23104b2213234dc145029205d234cc15302aa05d234bc491150a2a3a2edc5df0bb605ea34ac0c910e2031a349c50b11c21412348c849057200dc149468f8f962142039c07310851a2e423813904711a26423814b043e07da342c8470442026c0fa46838c3a082c11684dd08511a0615a82b710b919f639c87288ceb2dac4258b8d171e19ce2518b7316aa2d7a336c621062e30d45b5884b16c22dcc5c78ba117662f1c5ee8bf1050e30c46208589187a30bc1d98bed17b22f0c5d78b9f0ccf2e245c584a316aa14e22c4c4a518ae18fc2e085850af6149e0d5858306f219a2247c52711b2123a2bac5751085002e10585890cda292c3358667001519b611a800a8cd7060c51b4621984a1774613420b909e27f44ff86210416210a310c10910811876109883e88a31874310884c862f20fc2288317109119a666282408ccf08240f645eb8bd62132242c49d090a095a2ffc2010bfe13b44204665813604f43264663907e0284100802f0185198626e8a38826b04d427c465f829605343d243e9908e))) (q (q (ReplayFast.packedGroup 6 0x2aec568430b908e088410082e903f2210c061830a88b3040c19e405585da015417a424f83da093a21ec1ed08d1098e0f68262887307b42cc421b83da086a216c1ed0a7508ee0f6823a84c308341308c3518790fb61f6842485bf211c20f82de806b20fc01a80ca884307b454a82931552086c1e085fc88371af435c441196f219d2185c8530d6a0c2a1e5c04f0c290f0655f8491094218921cdc1f306da15d21cbc3970bba0cf21c9c5db10850b7e42386891106182215eca5d0ad6297a158cabd150a119a136c1210109076e6328c350ab504ce62e8c5f0f2204ca067cb7f1702033c15e41bd8a4622f427a41098212210a0afc10b022217aa090c5510aaa0b6a030c8450442070403081ba817702e405d828c810b0b1416f848305cd01d642781bd0706019603284fc80df117c107406b821218342a8815e8097012c41f81db10a22044425839b108a0f2c1e083d707a21b04166884d00d601bc03a8001108602742f388490eb20ac4423868505f2127c09080d504420774100836704da12341c98065054e0214205c0770dc9012e42888110eb20f2c1eb83d10d820b3442680750002012c421838f0561012e41f81db10a220443ac839b108a0f2c1e083d707a21b04166884d00d601bc03a80010f96210c15888470d0a19e42b485070442026c39487af063e0c4c12c828d088202e402542b185620f7c3f941db907e214433882cd109a19f404e875907ae0f440ed87cb0bce21043d1840e871f19e41c743df8afe16040bb439b8d820e6c42185730cba21421eecb7f01662e021e2c4c70b9a153c273439b859a21343fc8842805300a43724393909e0cf40de8397050d0e462b9865c871f127c16c4259872e213a0f6cadf03ba2b720cbc259032e04d4529419783da29aa09aca5d14be225c525413398ba04d462f412d825a04cc0bb41438286065a1c6c6f511d21bda1c3c7ad11aa1e8a07ec2110aee03f20c1ca3900ae21045338a690306292c1f8436d908e102c0f9435b909a1cf42824319903213aa17cc607108d066600080f904220664429835b10890bce06b854085cb1f2c32184ed0a990b8e42884d90f96144216fc2c502f6194437f420f8c52083a16cc6bd0e9a1c9a169c847082a22140fb42938b2e16445588ab315522a7444f8a9a851f15dc1f783dc850f19e43d24273833a1a12136c71f109d09ae33886e2846f118411b424f849e09aa11ac23514d509660f68a6c846f09642d7420d84b2310a103c26d08a209cc5b441e784da2d920f2c26d16c5057e23f815e83bf1f2c42841dd83ba083441f41dd9082184442140d581ea035433c86d4812b007404a41db8f961d6427841d98c6e21420d4c0c3035107163578714833f0fdc3594197813219320a7c27f029d06563ac88530ebe0db4427416f81f61bc209ac3570d510466364884681bf1a4c42640a5851e212202bc5870841012e03b80de8043012c01082df00aa011c02b831f0e9a0292063c6711092045c37140a5814a07740f380c6814b037c04d883e809700841728055008e015c169884b0232210c427884b0e9a0c7c06d804b014a04d41ed816f0eb221420c7c227044205f6247884482df1aac38a88450dba026c41f41678cf219dc0bb41358d5617742bb885310a21fe4094c81108f1036e070888501b50466010804700ae1d3408c81df03b61b9208cc2df00aa015c08c81e5018d0466010831f008e015c3a680df013620fa08bc393071a2172052c0a50a05034e429841f07b503265f88286812317743ac83da80b71ac424382e68043015c023830105f20c1402d80210cf219dc338884b0192211404888490d560b8c16f82e510a20b9c24381771086034c1118215026a045c20b842507360e1c27f411790ba1b8c1bf839109fd034e023805906020be416f82e30042016c02b83050cf219dc42580c9108a0244355885105ce121c421819d03820fec0b38851060a1aac02b804700b2016c010867b0cf219dc42580c9108a06740e082d90dfe07140db82e301220b9c2438177030a0b4c0be80d303fe20fa069c84101a608dc094816f0aae006c00b8117032a065c08c4167826a19e433b81770ce221240b384170a5a213a0b3c67110922174371837f072213fa09ac6790cee05dc3388849109619ec0b388410c2208fc2628135040a20fa0b3c20302cd01360268500825307e40fb8129078a09720bec1fd046e063c0be80d70f9610c20b3c671109221741c786e2826b217434086e305260e442d640c98d56214c0648853108a024409a8581108504d624e86ab033e1b6c39640c982ee07a418c88428123059c373405b80420b8c16f830500aa011c02b82d3030e1aac33c867700b6024433d86790cee212c3388849026a059c281848902ee061435588c50dfe081c12e80c902e9016e429881500b60d2c24481d8840f04d42448177030a213c19586ed10a2140c0ba85d510821bc442141358d560b9c42840c9907e00c4064412984ea20fa048c8430cf619e433b8671109621240b386ab0122030c10388c50912122c37f817705e6030c2ee81350096038c26981e302510bce12e82110822012c07180d7044e06a43928850840f1aac29886fa83b3214c33c81e909d1059e04d883e8253192c179884080430b8c16f82e5060a0be4180805500b2011c02b82d3030e0082048c09110a5) (ReplayFast.packedGroup 6 0x8663628c9b04310c1e54d86d3154a1662169cad1049d0a262148a911549086662a8c670af6149a0ffc6090ba5053e1aa835702f101260248099029d06860d0854e83fb131c1f1418d8ff20e42093c4010dc900ae018802a824b20043ff885e823f10b411d853d01c3128c5aa40af91820b42028c0510746212a028c11f10a213641b8883f015e21044238201082a0da41af837306de077c40e8125031a030c1d5884301360ba41cd8227031e173403d84891096213c33282110002180c17985ad010a0144002861d063e0d0409380e0831b0dcc1b782d2824f041c15f4125908e06740b9411f907e02bc4208847082a21140ce817281b714e429e40c18c821a92057c0af0746212a057c0af07ee105441f836906be036c27680af10a2077c06040db908620043ff82851182213c27e8109108e0dcc1b78119033a211406185cb10a2136442184ed03be036c40e862b0c3a151c04d879505d2191c0ee849b07c6173c09240db89b2152409083068183089c42382211086211440087ff09b20c1c0908548815f02bc1d1884a815f211c20a8851107e0da41af837306de077c27680af0182211426c80db0f2a06344218289023e026c174864703ba113c092810b10a2207416286510c3a140c1a085b303f9047e0608845015e0a2442180db0f2a214427681df045e049c08f817a83fb04241f1418d90a2036c3ca80c1108a02bc27681df044e08bc0938843051205ec08fc85109b215242aa8551060e0b543a582d705b6183c27740db818221140578415107e0d7c1b881df0bd2212424680db044e18a4423837301360ba422781ff040a214426c84ed06d2077c40e851110961504427842107ce01d206dc85109da08bc31d40c1908e105441f837306de06741108118815f13b40fe884710a220fc1b4835f06e20dcc1b781df0186046411380c10c7a1364300854900a215442aa844b0f2a213c42185710856117c08f884b073a026c1698469043208e410284f302120d1c0578401031a0c6c06d807b031e206440582d709de0d82225c4ed03be0dcc41f836f0186046411388510c7a13642a4822f108615bc2b881670f5e145c28a844b08fa18da31ec373107e0dbc0618119108e08844224547908e0dcc1b78119033a211442884d9011a077c1b5884b06a61e1c04d83a110be0ba40c6861a824b190c0bd84f7024a151a31dc84510a20d64241863790a2207439282e28c4b15bc2b881768aaf03fc1628481077d0c1e40e822f024e02120fec847082a21440fe88430ff221443ac830710221fca183c373107e0dbc08c8851108e10543f08843072208844224089907e2124246830701120afa20ac85310a220443ac88430ff211e20f7cab10aae2aca033c1ef00ce105230ec8510ca21872231c37908c612f230fc64f0c7912fe26984be889308bc0bd845d089118763c7851e8baf175c42f461590a2133c3c8836a8a271e3c289460594961812308c4670a6d18265b5884b10922d5c251863a8c0b178c30246078aae05e2302c4290cc2082a2afcb6b10962d845b986668ab315642af817a8bfb2ac455d4575830e05ea0fec0c3033a210c42287f90cb907de42381fd042a07da2b6c7870f1a217a26bc85109ae05da2a0c2a105460a9c0c3802d044e1c92273c78f02f51146245881d0719076e6248c5103b50f862c18378868f214c1f3834701260f82210c3a10d010fae1f383eb10b90a161fb833c8487139c12142718ada15d421042618aea0982105c54109ce1baa0f6c56d09ce15040f6828508a21874105827117d116262ba85888bef15d42b6866c8427139c2a082128bd715042738682862f1504273856d03da0c5a29ec56d0a7908762a084e703da08721d4c4e70a820ea22d0c56d0b410ed62b683b48363139c0d842658ada139c2a081ed04c910b62738541085911ae273854108d50d76273854106b9178e27386a28bb7139c2a086a08bab139c2a0869e837f139c0df44298a8210a2134c54109ce09a22c7c5410b1d002e2a0800b15022a622a2c56d0a82139c0f68544835715d40d543798aea0de22e9c56d173d17162a08a7e8b5f150453e45338ada2e8226bc42b09ae14421edc8530a66226c1ed45ad8b9a17da019c033005502be1a08605067a02bc1a0423b8a8215b42738b6b0475149e2ba85850a4d166655e8a8708cd165e3ac84da8927119c0b1c493049d040e420803b1082040c1ca81628b23115c0bd458d90920e54145457590a232b440f8cae8adb2e543608b968ad7150453f858c89232aac24843898712212a2abc5d303a621122a7c1030b89150653980c314e914ee4228a9d15521a5a013c02702f114b63628c5488ff11fc146452386221b3a1dbc7b9076d05c618881708a4314dc21e443f909205e401b843e8a3b213c12a83ef09f9143e12a829482e300dc14b4147828e05c428e45079562073c559450583a62a145598a8f0cd105ce110813f0402026c20f81fa82a305440b9851c886f1d4421b422d89ce271c32d822c8a071be447786f68a0305dc368852089e3090c273c9a1013a268a0b6ca91154a0ac209dc13b02da1472061c0c3108d03460688534895b07945bb43ad87de0c941d6889b0a65075606481d4891f211c06180d288d30774169436b86d6238c28743ab908a18a42f1402f908200bc1d54035907e039c01a4461849e)) (q (ReplayFast.packedGroup 6 0x1b4c568824f03ce084c2338537087a2d842088b790a6616742d085a30b5602fc0498ba517662f1c5ee80c904c20ecc5ec8bc3175e157c2e940af90a2211c100875d0eb61ce4139884509b2207404d868b0bce08e42f6813d044e13cc04886170e5a04ac08e80ae8257214442284d9103a05f42a484830de604ac0bd409390a2213c2ee81df012502fe423820104e6211440e817f002204f421580bf039d057e06b82e9017f12240c7409387de0aac0ca80a7017e024c1ff808d08060b2c1d240af815e057a0dcc43d0a6e055e5588ab3088e175a093cb6b1096196c4e38c351936125c2508abb15a2093c0f38b770b3a19d429985a10b4616ac0938ba50bee10f429b835d14ba188c3138157050a0b42093c84f10a60fbc15580a7066602341fc81b9024d04de5b5884710a6105c44e80b7013619c41008c35109e326c56481df18de211454d8307103a13642508ad109e6093c0fc81e70a1204e409e8b770b3a19d4542853308ce168429b85a3087a16ac2fb8ba507de0aac053833307360234049812d82b610040654091909e0fbc1558090825704dc28f40d5907e023c420885310a219c406088470136080422f84db01aa1b54284812d02560c2c174822706b1046e2bb83da811f210441f88470402214c5258ac917ca046c1398853108e2b24525808f107e2f9408d8851150a30d4427875b0eba326c5dd80b7082e212c5f28849108200ec5ab8a390412065c2b585c515260a4c10d859b072a3124428849718de128c14c8b6b0e7a0c44186859f0a8e2e941da89c70b4606fc2d5818307e216bc547849115aa098c0f28b77171a14cc5d98bc717ba0324362858918aa30f42e083b30afa2f640d58bc304ce2ebc12085d306f218242c1824f0af62b446338c5d18be0d341aa878f03960d0455d81b78852119208dc841147208240cb856b0b8a2144542884319362eec24b81df18de211454d85270942271c0df818307e216bc54786d315a2093c4258c3516ae2a4c149821b0b362aa455f8ad504c607945af8b790b3a104429985a10b4616ac42884d9103a212401d884f072a3124251829916d60c445d285f704e210f462e8c5f0a6e18741aa8467068210a2047c853108e214408d84d9108a067426a81b71092210441f803b0402077c04d8273044202dc20b82e90a1214ac3d1867b0cee0a44146884b011e0a84151873d0a8e00b406e82a708020fe40e681c28237210c08d8841108e20fc1008b571092326c4298bbb1592214424b8a390412065c2e2856b18de2f9432d8273108a2a6c29384a1138e212c5b58595037e128c10d81830b3616bc2cf8a9515520f0456a826303ca2ddc5c685330b42168c109830715a2093c30485d3176a2f1c5ee80c9046e09841d98bd917862ec4263843d150a184208dc1df10a22124420883f00762d5c64d88531776292c5648847092e28e410481970b8a15ac63780b7113a2f941b5881f103a211454e82210616142409c87a30a5619ec148828d10962dac04782b303a60c4425183a50b2a2e941d382430436046c0c183f10b3611142d7859f00ee2a5429d83b503162b542d1842904c605b40f28ad116ee093c5c686090a6614121b5c84717ca077c428836b1092210441f803b16ae326c5dd8a390412292c5298ac91892125c0cb85c50ad631bc288816110962dac251809b0ab20c2c28487a30a5619ec14c82910e7a0c441598ba50682299c2d78a950526086c2cd859f076a168c12183f108522a442488ad504c607945bb8b8d0a662ecc5e38bdd019208dc4278c350d8a162462a8c3d0b820ecc2be8bd903562f0c1338baf0482174c1bc86090b06093c2bd8ad118ce05b462e8a9d0c2a0d5c25985408ab320fc5648c9b10a2196c424884b09462dac5f2884100762d5c5dd8497147208240cb85c50ad631bc4228a9b0a4e12844e38595037e086c0c1859b0b5e167c54a8aa907822b5413181e516ee2e3429985a10b46084c1838ad1049e18242e98bb5178e2f740648237109e30d41ca86c50532162418884d1187914162e98bb5178e2f742824557821a155a268cba509a114160648baf046e2f0c5ec8c35076614122aaca850bb5153e39c86710e6113ce113818f091213ca2a3c74d0cae1cb219fc57b067d14f62d6852e8a570e5442742e390a22074329875b05c5149e422881d091618a426c817c8a2f060c2d745159716174a282cc3d041a1622081c841040204e408144bd88b62aea002c429000a14140c5433f832215e40d584bd04ce0de412040a7909e13f4445833e8067029c01944f382ee048c17944ef8312033a22dc4a1153908a662e8c5f07fa0d5c1aa845a839f211c08c82e9014208420d0cab11566073c303412f825e068206cc22901b1134629583b288f72a7455d82b108f60df20e9cab11566074c0e782a68973083462a44b3841e12e4259872c898f2d5c424884b16d6128c06d447b8c4e10a2185c84701360c2a234cb730841117e39c86710e51113e56a82628897299c2d7429985320a32216c8470e52027411082e887c711ec1f144219712174a14cc299051510561f8842887c715c4242414f829e317a1cec42915210e6e2688397872e1e9a1b9c3390a210dc6214846686df12f41bc436996c22dca1b0c4670a410d7e5c485d3175d0d1e2af85d28683297452f818b030e1562183ca91060d) (ReplayFast.packedGroup 6 0x64411a836f0af2318c6288c3d07662f642498bc2864f122c3a68326896705ec2d684830b910d8635f836089272d7c24944958e5623bc394449384822eba205c40b17a10df6283849506f911064248255052a10a4220425984b20e0c3d543f390920c4401d85c286030e0c1d1837a848f21341f9830105d504e61238138891f1cf4146416182c221420fdc20503f511e629083ab83de0eaa1d6c01d07590eae250837d108a000c2838178858311742a982c0858b21042c8847884e71e441394267818606741d540c18b5a0b14133817a81431d6c060404d844e089430b4031814200c402642f1891620741784485890a08fc23f8679074d12163ad86770f5911fe11f842b0f55018e2b2857500c50f9610883e488f71af4094440189da1f2c3d5418383061002147c19d10862a141474425840a109223cc84109da190c317446989c6000c21b445b8d56153a0f9c22703e511664228a9b0942124a129c6630555075e12981d705d5111e12c83a70706213a094c81102522374274425f8766097c5ed4445818604621d6c83f057e0eb40bc441189e21042105c5eb041621021ffc81f10a10d6e1ad823105190f66424827908fd074e0e98a5d032e082451c8a37112a297a1a5c851108a20841ff40bf817e210a11dc23b109903ce079834a824f1754093404d802201321e0c5d507810ede19285dd0d1e0eda087c573091d004e13c810e801f003c00941378d6204da060c6ad01810ebe42983af07b1100e2948844812f0b3c04b437f8d96100a141c31f06fd050e1418142886f10dc5e7435186a2145a0fbc847033a07da094c12910a5006600c801700c5110612c83a686970d2c25f40258706009221ec18909c5104630284108873204437f443797a21b842fd440d881a214221ac03705150e9e1d387a6885b211c10886ed0c15025e0368096885321241c1850e882b112c26e85168823292c4208a3709ba1052206c75d0f961032205c70f0e2e217a201c58b09090f8e3e587590bd107b6132854b03da0f6e24b8ba68783049c16943b98d86038a03ac84f04aa01d2178c74d05e10eb6038869487531164427433f80aa11020edcc49187e31440ed8c69067d0cd619a83a791e61e92068c16701a10e96423820108690e6e2ee83870f9621421cbc56f097d013634d804c84d32a3c29d8aab078103f6423820101f9096e12a82f6824f13c42c38a5308962a4413481271085053e03d86fa817f0d7405f412d953a04b206cc14f18b901e603c80d88317271c32d85e282d71d3412d406383161374420402782d6018c013434f8c422122152c349069e1002032c0650679020e154808305490dfe19c82a486f30ed42d1410f86fe0adc24641018aa613e2009c101021e004a1b5c31f05cd08ee16882c504750c8e07583228593122c1628651103a1c02059c0b305910d8624386f486b32a3c33482d286a3015c26e844a86670394205430d89961302137ca85151e09bc421430b9576073a183c5dd0f4508b641f89b704590b2e5c68212856314842508842855b210c23584a10a410a8e1cb87a28543120c29740518d56014214cc09b0c8d0a3e54786d284b7122c37d424190962dac2518468811b1d2c40d862b09d50146028808c83572a6c12d884482c706ac12040bf82c6116c05f428583ce2dda0d1c4ef07b9025e0d1809684df1194093416189b2058211ac23504dd09ce267851e800b00142fe42718da60b4a133c47d09061262131c1bf07e109865c681d884bf2eec29f425b90862a14250836084872d54121405f808a017a127cbc917b9090e236851516d614e211dc8c10a19001654e884508f6001415840fd8dae0ba200aca850475004e00a801301f9081e21c82068437086c10342398436166a0d5c1ab04cd08d60d5825e842714cc2d041df8a662ed20ecc5331765074e11a85c4832f065c2e241cf95ae098a0e6ca690b5d02be057885283330a3c42940f581ea06620d9c1670365072e291884882e706740b941c5875a214a0dcc273108d025600d8094825f1adc1f14099865a04ba015c099005504f63168436806704f401941958aaa10f20c1c34f06a20afa0bec577015d05b607383b8811f214440e808e829f15b462f413984b6091209bc4890bdd04b62ed843c8257053c62e4041837601040e14127897a05b206acbbb178502fe1d4824e816f00b415340af87de0aac1ed408d90a202bc420883f07d20232057c85310221d6423c87f91085024e42582a702f2096c156408f83b218da046c84310a202343ac88111082077c3fc81c50fe621142c0857f02ce1e8c284830b107d02364218ac9147208240cb856b0b8a214406a875d0eb6023c39c8547138e06fc0c185af152a0a4c10d883f0cb62f944208847040230d42ee8c9b10a62eec24b81df18de024c5648a390412065c2b585c50e72151c4e381bf030616bc54a82930436211c04d865b0ce22f944208201186a326c4298a4b092e077c63780b7113a105c22f8731136e084c3a3874b15222dac2488ad504c6081c09b8221085a142409c813d066a09643da87b1150a11940938a9d02da119c568824f03ce2ddc2ce86750a6616842d185ab015e1424427885303be0fbc15580a706660e6c04683f9025902be5d281b90bed024e13988451536207426c84a115522afc56a8263040e02bc0d28a85151e)))) (q (q (q (ReplayFast.packedGroup 6 0xf8664d83e084af01cc12b440b881605da18ac5151099018603088448417106418a4031861e082a006c00d00610fd626d884a861f015c18743a9938e28dc0df8841136e08b41d4404381ce010c158439389121c421c0c3b50b490a5e1ca8296848f0a9c3408071048d0cb6196884e842b212412a8214862b0e041fa83150849018e031852086b32a141ac41618f960582120c4d503bd033e2908b610481007e55983931561007600f801d019d041607f810507b90446088811d07b911665aa824308da077a137c19708b209ba28cc84900760c4412a83f3115216320dbc1b705a512fe0118bae8617294c25f41bd953a06f20e7c1cf09420c2a0e7c39d039d021e42683ef010d145e21081de8237214c1f7811a87530af41878aa4839f2a7455283a9039d145612a83ef00a9143e225850d909a0c4403682ec89b70a140ec42bd88c20af416944a596be136a0aec849109e0b1c0ae84a4810f2134424825505ea10a40128055010d06f61ce81bc8a0b0e740db44db88ca136a1d4ca8506e10d261a4885c865b0cb41d442f5909a09541f782f485db213412a83ef05d901860ce806089f3213c2bb84fc86eb177428483750f4513ce35787f283b3098433981d8837b2a941694109821206f211ec457047913c635582d0852f095414b44ef86fa2a1c134443796be10da0ebc32503ad07ee20b81fa89d706a42594477800e11da274cb6108d90c663e4831883eb211c0fc889303e90f761ee88490946212a067c0cf1095139e26a821289c7015c21e8a38882b292c20a406380c60dc226dc1d909ab2dac5b9444b806205d21d9c84905660eca148c849056609441484273883e0c941bd413590a2147c13984e680af015c22581cd026a0fc2169ca851086118416984a1153a0dc2267c6350891132e1fc83fb0d0112fe225866b037d12ee0cb853a893301ec2448845044206740dd408b8a3a019404541bf837e112c0e6813504c510561dc8a53039a10f451c826287a7163c1e943c3882a065c149837d078511ee20a8197052614ec1e141d9971e07620efcb8f03bd084e5c7821288cf2e340ef41e783ce132a232c1e716f107960f284ca886f07945bc41cf957a073a169cabd05a5074e0e98a92884f074c54a400b83a6002a0cbc197152910560cb800a8417082c23244098416119a187c20b1521015e2788056860313c42c341bf837e015a0ebc2790601049e0eb884c817f049c05f427b8d6a0632139c27310a100c613d803085330a64423402f890600ba101c30f04050d863a68360814319bc050401380262122007c145001d04de2b88136872704141c943e588ae1a34343823a86a30d4442343d385260f921b6c20106d90d461a8875910a10dfe26a8ac906fe2a5410d844f150a09a21e1c44f04350d461e18a8508120d745ab83d30b1e2b2426a8a930526086c227837d04d2088414c8a3709e20d42204c35d16ae0f0c1e9841f08f621421f2c43704350f4e27683cd8f7219c43d243c3878613c428b43c3959228e4104819706fe2a5410d844f150a09a21dcc1bf0b0d0df64228a9b094212fa066c0e500e2033215ec1ef00320af41be43b384a212321bfc00b152a0a4a1aec4f10b0e065c0058ac904720a4c5428a92825b0d7409641bd837a21021b9c25d05610cce0c3812a8563037418f83b8825b0ac409641cb909209540e54321809e01e2132c10d01fe0212111c7b3097508363068524840f0bac32486fa83d3026c110833283b71a6408c41b1813605b20d5c6ad084d00be23e85cf0e121262015c09b057e1022011c51516d614e2008c011108a06744234011908e20fc1e983d7079a0f541e18843002219c4424802307ca05fc017402390a200040088843107e030c33d86790046195426d884c802306ac365884307ae069c0d2801102ea0f5433d802b10a106ae338884881e71c8c37a402b902613643ac818d0f9621341b985d88023210c41f83d7078600441bf812f00e62134338884906220bb412a884e8023210c0ce8a9b136e13c42c38197001612842ca8a8515262aa455f89c7107e196c0d8841504de081c33d8665146e082c11181e70996210426e8011034e2f9401581550d362b246378a4b035619c41a3884916ae131c5b584cf03be128c5d88213179215142d48bdf019208dc5dd826517b60ecc10681ed187e315c2e081da805720fc0158671109100be33b816703d2213c06b832101e621040848201072a00ba26dc84f07e6210226ac19709e2161a269c1dd03e90c862698320872704741c944cf96d6133a070cb6b1096132c2cf80e103c9133e0f38b770ce90db609f836c899b084420f840e887b292c26e827e886f09a422744118822119a205c6530a010fb621e84368733102c5e742038406105c1cc83ec899716745b58b7688b32a1413443f189e20fc2002c00505a50a3e4238ac9051e0b4a13fca53089509be22781cf051e2b1a111c843150a09bc1698459033a2b1a10ac84904fe072a062c8110d5e1fca029c21504462172013c0c500a6009a012c02510911306428851911e6147a25fcaa9157d125624a872d0d7e059a1e2c4cd078912f652e8a5f0aba158442f4063857a018a124c849013e09d416182490bc1124e1ff86f4825304a4429436f96d6079c5bb859d0cea0ed40ec8bc70b5216ac2d88bdd01921b1462a8c670af6) (ReplayFast.packedGroup 6 0x5145f2814b18de05342518ac90772065c134844f06fe003c24b8bbb10a20e9c33886770cf22dac0708b57095a0b2c2d18c350b56033c0ff84670c26032405680dd8ff21d641ef80c4815b213c05684d10a65033e32d83a88173212c423800d028a2f940a58c6f09462b244e383e9146e06fc1dc8197150a09a4227837f001e125c5dd88511082196c250827b019e1ee44278c3516ae07945b584ad0596168c2d589b7006211840ff84670c260324299869d17862ebc5d88ba5098e02b405c40cf90962144007827b103a0fa4420816f0942211c006814517ca052c637814d09462b244e38a37037e0ee40cb8a8504d2113c1bf84971776196c1d3867b0ce2059c5b580e116ae060409b8489095a112c4db8723071a0b2c01885a308c207fc2338613019208dc42785330aee092c05a40b98a422a6c20440b58d3a09745e182ab0acd02b604b817c810f08941d886e5063e053a039c1bf0772065c134844f151e09c4142865b01ca039c09589b70b62033c212846703a9011e42084530c1a0c2427a403f989214b201ec5cd03f9003e00788470136089416e841f0c16069c0a582e9008e17fc4288847001e052c112809b083e0d0c422884d05ba0ba430581a710962074140804f09b2030c01e86c1059a132405c86e5056201ec328853c807b211c42583e910822144007814b044a026c20f8343108a182c0d382dd05022134174884f02de011c3dc81d707de207402784d90186077401e8325108a2074423841f0672194432985d10b5a10b4297817f072500f62608073045600fc426809b007a115426486d1049a02d4158403f807e16b4150817a80e71e7c3cc85108093026c18d80eb0761011e4278325109a0fbc424804906220b0c03a82ab010d003e4278851109a0fa44208847044a026c02386bd10221d644258073033a025c056821705d2101c0fd841d079e0f4400783e910a221041f18046801f212418882ed01ba02f400782470f96029433d838681bb013c42683ef044a026c12a83290a1e02d41b940ad90a20fa442080471096211c03981e9109a025c027875910221af41f78225013605340a281490d360f341558577049a21241778311065204e412e8691056202040bc80e901d602d40c481b9083a000a039c85107d22104023884b009e204435e884d07de211c112809b108a15cc1c880ad042e0ba40ee807310a20fa442080470eb219c43e5838680e721241888255001a01cc04d83d7034a069c1ea8211016a0ca41b94073823210741e783d105da067c02a80b500e60374071849b063e0c6c03d82e7000709541f7842f0606000c2b240ad8d7a0e444258759102221341f78847029a05140a483cd05562124176850d0622095428783290aee000412e856b01e618c2023c3e9108213b41f48851008e210442487b90ce20e9a040c6ff0a060c7c295404790a221341f783e91082211c112809b06220954425804f001a086410b82e9008e101c04b81e9083a020436082cd05560f1c2a28185022a0a9c056867b0ce2059c34880a5093205e405e80b9024e0dac06e40ad808e211c425800d109a025c2bb821907d22104428809b042e08941748407083a02040f482cd0a8a0a9c12a831107de02b41f4885110821ee427683a6815b13b4223828b006e02f404582ea8103213404b8205001a013c12a831107de089404d82ed05ea066405a80bd015a132c06e831b018e045c14587b90be5011e4238225013608641748205042e212c624800d009e213412a831110a20fbc1f48081059a0b3c5f282110a8a2eec08c841d048e076433d86710d22029405e80b905d603740718047063605e417e80c683b32e9c56489c7146e06fc1dc8197150a09a422783d3151e09c40f383b516d60a140ec8c6f069621043dc84ed074d0d2e0ff8baf186a1492040c84d04aa0c441f7809b05ea143418a8199016a02b406e80e3063a020403e4247909a0954188824681030d2c04084048433212c62484a3108e00344268255062221446378ba7138e0ee41f48a37037e065c4208ac9028a0aac28782ed0a1a0c540cc8001065609dc54283ff027209745dd8269151e0f4c5f2844f16d603841da856d0ce22d5c34884ad025609840798845153a0684552846103fe2ebc61a82188adb0fa4420884d07de0c4412a8847109600340a282ab0a1e0cac13b856b029a0e9c42840f38cf205bc38886250da2122407982568ad71ee4253833e8acb045c04540cf837e2a3c4228a9b04e2128420480ce8a6730d429945258432149462e4515986a14522afc5b70b721bd212dc3ef04b5156e5c081050cfe08ea2acc84f07de1a9a292c4d50b562f0c26d80c90a5a16fc10c842518be058c3c883e108d214921d6c01b0759143e006884d0556143a295c07b07950d161c183448a2b145431f857b07c214ac0b145558cd609fa2a7c3e102c5086626a8bc30b56136c10c42ed909a0c441764545801e112a2a0c03705720a2a29ccbc3020a0d7a10cc5b101920862299cc3d0a6514de28f821883ab08d430981d507c114ce61a85150c7e15ec1f082350a570644294cc490b7d149634e857b187a18fa231cc3d0a29073652981cc862f0c5c23145238ab6319228fc6c50b7914563628c5689b72f245ef44d5978e169a236cbc717bd002e00585948527002c1494425993615f220ccc9b0b09)) (q (ReplayFast.packedGroup 6 0xee425d844f03ca2dac25682cb0b46211c5f28c350b56213c42281e9153a214432d870902660ea401fcc3516ae2f9420f8c6f16be07fc12086130192147c212816307c215ec01f8c66805f1cec307872e800f0fa44208851005a211c20f814d007a2d5c1ae8ac9138e28dc0df83b9005212ec22781e5153a211442584a3029205140078be518de125c5dd865b109e30d400383ff102200bc5d283b50b4616ac5b584ad04c2184c0648515187a1a745e18baf075207fa003c3e91082211c016841f029a21441d3884f094e00f4014884b108a07a40a48145001e1aac20e8049009e026c0038081010e0ce407380e90256010c18f83210652112c2bb82830496024c1cf83eb00c9010e61a884717ca003c24b8bbb1096128c5ab835d1592271c1f48a37037e0ee425d844f03ca2dac25682cb0b4616ac427884503d22a74355841f18de105c20e889d10a2012402782250cb60b9c1d4807b16be07fc1208c490c2616c4064852d18ce15ec0c8816307c20f3c1e483bd00c20704153802b04a202c41a484fc805f0aac04b8198800f0fa44208847005a107c0a68851074e30d45f2800f092e2eec42584a3007a2d5c1ae8ac9138e28dc0df83b9005212ec22781e516d612b416585a30b56213c3d987b7094e21140f48149028a1aac20b841d009e026c32d8707005e0c7c16d832102da001c03e402f9082107c61a89c7146e06fc1dc84bb089e2a74422803d16ae2f946378731075210cc0ff84a5175e184c5e180c90d3a30f428a87590f961e8a014c3e9108221440168847083e053401e8149028a212c007816f103a00a40f48073094e213c017867b02ce060409b8489089615dc391824b01060e32017c3e9108201cc42784a71096211c01481e9005a2144007881d02de05240a286ab009e026c017884b09460fa44208851005a211c20f814d007a2d5c1ae809b044a003c027802900e61ecc5b5859f109e129c0f4881d029205143558417083a28dc32d8ac9008613845b58c3504f62d5c3558be518de125c5dd89c7077206fc0cb86e90e6226dc1168433061e0ed424885a3089e16ac25682610c26032428a8c3d0d3a2f0c5d781ff150a06da021c043056203b40748079063e0c8403e40798e0e20743558731071a157c2da8078805f020404386510ca603b4073802f01120c7c1908329089615dc125809300fe0972044c6ab01520b9c24485bb0b6e05dc09182e48107123412e82a700ff0eec032407d8652112c2bb824b0126123403283e70d0101e618c82d706120832039c84b108e00a40f4802d10a2003c13d881d07d221040b7841f029a00f45ab835d094605240a286ab17ca31bc24b8bbb138e0ee451b81bf032e196c56483a70cf6059c5b58181026e12242cf844b136e1c8c1878265071a124422784ad0596168c4278c350aee092c09985ab04ba0aac5d282610c26032428f842502c60f842bd8c67189214b201ec7b90ce20cd2014c851103a0fa4420816f108e00b40f08149028a105c20e884b001e089404d803d0f72129c42780730cf6059c0c081370912112c2bb872304960e34246825d056e0eec27c806503060a9c014808880e70fa451b865b138e2b240398271136e0c3a039c3e9108200f461a8847005a2f9400784971776212c2518ac9138e0ee451b81bf0786065c1be844f0f722d5c0f284a716d612b416585a30b56213c428827b103a05240a286ab083e31bc04d8b5f03fe090430980c90a2a30f434e8bc3175e2e9418882ab07de095403682f70e16008404380e70736022a036c311109e01b4038804b865215dc2ac403d9592271c1dc83e9146e06fc0cb837d089e0f0c423802d10a2003c13d881d108205bc42584a3029205140a68be5083e31bc24b8bbb0cb60e9c33d867102ce2dac0708b57030204dc24484ad089626dc39182cb061e0e342d1827116be07fc1208613019208dc4278c350a2a15dc12580b5187900b6007849717762144423884b0092013c4e383b907d228dc0df81971082089404d865b15920dfc5428269151e113c025884916aa213c0f28c35005a0fa442088510096212433888470f72052c0a683a6805b0ba41a1811903ba211454d8271018606940d384a104f62d7c01e8be508ca139c2d185ab08b62dac18f89b707960ec4016840900fa03b4073852100fe00bc22c824304660f7430980db01922ec45e1869d0a6631bc1d1832505020e2404181930165012e007884b108e026c1128a8510a20fa451b865b138e2b2400680731096128c423800d1592271c1f48a37037e0ee40cb809b044a2a14134844f001e1aac1bf849717762144024804f1082052c0a28c6f17ca02e44228a9d033a06e42f28205019e1ee4253884f186a2d5c0f28b6b095a0b2c2d185ab01c607fc2338613019202b40258845009e025c03c8c49174a0c74072404b8652112c2bb824b0096097405d8811056101ce1a18119108a2a6c0d281a70422128413d8be5136e213c20481d70a4231bc61a800f092e2eec56489c707d228dc0df83b9032e211c04d8225150a09a4227837f151e09c40f38b6108ca139c2d185ab109e092c425800d0aee0ca44288845103a128c355804f16d60d1c2338613019214cc34e8bc3175e2e94155825d189201cc15840e588260dba071c65b0751033e4e383e9146e06fc4238a8501722a74422884b001a) (ReplayFast.packedGroup 6 0x1c2c381884916ae0d74251842b047e2dac2cf8177030a088c54e830118de125c51b804700ae129c3db84bb186a013c0ab844f174a12b41da82610b46184c2d580c90a2a30f434e8bc3175e07fc2308aa5150a2a3a021c3bf089a1d343558031085608fc1118809102e1f2c25a84b1096e11cc2a8854c805b001c3a680030d5600c4428802d01f603e433b875b0ca606ac03980d0805b211c003800317ca00a442480410e9a1aac0ce82df0062087c425800d10a22b24016848702ee061402183a500da213a021c487047e05dc0c28c49091601ec06e86ab0aae31bc42484a3092e2eec51b804302ee1bbc20640438846194402184a7109e01e45d282ab0622013c0348021009501e65ab835d0602015c25d844f03ca2dac25682cb0b4630d42d582610c26032429685bf084a058c1f0857b18ce317c1fe87730ede117432184b70a99010e27f8176805b001c014884900821d3400186ab108e00c442880dd109600341df838d0e0600b407b8181093a04bc2a387270e7a1cec219867b109e010c51b813100760e542e3828c8087000c24b8bbb005221245ab835d1096128c5b5859f076a168c4238041033a0b7c4288a9d000e0c045f28c6f1592015c25d844f095a098430980c9046e01e43d98c350a2a30f434e8bc3175e07fc0218aa5150a2a3a03ccc6f186a10043b58060805b000c014884900821aac003874d108e00c410f884b02ee061403c803b074a00b44274079800e00a442480410e9a000c3558847033a0b7c0188177030a21443888a9d047e10ac1118b5706ba212c2518b6b0b3e0efc385870301ba0c045f28c6f001a125c5dd8ac9146e015c25d844f095a0b2c2d18047094e1edc61a85ab009e2e9413086130192145461e869d17862ebc0ff8043154a2a1454740738d9a1402036c849007600b2030cc4918be14da027c84f10920aac188806d04b5011e0bb84c5047e10ac111847f005e1f24023404388c204f40ab404187d20102016c39500590106422800310a2001c420816f0e9a1aac024812f006205da014c003000e1d3422d400f98ce11c2001c3e9109a212c4238043043e0674039884f07de01e4424800d0622095400184a7007e013c16682cf05561a6c2a28577001e04541e3804101160a9c17580290515013e426884f04aa0c441f7850d062a0bbc2bb808a8007211c021819d05be210442880030d7e1f2c2424003908e000c03c88491096003442780730086067416f821f1082001c4268851009e0f1c16682cf05561a6c2a28115008206ec153807b077e018433d84ed074d018642688490622211c052802900c1013e423800300f2212c0398043033a0b7c420800710a2013c24387cb0909013e4278847033a0b7c3a683bf00fa21341f7884904aa0bbc17d830305fe0c4418a850d082e10740ce821f0cf6031c3488179009e044c0e383390926070a03ec4ed074d00fe2a08848805302ac05e82e8800721344278079109209541888847109600341f78043033a0b7c10f8841000e1d34428800f023200a404882ab0a1e053435e88110a1a0c54177800104ee0cac11187ab050e00fc272825d0f920f7c07b83fb08720c34170870f08ee000a03cc8470086067416f884110a219c43dc84ed074d013e0068577109a095418882f5048a0bfc0274073908e010c0ce82df1082001c425874d10a2122c40e816f0092195c4278495062601e4424800d00e6060435f857102d6095c393867b00c101e626f803d09f61b42030c849109a0954348806080e72134424884f04aa0fbc1888167047e1b7c1d3850d05ea0c542538577067e022c454843480c3213418883ef04aa0bb409382eb059a0c14027c54502f1012635d82f0807f213412a800d028a197c155850f0cf6059c195803e808721442938006807f09741b04031893e15a2016c849013a027c13a872d0652092c2474029908e067410f884d0232003c0a482ab0a1a046a001c2fb0005003e4238145034a0462003c851108e0fa4420802d083e001c42484ed0079001e56489c707d228dc0df83b9032e211c04d8007150a09a422783d3042e003c0168be5083e31bc20b841d092e2eec428884b0092128c0148845153a00c433886770cf22dac0708b5701ba12b416585a3186a038c2d581ff08ce184c064803e8063212c4238029108a2a742518ac9138e0fa451b81bf0772065c04d8007150a09a422783d3042e003c0168be5083e31bc20b841d092e2eec42880491082196c1d481e7186a00c45ab8b5f08ca139c2d185ab03fe119c30980c9007e1d643e58386807f30d442784130a3e10940b183e10af6319c624852c806313b401e402987d2003c428802d108e026c0038c3517ca125c5dd8ac9138e28dc0df83b9032e2a14134844f07a6128432d884b136e00c423081e700522d5c5af846509ce168c2d58217083a105c024884f082609ec01f402987d221044288847083e13b401e4007908e00b420f885107d221040a6803d10920fa44208851005a211c20f814d007a003c355884b044a026c01480070cee19e406e804f07621b9418f807b00860b9a027c00f092e2eec42584a316ae0d7456489c707d228dc0df83b90976113c0f28b6b095a0b2c2d1884717ca30d42d5884f108a07a454e865b01ce04ac1d4803e8087003c24b8bbb1096128c5ab835d1592271c1f48a37037e))) (q (q (ReplayFast.packedGroup 6 0x80433883ef0136088404b81b905d203f420e84170a120dd412680a70546041c0ad80cb054a0afa00ec17310a5005e3388853033a0fbc2fa83b7083e034c16682cf0d32088408c40159096214400188490ce22d545648a4b108a128454d800b0472149c4e380ed082a13bc22781e50136196c40e84d910a6213c00a8201010217d461a8a3918920b8c4db8035029e02241d384610f621ed421b801716aa13a42908a850821005e5dd89b717ca007462e8c5f045204ac3c680ff020a185c00b80cf0c320c4c5d382db02d90076078801d149603c4082811107da0d0405c846b0b5603dc08540818402000c3e5809b108a207426c83ef083e050c14c8385081e058417184cd044e030c0d3814f049a185c259861d09f10056424867116aa2b240018a4b108a128454d800b0472214429389c701da1054277844f03ca196c429884f07de2f944208a37026213742fa83b70f72098c2308c35029610dc5428bbb06e226dc2908015017e008c05680c700fe2f0c2d580c90102118c294817101ce058c1f0800f18c631243194171883e0ff4034416d8d561cc20b5c3df066d02264e384151496062c04486610511043e20a8ac9021d055e0b9815682c3080409f840f03e606a2080c4570201057e39c84f0821f1184147840f0261005632d89c715920052034c845103a136404184830186043c0c780690231055e04d8140823713b43e5811a828308840ce82f909a6050432240f78a2e03dc011415190a6067419281c5075e0b3c16681b503b5053e284815e829b04bc037842a81d330d4074414b847a21020a4c61906c5023e5aa8003149628dc29389c704c6210426e8a9b159201145428370808b0d7c07b813a8057026c0f48c5d18be0d34095835506a60d5c02281b100560c6c18e81af0c3607d2043c00310a2026c422808702960524047414b908a173c241808303d611120a4c2c5033607ca098c4151496210451b84dd04c60a22025cc5d18be0d543c7804a81d3037c075816307c204c40744009901a002209ec42705250036006842681db03b421340b7816e0aa209cc50505a501ce3e58072824f032409340f98a2e2d5c26380ad01f1049e11b8138814715dc19482ab0145045633d8446819f098406785ab06be045403f8bc302660324370813c803f12b461a8261019e16ac093846115622acc00f81ef0bbe11a40998613028b16c40648144824f30d425280f30c72317462f835f0f220d5c03f8bc308d2049a0a3c61500f605ea0a2c52d01a2038c1f0816281e3145c06781150b562e9c2d8849701e103e603f80c9019e2f0c2d5808101f104f634e8138827713a425f4139986a001a09bc0c9000d04c6624852282530674422881d09b2030c113804d09d5049e0648126800f118c29480d1000e058a077c13301dd049e34e811d986a047208fc4c3072d0476231852901a208d4003c3e1000e312431940f98a3e118c07c411b86ca22fc11740f7803a044423c40f3895a18e428b80cf01e616ac5d385b1092e03da079c35f018e01fc07941158a2e0d7c063807f01f5044e63180e8818f2eec06340f38b5616c407940fb8b56032407d410b8b6203c630980d1019203c40b140fb8a5a147c07cc0e701c6153a07bc61301e70344064823501e314b4077c0e307c102fe05f812d16c20872014c10b023a00a2006c301001a018a076c41507720c2a075cc690831001e634800681d331a423840e798ce1062072cc670321038e633800681bf30f42b140d596c21192068cc6f0849033e16584d4818f084c26a40bd876a135205dc2cb0b4502e610985a2816b0b2c2d240b3861e1242058c39d0921008e01181de815b008c5d840ab88422ec2052c11f1095024606f8090805b22cc016407d80fa10fa00bc017075900be3db802e813f213c0198395065a05d2046c7cf01190276427825507de0e54196803305550266153829681230d6c285406d895e112202bc30100ae065c1878491089e1294130806d078102261878aa481031a741ed8080810f05844284083908a120c2e784028103150c12f407f81aa136a03ccc5d18be0d34095835301de01e203ec849070609e412882b3052900e615c8038807b13b401e407b82a204ec4288651028e144a03cc0f110b901ce06b806e807300e414b406d803a04441a04069859a0b3c34c40638602138a030c4270a75016e3fc8573102613ca001c8510006010a027c2b902e1012e1d58062808f0954427404390a61af43ac81288083195c16c402d865e0cc4423827503e100a63a686ab059100362aa8056800f31bc2bd4003800e211c42580030052010410f874d0d56003442083a5109e2104424810300d900364238041033a0b7c428800d0cee1d6c3e58386801b00b44238be5000e000c01480410d5621443a6819d05be087c24b884b1776003407b805b0a8e1c0c39d8433109e010c1d2809900d9010e4248b5706ba128c5b5859f076a168c40e8a9d1022205c1808c6f159228dc02b84bb089e12b41308613019208dc02187b3186a14540ab8c3d0d3a2f0c5d781ff08c22a945428a8e808720446378c3508021da4030400d90a200b41ff80070082000c3558847033a0b7c10f8043000e00a442480410e9a000c3558847033a0b7c0188177030a2144016881d1022205c5f2821f109600345dd8ac9008e0e94036884e808f) (ReplayFast.packedGroup 6 0x5c01188451096213c13c8853083e06741d783f906220e0c12a820b042a10a400980af056a054c02981188047008c428402b806e0ae402f4025870608541f9827d0999008e429801d083e008c0a8884e8047213c0058017003a212c13c852701360c44429841f070609541f7820b042a10a4012802b003a000c2508527138e214c20f8a9b0136043c00b8b57159213745428a4b1096146451b826306e2148427480ed06fa113c21b800b06ba079401180c71892128c32d8be5092e2dac26380ab00fe032411b8bbb17861a7425c89b70b7e07b4074402b81120dec1d0802b00ce01d4123402b87de0e0c13c81a5034e028c14e829f053601d413981e3016d0076429884d10960074015884e803b002c04d801d109d00ae428801716ae000c26e802b1592002c429884d109621140b98a37041210f452583f1037a2e94213853b153a0a240e784a51776128c24b835d17ca31245b5859f06f218e41af824f1786032411b869d097216fc0018a4b109a0fc424b8ba5002e214c20f8ac917ca30d407486330a9603ac29f8235098e0f840898a85009500b654e802c8057213c428804f10a6212c20f809b081e213424b8be51776002c2518ba5002e2d5c5b5800309ba13b442987cb008a271c20a8a851592292c51b83f1027218e41af8bc30d3a074c134844f095a098430980c906ba167c1bc8237083e312401784b9153616fc110802b01ce08d41f08113186a18ca027c8530006002c42587cb002e2d5c1ae84a316d6167c250884d092e2e9420f8be5033a099c54d8a85138e026c1dc8415021e2eec13784a50c720de4309835f019208dc5e1869d005f2eec250800309ba213424b8ba5002e214c5648be51496312425c85bf009e026c00184d9103a00bc27686ab083e080409f864702c2015c0f9804d05aa09b42a4404f946e0fc41b88521098e14fc2a580e8808b207435586290e9a00a4267402d950a17c200bc67110a6002c00b8841027e212c0228033005901160058045002e212c420885310a209e44268203027e00ec188841f009e06740fb83af09960a5c427404f8102213a00bc045109a013c427801710a1013e427800b109609e4022884d10a60e0c12a804f01122144422841f064a002c1c184ed0f961ee426c884d07de147440e808100d2021c30e80508113213442983ef04aa0c941c1831102aa054c155831501160bd2022c045109d015e04d841f081e04a4323404590a60c9439c841f0016011435586590e620db417c822110820504284815502a606b405783e50f72052c27b82d10ffe0482022c6ab108a214c192800b07061ce420f8659008a0fbc425801d10a213643e5881d010217e428e861d00d201463dc814b10a2136409a82c50ed60f12022c00b10a61ce432c8535109600743988ba5138e1d1c3a58bbb008a214200ec279064a0e0c20f8841027e00741bd824b00a101160018be500162b2432d8a9b10a6107c42284a1021e2dac0d68497149603b420a84ef089e0fd4309828507720f0c0f384a3016a032411b84ed09ba1364050881d0f96052461a89b701b2147c02b8003040204fc32381f3008a063a02bca37055a0da41af8bc30d3a118c074854b0a7e2a14052401d8066133200ac5f510a1003e5d284a5001e02f407d400f974a129431c8ba5109a184c23685390875002e428804310a2212400a884d16d6212c355849715921ce45d28b5517ca000c525800b0ce2116c61a85f500c6196429a87470e96210451c8427027a271c10082390cb6003c0f4822105d214242cb83a7136e02cc22784ad03ca015c1c085ab003a043431181a3011d00763da884d092e2e94525855b003a023a007c849002a213439c86ab001619c429a865b16aa2b240018a4b00c604f411c88510bea210410089c7084e28e422d874b0e8e196461a80a116d6125c5d28be5108a2a6c27784a109b220740c6844f029e12b40f283a70f6a26dc02b8089070211842d580a70c46003a053c84d0e721aac3388535138e125c5d28be5055a04ec12780c9000e1a745dd8bc2811f0f0431c835f049e0324003869d17762f0a00ec84d001f189c25e87ff05a1002e0058173001e002e00a884d0d56002c428818d1089002e00581730016003e00a884d109221044278325035a067420f86ab0e7219c422d84ed0f72196400e822102ae0be426982d104760d9c1fb87ff04620cf409081088017107c4288849002a213442586ab0006211426c881d0136002c100813f0286191c20781f3031e03d43e58044801700545d2884d092e2d545648003149621142508a9b001608e44288527138e03b420a84ef089e079420f809b021e12941c08b6b0c72196c5f2808f049e032411b884d109221040d684dd16aa2e945258527138e03b420a84ef089e129442284d915362dac24b8be50f96116c04684ed186a1d1c0a489b701b2147c624800e808b1224355845b08be0bcc379812309ad007642084570aa6110c00e400f96aa18e451b846b008a093c064852d01ce058c1f0800f18c618cc34e8bbb17850056428804310a2005442480a707c6213c4208097014e212400a885107c6210410085971022211426c809b05c6053a053c0a702e6212400a885107c62102053c01510a2212442783e310820204425401d8202210200ac01510a2213c4298849002e210400e80978f96)) (q (ReplayFast.packedGroup 6 0x13b4425800f004e2b245258a370412137413f84270a76113c23d8b5703ca128c61a8a9d17ca271c0f4865b00522eec095843716d618e407c89b7032900760058013000a0c4442782550006001c4228019108213b4425800f004e2b245258a370412137413f84270a76113c23d8b5703ca128c61a8a9d17ca2eec6248b6b095a007c00d86e103de02ec2d58a850039007e5648a4b146e082442084dd04fe109c29d844f08f6079461a884f17ca04ac00680f2803b2d5c5b584ad189230d44278be50be2118400f863901e62e9c28b801d07e202ac02584c6804f1a4408a803e80332144429801910950056427839504aa0abc194829705660a9c013837500c9001e0038853000a212c00a80131082214400c8526804701c412980548033213c04b8518802b000c00384ed0c52214417187cb09b220740b7811b058201bc31286d1064e12ca003c007000a214c42783ef00160954188809b002a2104081820100760e54066884b0066027428682f5065215dc01c808a802b214456480031496271c20a813d09ba03b4005885300260014003884b002a28dc13180b1089e086c0708b6b174e312456484dd082a292c0768a3704c602c422784a31776196c4278255186a0c445f280190cf619c43488b57095a26dc1e0863901e20ccc067401989da1f2c26c81491592292c20a84dd01da28dc13180b1089e128c5dd808d0cb62f9401e83a716ae1ecc3db84ad073209841bc8613024e1a745e1835f0c7226dc1e04015909e1464338809b109e0fbc12a8311040200ec1ca832d0a32027406683b70a1a01941948098800f000c00a8841005e001a00bc31b0645001e428800b00062b240098015108228dc4e3865b1096128c525820909ba09fc09e842707e202c4227821b092e30d45f2800f136e2d5c1e081e5086e2eec05d85ab16d618e428b86130192001c34e8bc30156036c542812c802b213c005803b04020014188801301360334425851910a2116c18f8671109e214c1f7853100660e5412a832d0f961364050814f055e00d4183809f0652028c0328093053e1b1a007c6710be900365258841146e13741f881bc800b003c54e8ac90006292c0068841147208241f881cd002a001454285f0802b30d45f2884d092e2e94564800d1472082400780031496004c1f881cd08f6109c29d844f03ce2dac1fa83810b56002c42584a3002a1d3422d8b570c720d7c12780c9000e1a745dd8bc2802b2b240068a390412003c0018a4b002621341f881cd08f6109c29d844f03ce002c24b8c35108a2a745d28be5138e196c4258b6b09460fd41c085ab1776008c00a81e9094630d442780190256005a00ac9b7032900365f28bbb109a125c005884b09462e94564800f0006292c0098049001a018c29d844f16d61d344228a9d109e005426e81bd07e228dc100804f08b62d5c25682610c260324355803110a6105c20e8c35060211ec07083790b56026c11082e902b2014c022851f01a2058c1f080e30a5a312c427884500160e5401d8a9d0f96014433d82910056118454285f080a30e1c02880a88057141c0d082bf0055014e0f7835880a31274215404f8372214a024c015000613740078ac91496271c20a81bd136e062a022c079005604aa00acbbb109a003c5d280130016000c24b8c3515922f94525884b16d6128c00a874d08b60c04031800d16ae11ec29d86390b3e113c1af83f50089005624b8be51496271c1dc841501da11ec29d859f089e0de41fa85ab0c260324003869d17860d7c31c801516ad01165e1869d178630d405e84db0b5604da014ca9d108a292c4208a370262098c15e401798922f942cf83f5002d003e001884d001e21443a686ab025e18a43e584510092155c06b807302ee053408f8724802f02f43098016801f00a40058a3900262b245f280031496271c32d841501da098c046884b0946003c0228a5d14be006431186270aba15844268bbb0d56125c61a884f174a2144624881d010a08a43a38b6b024a013c5ab835d0b3e0de42d585b101a2058c1f080e30a5a0324309826100a212b2022cac9150a04e2011c84d092e30d45d28be501aa098430980c9000e1a740228bc2801f002c42584a31776213435580130006023452589c701da105432d8c35109e00a451c8ac917ca2144624881d0046297452f80190c46189c2ae8561045202143a38b6b024a013c5ab835d0b3e01440074023827a28e44e3826301da196c56480b1089e086c0f38023136e2a1409640239892214461a884f174a035413080450045014622789b70165013e0af884c808b0d7c5b58368803b31244288c35109e2f945e184db0192007408e402f90a20b8c02240298052214200ac671002900a661a884d092e004c001865b0016212c25184dd174a2b245f28a4b007a00bc0148b57084e271c4db835d0bc602c422781e517760de45b585ab095a098430980c9000e1a745e1835f0c722a1409c40298f9613b431480290236083c16084ab018101163e584ed025e01bc388402f89b21f2c27684dd1496105413f89c7041205342188a370a361eaa011cbc3174a21345f280bd09b616ac0648127003b14b434e85bf179e2f4437080d10e3a03bc0b140178b560512009c85300260c9442740138016214c00b801d0026210409f838b00760594188884b04f20572009c01d0016) (ReplayFast.packedGroup 5 0x847108620fc0028851109e000c000867b0ce219e433b83f301ba2132000c00b109e00240818019000a214400386b5031a21140ce87f9000608043e58759018a05cc2c087a30daa14240008275044207e2004c019000a214400386b5031a211400187cb0eb205cc1c340078016001400c8851109e000c426839504aa0fbc1968007062200ec10087cb1096008c04d8014800f1f2c3ac83e3070e0c4412480248007212c42788510f96002c0028759108213b412c837707c600644088003108a15cc02d84d9083621341fb8311008e001c33d801102ce072c0c084890aee063c23a833f07a20aac02e8118800f0014420800b10a21d64001884500b621340238311013615cc20d83f71022020c425884f0f9613b412c83e300320e1c13c8325068a08540a3833f009a0b74155400390a2001440886bd1096213c3e5800b0eb22104276825906ee0f8c00c80030cf619e433b816701ba05ac0c0884d07ee0c44023802903961a4400d81e900e213e43a68487040d000e00286bd0016212c251800310a221041f18b57109e1f2c3ac84ed04b2292c51b820909ba09fc1bb8c3515920d445f2838704f20ecc00987f9031a125c1f880c5001a2a7401680610b02073c0f28007000a004c3fc88510eb203142c08019109e21043e58387064a002c425827906761edc3d9881109da09641bb83e30622011c163834f0ab20f6403581e90366002400e4007974a12941c085ab000e204435e84ed0f961d643a6838f05b2010429a840b0ca6187c3668701090201b2003c9c703d2196c0038bbb150a184c4db812d0192003c28f8bc30d3a118c5b584c70a7e152c06f811318c603940b18317002e0eaa00ec4530355004e00c884f000a21443ac884100061f2c1c383250016212c13c881109da09641f1884d0622011c28e855908820f6403d818703d20aec3218449028e0b6445f80128033010c42840179566141c0f7859300fa0c4c0b44013895211ba003c84d000e04ca007ca4b09ba04b4131841502722e941af8b6b06d1001e095847d0e1200dc048400590a2002c42580130f96001c002884500322104427831110a6007400f874d001e009c0388417083a09544228311004202540e881c904d61a0400b8116804f0e1c3ad875d0cae02a436f8314801f004c001800b000a0c44003884500322104427825509da212c007802702562b245b584a3186a2eec6248be5149628dc104884109ba09fc213853b089e2d5c256847b03ca03c431c83f1037900864228077044206740108059062a0f1c0e04029909e0fbc35381cb0aed007e0058013000a0c4442782550006001c42280191082)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400081008804000040080001000000000000040044000000010000080000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400081008804000040080001000000000000040044000000010000080000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400081008804000040080001000000000000040044000000010000080000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [31, 52, 86, 90, 102, 156, 175, 186, 206, 215, 219, 228, 235, 250] 0x400081008804000040080001000000000000040044000000010000080000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j8.mp hpred)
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

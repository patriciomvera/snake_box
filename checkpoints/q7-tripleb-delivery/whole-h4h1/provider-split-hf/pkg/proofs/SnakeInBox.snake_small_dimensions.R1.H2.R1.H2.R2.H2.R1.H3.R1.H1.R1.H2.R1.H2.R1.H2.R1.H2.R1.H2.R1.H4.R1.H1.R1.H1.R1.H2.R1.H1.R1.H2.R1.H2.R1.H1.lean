import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1ce1bc33863) (leaf 0x1f63cc758e3))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x1da3ac658ab)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x11ae2e26e)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1021e434859) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x10ea1b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x14f69728c))))) (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba344668c5)) (.fork (leaf 0xfe1bc3384f) (leaf 0x122894))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1376674cc)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1d2394718a5)) (.fork (leaf 0x10d18f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xee1cc1b833)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x150870)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ca33462845)) (.fork (leaf 0x1d61b43582b) (leaf 0xc157b2f4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1822844e899) (leaf 0x12a64d276)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ba3546685d)) (.fork (leaf 0x11e23445883) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x2102202402803004)) (.fork (leaf 0x1762d459833) (leaf 0x14b8e6))))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0x1e635c69893)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1f23dc798b7)) (.fork (leaf 0x1762bc5588b) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x1de39c53867)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134838))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17e2ec5989b) (leaf 0x15787e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 51 [49, 55, 115] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 30 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(conC h 6 (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 102 [104, 98, 110] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 34 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 93 [95, 89, 77] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1a631c61883)) (.fork (leaf 0x1d21a433865) (leaf 0xb8569236))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1d632c5586b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x122e3e272)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021fc3d86f) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x5)) (.fork (leaf 0x1622b454831) (leaf 0x149862))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1e61dc3a873) (leaf 0x124898))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1722a452889) (leaf 0x141852)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1a625449883) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xd219c32863)) (.fork (leaf 0x1722dc5a839) (leaf 0x1538f6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1b234464889)) (.fork (leaf 0xfa1b43282d) (leaf 0xc8589310))) (.fork (.fork (leaf 0xa212422809) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x13e8cc)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ce394718c3)) (.fork (leaf 0x19a2b44e88d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xda1341680d)) (.fork (leaf 0x16a2cc52895) (leaf 0x14d86a))))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf21dc39837) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xe214427811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2744d893) (leaf 0x114621440))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x1ea3cc5a8b3)) (leaf 0x1fa2f45d8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 97 [99, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 32 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 37 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2023045e8b9)) (.fork (leaf 0x398370680ce18823026) (leaf 0xb4561234))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x17e2844f88f) (leaf 0x11ee36270)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1b235c6a859)) (.fork (leaf 0xfe1ec3585b) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x2023fc7e881)) (.fork (leaf 0x1822c4578a9) (leaf 0x153ea028e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x19a3144684d)) (.fork (leaf 0x1021c43786d) (leaf 0x123896))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x13a66d280)))) (.fork (.fork (.fork (leaf 0x15e1bc17827) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x16224446889) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xee19c2b847)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0x176ee65ca)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1111c7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xc4d82302))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1e23bc758af)) (.fork (leaf 0x16629451883) (leaf 0x13d84a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x13a2444688b) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x14620c11803)) (.fork (leaf 0x1e62ec598a3) (leaf 0x14c868))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1ba3646a895)) (.fork (leaf 0xfa1d439855) (leaf 0xe05b924c))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1622b45288d) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1722644b889) (leaf 0x11161b434))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x1de39c578a7)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x2b9)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 96 [94, 92, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 31 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 102 [98, 70, 38] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [19, 55, 87] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(bitC h 34 1 2 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1aa334628c3)) (.fork (leaf 0x1d21c434865) (leaf 0xbd5732e4))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1822844f899) (leaf 0x126645274)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1b23544c859)) (.fork (leaf 0x18624c41803) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x5b036)) (.fork (leaf 0x1121b1) (leaf 0x15d6b3294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1e234466851)) (.fork (leaf 0xee1cc31833) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1762b4558a3) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2744c895) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1f22e45a839) (leaf 0x1558fa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1a2334658c5)) (.fork (leaf 0xe21bc3582f) (leaf 0x121812))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023c4768e9)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x134e6227c)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1d639c718c3)) (.fork (leaf 0x11218d) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xda19416825)) (.fork (leaf 0x1ea2f45a895) (leaf 0x16bed029c))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1b235c4b857)) (.fork (leaf 0xee1cc2b837) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x17e2bc5382f) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1f23a4728a9)) (.fork (leaf 0x17627c4d88b) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1da3ac668cb)) (leaf 0x17a2d44e83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 98 [97, 102, 106] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 33 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 23 1 2 (by decide)),(inc h 49 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(inc h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 90 [94, 74, 122] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1ce19c23827) (leaf 0xb255d2b8))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1de3ac7186b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x138840)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1c23646b8d5)) (.fork (leaf 0xfa1ec3985b) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1822c4578ad) (leaf 0x14785e))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1da3446688d)) (.fork (leaf 0x1de1bc3382f) (leaf 0xd1d9c336))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc69873)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1386694d0)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1da39462865)) (.fork (leaf 0x14224447889) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xda19426845)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x173ee02a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ce35c648c7)) (.fork (leaf 0x1d61ec35863) (leaf 0xc357f23c))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x1da394668ad)) (.fork (leaf 0x1c22844e891) (leaf 0x12c651278)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x15623c45883) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1762dc59893) (leaf 0x161ebc296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1ba35469855)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1d62bc5582b) (leaf 0x144681286)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1f62ec5989b) (leaf 0x18ff1862e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 51 [35, 19, 115] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 31 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 35 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 42 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 93 [89, 77, 125] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1d21e434867) (leaf 0xba56d236))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x14227c4e891) (leaf 0x124e42274)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23646a8c9)) (.fork (leaf 0x12622c41803) (leaf 0x12c828))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x4e01c)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x15aeae292))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1a233464851)) (.fork (leaf 0x1e61d439833) (leaf 0xd95ab248))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1d22e454889) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x16a2644a893) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xe619431823) (leaf 0x2023c440871)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x1548f8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1d6334658c3)) (.fork (leaf 0x1da1b42682d) (leaf 0xca58d240))) (.fork (.fork (leaf 0xd214424809) (leaf 0x114a27)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x133e6027c)))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1d6394718a3)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee15c1b817)) (.fork (leaf 0x1722d452895) (leaf 0x1696cb29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0xfe1dc39837) (leaf 0x128820))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1e23a4728c9)) (.fork (leaf 0x1762744d893) (leaf 0x115623444))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1ba354668c5)) (leaf 0x1822f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 33 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xe21a433865) (leaf 0xb6565234))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1d638c6586b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1398c2)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1f23646b8c9)) (.fork (leaf 0x102a03) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x2023f460881)) (.fork (leaf 0x1e22c457891) (leaf 0x1566a5290))))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1021c436851) (leaf 0xd5da4246))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1622a453889) (leaf 0x13b66f280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x1a22c448889) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822e45b8b5) (leaf 0x1528f4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1d232463889)) (.fork (leaf 0xe21b43284d) (leaf 0xc6d8623e))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1c62cc51883) (leaf 0x13065927a)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x202384688a1)) (.fork (leaf 0x19a2b44688b) (leaf 0x12f82e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x15222414809)) (.fork (leaf 0x1722d4598a5) (leaf 0x1656c3298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1ba35462855)) (.fork (leaf 0xfa1d432855) (leaf 0x12781e))) (.fork (.fork (leaf 0xc214427849) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x15a2944682d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1d239c728a9)) (.fork (leaf 0x1722844c889) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1822f45d8b5) (leaf 0x63e)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 36 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(finish h)⟩⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1ca334648c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0xbf57723a))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1c22844f891) (leaf 0x128649276)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1c23746a89d)) (.fork (leaf 0x19224444809) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x6a054)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x15e6b5568))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e81b) (leaf 0x1ae35469893)) (.fork (leaf 0x1e61ec39833) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1762b45582b) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1ee3bc738c7)) (.fork (leaf 0x16a2744a815) (leaf 0x10de14266))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x17a2d44e895)) (.fork (leaf 0x1f62fc5e8bb) (leaf 0x15687c)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x19a32c6288d)) (.fork (leaf 0xde1ac3382f) (leaf 0xce595242))) (.fork (.fork (leaf 0xd613425843) (leaf 0x1f63d479873)) (.fork (leaf 0x1131a5) (leaf 0x13666527e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1e639c718a3)) (.fork (leaf 0x15e27c4888f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xee19c1b827)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x14f8ee))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ee1dc33857) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e2bc4782f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1422744681d) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x1d239c728e3)) (leaf 0x17e2ec5b8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 34 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 30] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 115 [119, 123, 99] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 93 [94, 95, 125] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(bitC h 17 1 3 (by decide)),(inc h 38 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1ce1dc37867) (leaf 0xb155b2b4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f63bc758e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x11be3026e)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1021e42c839) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x2023f47d8dd)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x15069928c))))) (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1a23346288d)) (.fork (leaf 0xde19c2782f) (leaf 0xd159b244))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16e2bc538a3) (leaf 0x137e684ce)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ca38c52865)) (.fork (leaf 0x11218f) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x20230440841)) (.fork (leaf 0x1ee2e45b8a7) (leaf 0x172ede2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ae324638c3)) (.fork (leaf 0x1d61ec3786b) (leaf 0x11e88c))) (.fork (.fork (leaf 0xae12423843) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1422744c821) (leaf 0x13c8c8)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x19623445883) (leaf 0x12e82c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x2402803004003004)) (.fork (leaf 0x1e62d459893) (leaf 0x1616bb296))))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1111d3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x12689c))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1762bc5582b) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16e27c4b893) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1f62fc5d89b) (leaf 0x18bf102ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 51 [55, 59, 115] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 30 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 91 [92, 83, 123] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 99 [100, 97, 107] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 35 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(bitC h 40 1 2 (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 93 [95, 77, 125] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1c632c61883)) (.fork (leaf 0x1d21c434867) (leaf 0xb956b236))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x13a844)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1c23646a899)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x7)) (.fork (leaf 0x1e22c456891) (leaf 0x159eac292))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c2344668c9)) (.fork (leaf 0xf61d439833) (leaf 0xd85a9248))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1722c454889) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1a626c49883) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd619431823) (leaf 0xee1cc33863)) (.fork (leaf 0x1822e45a899) (leaf 0x17e6f52a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1d236464889)) (.fork (leaf 0x1da1b43284d) (leaf 0x120890))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1121ef)) (.fork (leaf 0x16a2b4548a5) (leaf 0x13365f27c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1e63ac728e3)) (.fork (leaf 0x19a2744680d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xba1540e815)) (.fork (leaf 0x17a2e45a895) (leaf 0x168eca29a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0xf21dc2b837) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x112a23)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1d239c64869)) (.fork (leaf 0x17627c4e89b) (leaf 0x114e22442))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1ee3cc5b8b3)) (leaf 0x17a2ec5689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 97 [101, 113, 65] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 33 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x2023045c8b1)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xb5563234))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1f63ac7186b)) (.fork (leaf 0x1be27c4d88f) (leaf 0x11fe38270)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1c23646b899)) (.fork (leaf 0x1f61ec3985b) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x2023fc70881)) (.fork (leaf 0x1622bc54831) (leaf 0x148860))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3746684d)) (.fork (leaf 0x1021c437831) (leaf 0xd4da2246))) (.fork (.fork (leaf 0xda17426845) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1111a7) (leaf 0x13ae6e280)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x16228448889) (leaf 0x132834))) (.fork (.fork (leaf 0x10218428821) (leaf 0xba16c2684b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x1776e75cc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1a232463889)) (.fork (leaf 0xda1ac3282d) (leaf 0x11f88e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16629c51883) (leaf 0x12f65727a)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2023846e8d1)) (.fork (leaf 0x15a2744688b) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12222408809)) (.fork (leaf 0x3643c85b0b416628849032) (leaf 0x164ec2298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1b235462895)) (.fork (leaf 0x1ea1d439865) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xa213c26811) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x17a2b45288d) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1722644a889) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x17a2ec568ab)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x2bd)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 96 [92, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(inc h 31 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 102 [110, 118, 38] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 36 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 89 [90, 91, 81, 73, 121, 25] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 86 [82, 94, 70] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ca354628c3)) (.fork (leaf 0x1d21a432849) (leaf 0x11d80a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14227c4c821) (leaf 0x13b846)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1101d9)) (.fork (leaf 0x13224444809) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x6604c)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15deb4566))))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1ae354698c3)) (.fork (leaf 0xf61cc31833) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1762b45588b) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1ce38c638a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x1da3345688d)) (.fork (leaf 0x1111b9) (leaf 0x1857032aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1a23346588d)) (.fork (leaf 0xe21bc2782f) (leaf 0xcd593242))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x10f1a5) (leaf 0x13f84e)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1d639c71863)) (.fork (leaf 0x13e2444788b) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x16ced229c))))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0xfe1dc2b837) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de2bc5382f) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1d239464869)) (.fork (leaf 0x13a26c4681d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1ea3cc6a8d3)) (leaf 0x1822fc5d8af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 34 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 43 1 1 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 27 1 2 (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 102 [101, 104, 70] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(pinD h 38 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x2023045f8b1)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xb355f2bc))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1f63bc7586b)) (.fork (leaf 0x14227c4d88f) (leaf 0x11de34270)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfe1ec3986b) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023fc778bf)) (.fork (leaf 0x1e22c4578ad) (leaf 0x152e9e28e))))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba3346284d)) (.fork (leaf 0x1de1bc2782f) (leaf 0xd2d9e33a))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1e638c69873)) (.fork (leaf 0x16e2bc53827) (leaf 0x1408d0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ca31452865)) (.fork (leaf 0x1a224447889) (leaf 0x106605262))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0xbe15c27847)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0x1518f2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ae31c61847)) (.fork (leaf 0x1d61ec3582b) (leaf 0xc3d802fe))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1da3945686d)) (.fork (leaf 0x1c22844e821) (leaf 0x12d653278)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x10f1dd)) (.fork (leaf 0x19626c45883) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x11620c05803)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1626bd296))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1ea35469855)) (.fork (leaf 0xf21d439855) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x1d62ec5588b) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x16e27c4b817) (leaf 0x110e1a432))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0x2b5)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 96 [95, 88, 128] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 31 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 102 [98, 110, 38] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 39 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 99 [97, 107, 35] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 35 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 106 [105, 122, 42] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1aa324628c3)) (.fork (leaf 0x1d21a433829) (leaf 0xbc5712e0))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1c22844f89d) (leaf 0x125643484)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23646a899)) (.fork (leaf 0x18622c41803) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x5702e)) (.fork (leaf 0x360300588ae1582a048030) (leaf 0x14a864))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1c234466851)) (.fork (leaf 0xf61dc39833) (leaf 0x12581a))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1f23d4728b5)) (.fork (leaf 0x15e2b45588b) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1d239c638a7)) (.fork (leaf 0x1aa2744a893) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x2023f44087d)) (.fork (leaf 0x1f22e45a899) (leaf 0x181efc2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x394368670cc1963084504a)) (.fork (leaf 0x10216d) (leaf 0xcb58f240))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2023c4778d1)) (.fork (leaf 0x16a2b452825) (leaf 0x13466127c)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x130830))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17a2d452895) (leaf 0x14e86c))))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1be3646b857)) (.fork (leaf 0xee1cc33837) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x15e2ac4782f) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1e23a472869)) (.fork (leaf 0x1762744d81b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1ea3946a8c5)) (leaf 0x17a2d45683d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 88 [87, 86, 84, 96, 72, 24] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 57 [59, 61, 25] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 90 [94, 82, 74] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1a631461883)) (.fork (leaf 0xd219c32849) (leaf 0x11b806))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1f63ac6586b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x121e3c272)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1f23646b899)) (.fork (leaf 0x1021f43a86d) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x2023c460881)) (.fork (leaf 0x1e22c457831) (leaf 0x1576a7290))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xd65a5348))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1d22a453889) (leaf 0x13be70280)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13625449883) (leaf 0x10960b414))) (.fork (.fork (leaf 0xce19431843) (leaf 0x1b235c2c857)) (.fork (leaf 0x1722dc5a899) (leaf 0x17aeee2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2381701e02003c05006) (leaf 0x1b232462889)) (.fork (leaf 0xe21b42682d) (leaf 0xc758730c))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1de3ac5786f)) (.fork (leaf 0x16a2a4528a3) (leaf 0x13165b27a)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1d639c728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x165ec4298))))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x1aa3144a855)) (.fork (leaf 0xf21dc39867) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xc214427811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1b22e44c889) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1722dc5a8b3)) (leaf 0x17a2ec5a8ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 97 [98, 105, 65] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 32 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 88 [87, 120, 24] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [43, 44, 107, 108] (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 23, 71] (by decide)),(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 54 [56, 38, 22] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 36 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1ca354668c5)) (.fork (leaf 0x1d61ec3686b) (leaf 0xc05792f0))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1822844f821) (leaf 0x12964b276)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x19226444809) (leaf 0xf7de825a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x73066)) (.fork (leaf 0x1762d459893) (leaf 0x15eeb656a))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1e635469893)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1762bc558a3) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1ee3bc73867)) (.fork (leaf 0x13e2644b893) (leaf 0x10e615266))) (.fork (.fork (leaf 0x2c43883906a0cc19031822) (leaf 0x1ea3545a895)) (.fork (leaf 0x1f62f45d89b) (leaf 0x1887092ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ba3346584d)) (.fork (leaf 0xfe1bc3582f) (leaf 0xcf597242))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1f63dc798e3)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x136e664ca)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15e27c4780f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1622b41882d)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x16fed829e))))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1ee35c69857)) (.fork (leaf 0x106a0b) (leaf 0x129822))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1f63b4758cb)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1378be))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x1de3ac738e3)) (leaf 0x1fe2fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 34 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 53, 57, 17, 113] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 93 [94, 77, 125] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(up h 121 [123, 125, 113] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1ce19c31847) (leaf 0xb0d5a2b2))) (.fork (.fork (leaf 0x1721041c837) (leaf 0x1da3ac5586b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x11b62f26e)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ee35c63857)) (.fork (leaf 0x1021e434839) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x110a1f)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x14fe9828c))))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1da344668c5)) (.fork (leaf 0xfe1bc3382f) (leaf 0xd0d9a244))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x137e6827e)))) (.fork (.fork (.fork (leaf 0x7e0bc15827) (leaf 0x1da39471865)) (.fork (leaf 0x11018f) (leaf 0x131832))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x1508f0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ca35462845)) (.fork (leaf 0x1d61bc35863) (leaf 0x11e80c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1c22844e899) (leaf 0x13c848)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x13623445883) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x610a212422843084)) (.fork (leaf 0x1e62d4598a3) (leaf 0x160eba296))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x3a43c86d0d61a834c49052)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x12681c))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1d62ec578ab) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1ee39c53867)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1348b8))) (.fork (.fork (leaf 0xea19431825) (leaf 0x14227c4e89b)) (.fork (leaf 0x1f62fc5d8b3) (leaf 0x1578fe)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 51 [49, 35, 115] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 30 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 107 [99, 123, 43] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(up h 55 [51, 63, 23] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 38 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 31] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 35 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 50 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(low h 105 [106, 107, 109, 121, 73, 41] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 93 [95, 89, 125] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1a632c61883)) (.fork (leaf 0xe21a433829) (leaf 0xb8d6a236))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x12363f272)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1c23646a8c9)) (.fork (leaf 0x1021fc3d83f) (leaf 0xf15db256))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x85)) (.fork (leaf 0x1822c456891) (leaf 0x1498e2))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xf61d439863) (leaf 0xd7da8248))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1d22a452889) (leaf 0x13d673282)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1a625c49883) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xd619431843) (leaf 0xea1cc32863)) (.fork (leaf 0x1822e45a8a9) (leaf 0x17def42a6)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1d234464889)) (.fork (leaf 0xda1942682d) (leaf 0x120810))) (.fork (.fork (leaf 0xb212422809) (leaf 0x10d1ef)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x132e5e27c)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744680d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xde13c1780f)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x1686c929a))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0xf21dc33857) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x3ec3f87c0f71cc3585b076)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1f23a473869)) (.fork (leaf 0x13e2744d88b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x17e2ec5b8b3)) (leaf 0x17a2ec5a83d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 97 [101, 105, 65] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 32 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 57 [58, 61, 49] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 40 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 37 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(low h 123 [124, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x2023045e8b1)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xb4d62234))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1f63ac718cb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x11f637270)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf61cc3585b) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x2023fc78881)) (.fork (leaf 0x1e22c4578a9) (leaf 0x1546a128e))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1da3746688d)) (.fork (leaf 0x1021c437851) (leaf 0xd45a1246))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x13a66d4d8)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x1a224446889) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xa213c2684b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0x1776e72a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x19231c62889)) (.fork (leaf 0xda1ac3284d) (leaf 0x11f80e))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1e23bc738af)) (.fork (leaf 0x1c629451883) (leaf 0x13d8ca)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x2023846f8a1)) (.fork (leaf 0x19a2444688b) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x18620c21803)) (.fork (leaf 0x1e62ec59893) (leaf 0x14c8e8))))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1ba3646a855)) (.fork (leaf 0xea1cc32855) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1da2c45688d) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1422644a889) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xea1a432825) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x2bb)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 96 [94, 88, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 31 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 102 [110, 118, 70] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 39 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(pinD h 36 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ca334628c3)) (.fork (leaf 0x1d21e434865) (leaf 0xbdd742e6))) (.fork (.fork (leaf 0x18a15422843) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1c22844f899) (leaf 0x126e46274)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x18628c41803) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x5d03a)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x15deb4294))))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1a233448851)) (.fork (leaf 0x1e61dc39833) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ee39c71867)) (.fork (leaf 0x1aa2744c895) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3703e0600b916c2a04c038) (leaf 0x184f022aa)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1da344668cb)) (.fork (leaf 0xe21bc3384f) (leaf 0x121892))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023c4748b1)) (.fork (leaf 0x3482d0560a814a28842024) (leaf 0x134e624c2)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1d639c718a3)) (.fork (leaf 0x11718d) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x15a29416825)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x16c6d129c))))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1be35c698c7)) (.fork (leaf 0xfe1dc33837) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x15e29c4782f) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1f23a472869)) (.fork (leaf 0x1422744d895) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1b235c6a8d3)) (leaf 0x1822fc5d8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 98 [97, 102, 114] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 98] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 33 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 92 [91, 96, 84, 76, 124, 28] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 102 [101, 104, 118] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(low h 82 [81, 84, 86, 90, 66, 18] (by decide)),(prev h 37 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x118a2f)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xb2d5e2ba))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63bc758cb)) (.fork (leaf 0x14227c4d897) (leaf 0x1388c0)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0xfa1ec3585b) (leaf 0x12a824))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1622bc56891) (leaf 0x1478de))))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1da374668c5)) (.fork (leaf 0xfe1bc2782f) (leaf 0xd259d338))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1e638c698b3)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x140850)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1da39452865)) (.fork (leaf 0x16224447889) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xea1942a845)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x151872)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ce35c638c3)) (.fork (leaf 0x1d61ac3184b) (leaf 0xc357f2fc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1da3946686d)) (.fork (leaf 0x1822844e821) (leaf 0x12ce52278)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x19623c45883) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x161ebc576))))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1aa34c62855)) (.fork (leaf 0xf21d439865) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1d62ec558a3) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x1da394568a5)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0x2b3)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(conC h 11 (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 31 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 102 [98, 110, 118] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 39 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 35 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x19a324628c3)) (.fork (leaf 0x1d21a433849) (leaf 0xbbd702de))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1822844f89d) (leaf 0x125643274)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1b235464859)) (.fork (leaf 0x14622c41803) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x5602c)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x15b6af292))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1c234466891)) (.fork (leaf 0xf61dc39863) (leaf 0xd9dac248))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762bc568ab) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1ee3a473867)) (.fork (leaf 0x16a2744a893) (leaf 0x133836))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x2023e440879)) (.fork (leaf 0x1722d454839) (leaf 0x1816fb2a8)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d63346588b)) (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0xcad8e240))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023c4778e9)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x133e604be)))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1e6394718c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xba16c0e81b)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x1696cb594))))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xee1cc33857) (leaf 0x1288a0))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x2023e47b8d9)) (.fork (leaf 0x1622bc4782f) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1762744d88b) (leaf 0x13683c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x1da394668c5)) (leaf 0x17a2d45689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 98 [97, 100, 102] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 33 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 37 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x19631461883)) (.fork (leaf 0xf21a433865) (leaf 0xb6d66234))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1d638c5586b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x12163b272)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1b235c64859)) (.fork (leaf 0x1021f43d86d) (leaf 0x12b826))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x2023e470881)) (.fork (leaf 0x1622bc48831) (leaf 0x156ea6290))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1021c434851) (leaf 0xd5da4346))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1722a453889) (leaf 0x13b66f4dc)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x340580a012223846010) (leaf 0x10960b264))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1b23542c855)) (.fork (leaf 0x1722dc5a8a9) (leaf 0x17a6ed2a4)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1a232462889)) (.fork (leaf 0xe21b43282d) (leaf 0xc758723e))) (.fork (.fork (leaf 0xa212423809) (leaf 0x1fe3bc758af)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x130e5a27a)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x15a2744888d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x19222424809)) (.fork (leaf 0x1722d459895) (leaf 0x1656c3584))))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1ea3746a855)) (.fork (leaf 0x1ea1d432855) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1da2b44682d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1d239c72869)) (.fork (leaf 0x1b22844c889) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x1f63ac5d8ab)) (leaf 0x1822f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 97 [98, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 32 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 36 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ca354648c5)) (.fork (leaf 0x1d61b435863) (leaf 0xbfd782ee))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14227c48821) (leaf 0x128e4a276)))) (.fork (.fork (.fork (leaf 0x24c2981b02e05009c11006) (leaf 0x1c23746689d)) (.fork (leaf 0x15226444809) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x72064)) (.fork (leaf 0x1762d4598a3) (leaf 0x15eeb6294))))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1e6354698c3)) (.fork (leaf 0x1e61cc31833) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3545a875)) (.fork (leaf 0x1d62b45588b) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1ba3544e895)) (.fork (leaf 0x1f62f45d8b3) (leaf 0x1568fc)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x19a32c6284d)) (.fork (leaf 0xfe1bc3584f) (leaf 0xced96242))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1ea3cc69873)) (.fork (leaf 0x15e2a4538a3) (leaf 0x136e6627e)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15e27c4788b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x620bc1682b)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x16f6d729e))))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1ae34c63857)) (.fork (leaf 0x1ee1dc2b837) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1de2bc4782f) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1ba2744681d) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1a433847) (leaf 0x1da3ac728e3)) (leaf 0x17e2ec5b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 34 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 83] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 93 [94, 89, 125] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 102 [101, 98, 38] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 38 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1ce1bc33847) (leaf 0xb1d5c2b6))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1de3ac718ab)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x11c63126e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1ec3986b) (leaf 0xeadce252))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1622bc568a9) (leaf 0x150e9a28c))))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da374688cd)) (.fork (leaf 0x1de1bc3384f) (leaf 0xd1d9c244))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1f63cc71873)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x13866927e)))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1ea3b472865)) (.fork (leaf 0x12223c46889) (leaf 0x105603262))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xba15426845)) (.fork (leaf 0x17e2dc53837) (leaf 0x1736df2a0)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ce324638c3)) (.fork (leaf 0x1d61bc3584b) (leaf 0xc2d7e23c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1822844e891) (leaf 0x12be50278)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fa3746689d)) (.fork (leaf 0x13623c45883) (leaf 0x12e8ac))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x640a813024043084)) (.fork (leaf 0x1762dc598a3) (leaf 0x1616bb574))))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1ba35469895)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xdedb624c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1d62bc5588b) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ae27c4b893) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1f62ec598ab) (leaf 0x18c7112ae)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 51 [55, 35, 115] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 30 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 38 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 35 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1c634c61883)) (.fork (leaf 0xf21a433829) (leaf 0xb9d6c236))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x14227c4e899) (leaf 0x13a8c4)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1c23646a859)) (.fork (leaf 0x2022043c841) (leaf 0xf25dd256))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x87)) (.fork (leaf 0x1622b448831) (leaf 0x15a6ad292))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1e2344668c9)) (.fork (leaf 0x1e61ec3a873) (leaf 0xd8daa248))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1d22c454889) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1de3a473867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xe619431843) (leaf 0xf61cc35863)) (.fork (leaf 0x1822e45a839) (leaf 0x154878)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0xfa1b42682d) (leaf 0xc9d8c240))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1131ef)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x13365f4bc)))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x1d6394718c3)) (.fork (leaf 0x19a2b44680d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13a2540e815)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x168eca592))))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0xfe1dc39857) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xc214426849) (leaf 0x1141f7)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1d239c54869)) (.fork (leaf 0x13e2744d81b) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1f63cc5d8b3)) (leaf 0x1fa2f45d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 97 [105, 113, 65] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 33 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 37 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023045c8a1)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0xb5d64234))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1d638c658ab)) (.fork (leaf 0x17e27c4b88f) (leaf 0x139842)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1c23646b859)) (.fork (leaf 0x1f61ec3585b) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x2023fc60881)) (.fork (leaf 0x1822c457891) (leaf 0x1488e0))))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1da3344684d)) (.fork (leaf 0x1021c436869) (leaf 0xd55a3246))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x15229c52889) (leaf 0x13ae6e4da)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1a228448889) (leaf 0x1328b4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xbe16c2784b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x152874)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b232463889)) (.fork (leaf 0xda1ac2682d) (leaf 0xc658523e))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1de3ac738af)) (.fork (leaf 0x1c629c51883) (leaf 0x12fe5827a)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x2023846c8a1)) (.fork (leaf 0x19a2744688b) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x1322240c809)) (.fork (leaf 0x1141b3) (leaf 0x164ec2582))))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1ea3746a8c5)) (.fork (leaf 0xf21d432855) (leaf 0xe0dba372))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1da2f4568a5) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1d239c728c9)) (.fork (leaf 0x1b22644a889) (leaf 0x13583a))) (.fork (.fork (leaf 0xd219422825) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x2bf)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 96 [92, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 36 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(bitC h 24 1 3 (by decide)),(prev h 51 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1aa334648c5)) (.fork (leaf 0x1d21a432829) (leaf 0x11d88a))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1822844f891) (leaf 0x13b8c6)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1c23746a8cd)) (.fork (leaf 0x15224444809) (leaf 0x12d82a))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x6704e)) (.fork (leaf 0x16e2d459893) (leaf 0x15e6b5294))))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1e61ec39863) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1ce38c53867)) (.fork (leaf 0x1aa2d44e895) (leaf 0x10d613424))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17e2f45d8ab) (leaf 0x185703604)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1ba334658c5)) (.fork (leaf 0xde1ac3384f) (leaf 0xcdd94242))) (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee3d479873)) (.fork (leaf 0x1111a5) (leaf 0x13f8ce)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1e639c718c3)) (.fork (leaf 0x15e2444788b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xde19c17827)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x14f86e))))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1be35c69857)) (.fork (leaf 0xee19c2b837) (leaf 0xe75c738c))) (.fork (.fork (leaf 0xea15422815) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1de2fc5788f) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1d239454869)) (.fork (leaf 0x1ba2744d81d) (leaf 0x11862926c))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x1ee3cc6b8d3)) (leaf 0x1822fc5d89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 34 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 93 [94, 95, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 38 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x2023045f8a1)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x11a804))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x1de3ac658ab)) (.fork (leaf 0x17e2844f897) (leaf 0x11e635270)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1b235c6a899)) (.fork (leaf 0xfe1ec3985b) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1622bc56831) (leaf 0x15369f28e))))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1da3346288d)) (.fork (leaf 0x108a0f) (leaf 0x123816))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1e634c59873)) (.fork (leaf 0x1ce2bc53827) (leaf 0x139e6c280)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x14224446889) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10aa13) (leaf 0xde19c27847)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0x176ee62a2)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x38c3986b0ce19031c43046)) (.fork (leaf 0x1d61ac2582b) (leaf 0xc4581300))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15629451883) (leaf 0x12de54278)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1c237c6b89f)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x12620c09803)) (.fork (leaf 0x1e62dc59893) (leaf 0x1626bd578))))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1aa34c4a855)) (.fork (leaf 0xfa1d439865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1d62ec5582b) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1422644b889) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0x2b7)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 96 [95, 80, 128] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 31 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 102 [98, 118, 70] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 39 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 99 [100, 103, 107, 115, 67, 35] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 35 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1ca324628c3)) (.fork (leaf 0xe21a432829) (leaf 0xbcd722e2))) (.fork (.fork (leaf 0xca13422843) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14227c4e821) (leaf 0x125e44274)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1f23646a859)) (.fork (leaf 0x14624c41803) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x5a034)) (.fork (leaf 0x10e1b1) (leaf 0x14a8e4))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e234466891)) (.fork (leaf 0x1e61ec3b873) (leaf 0x12589a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1d62bc568ab) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c53867)) (.fork (leaf 0x1aa2d44a893) (leaf 0x10c611266))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722d44c839) (leaf 0x15587a)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1181cb)) (.fork (leaf 0x10616d) (leaf 0xcbd9031e))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023c4778b1)) (.fork (leaf 0x1ca2d452825) (leaf 0x1346614c0)))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x1e63ac738e3)) (.fork (leaf 0x10f18d) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x1422741081d)) (.fork (leaf 0x1ea2f45a8a5) (leaf 0x14e8ec))))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1ee3646b857)) (.fork (leaf 0x1ee1dc39867) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xb215422815) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x1f23a4728c9)) (.fork (leaf 0x17627c4d893) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1ee39c6b8c7)) (leaf 0x1fa2f45a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 98 [97, 100, 114] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 33 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(filled h 25 (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(bitC h 36 1 5 (by decide))⟩,⟨(bitC h 53 0 2 (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 37 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 90 [94, 82, 122] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 59 [57, 51, 123] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x19631c61883)) (.fork (leaf 0xd219c32829) (leaf 0xb7d68236))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1f63ac5586b)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x12263d272)))) (.fork (.fork (.fork (leaf 0x105125) (leaf 0x1f23646b859)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x20238460881)) (.fork (leaf 0x1e22c4568a9) (leaf 0x157ea8290))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xf61dc3a873) (leaf 0x124818))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1622a452889) (leaf 0x13be704de)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1d239c718a7)) (.fork (leaf 0x16625449883) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xce19431823) (leaf 0x20238440861)) (.fork (leaf 0x1f22e45b8b5) (leaf 0x153876)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1d232462889)) (.fork (leaf 0xfa1b43284d) (leaf 0xc7d8830e))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1de39c5786f)) (.fork (leaf 0x16a2b4528a3) (leaf 0x13e84c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1e639c728e3)) (.fork (leaf 0x19a2b44888d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xba1340e80d)) (.fork (leaf 0x17a2d4598a5) (leaf 0x165ec4586))))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf21dc39857) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1e23a473869)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x11462126a))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x17a2ec5a8b3)) (leaf 0x17a2ec5a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 97 [99, 101, 65] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 32 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 2 (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 37 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 90 [89, 94, 82] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1aa33462845)) (.fork (leaf 0x1d61b43584b) (leaf 0xc0d7a2f2))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1c22844f821) (leaf 0x129e4c276)))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0x1ba3546689d)) (.fork (leaf 0x1922a444809) (leaf 0xf85e925a))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x79072)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x14b866))))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1d62bc558a3) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x1de39c63867)) (.fork (leaf 0x16e27c4c897) (leaf 0x10e615428))) (.fork (.fork (leaf 0x101163) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2ec598ab) (leaf 0x188f0a2ac)))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x19a32c4684d)) (.fork (leaf 0xde1ac2782f) (leaf 0x122814))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63dc79873)) (.fork (leaf 0x16e2bc548a7) (leaf 0x13766727e)))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x1e63ac71863)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x103e00260))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x1622bc1882f)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x1706d929e))))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1021e43a859) (leaf 0x1298a2))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x1f63ac5d87b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1f63b47586b)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1ee3cc738e3)) (leaf 0x17e2ec5789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 53 [54, 37, 117] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 34 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(bitC h 48 0 0 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 93 [95, 89, 85] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 102 [101, 70, 38] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 38 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(up h 125 [117, 93, 61] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6160c281930419126655f8acb1695125e1f78b8b07e112562088b910825124e59b82c9171e0b12164c2c9166d12463a58b3e88db2cac3f286b708d911be2608b3e88db2cac2b08a410dbd09d613a826f0405022e04585bb167111ae59d83eb07e6026c20e820888cf2b4c3c5445f8266102a22ec329064a08220ccc199165911664bb89790409114e1cd84c8888f180c59444459216243c10644438d0e25e432d444189da13bc3c844339076275c4c94429916a22e4102442596520dd4204c08701c9101e16782d5041110167e48fd885770aec711440385763882200c2bb1c3d0ffe15d8e1c87eb0aec70d426184c234d21f4c2611a650f9e1308d3087c7098469743e184c234b2132c2651a4d0f461328d248793099469143c184ca34821dfc2651a3d09a61348d08877b09a468343bb84d234121dcc2691a050e561348d008727002c67c4391852a32a21c0c295194d0d9e14a8ca486c30a54651435f84d6321a140c28118ed0d761408c7485130a24634429d8512319a133cc59053a099c6254355853a311a1a5cb27109d0d1e593857e86732c8c2b5413b964a04ea04bcb25012d0176592805c847f08fc4218b3a862b2cdc23b831384aa0b0217cc6370c722d2a17acb3b1072275c4ca42ed9072275c43342e79c6a38dc12bc257166d0aee70b80011c310ad6685866d1a190ac63cc879b0f3a1e7c10688ab115e2d2a0cac19516590abe0438082851f25ec4be820484e731fc640826d8b722cba134ccfd043e33fa132cd1b1a3a04de3468b2d026e1a4459e42639a162dcc68642619a52088c695425f8bda2cca0a1cceb19d2330c5b78cc48017002c66c8ce680170abc0a1829519560a4c64e828f191a0a0463e826304c20994134826d04be002c7eb8fd51819002e0058c1a84bf097c614426d84da30ca134c269188109961328c5084c30984630426384e631ba0a1c295052609ac1408289197e33046578ca91932326c6488c8918ee31a4158826704c631246258c451872050c61b42b198b2184c62a42af852a0a4c1358cd519ae330c66282ab197632a464d8c8718fe2d9c64042ab998a330c6568b6d195d0a7614e8c35043230da14ec26318710a5664f822119410a4e135828f191509ae149829504d6099c1318c5b18ba31546248c4b188a30e40a08c36852b0a246354293850231e2147c28f051209cc636428f850231ea144cc6300063192140cc71043631ca139c26104d6317a130c26504c2313a132c26904ca30fa134c26d04d230c2136c26d04e63f547e98c0a84e7002c60c426d84be309a135c26104ce3132130c26504c230f2132c26904ca30ba134c26904d63f4c7e88c0884d7002c60b426984be3092133c26104c630ea130c26504c230b2132c26504ce3f447e78c0684cf002c60a426584be308a131c2611856098c1328fcd1f96300a132c00b1821098e12f8c1e84c309841318fcf1f9a3012131c00b18250986610825f964a3072005cb21181d00260048baf001509760048bad0015096e0048bab001509660048ba9001508de0048b9f0015001e0048b85001500160028b5b000d088e0028b59000d08860028b57000d000e0028b55000d00060008b530005087e0008b510005086e0008b4f000508660008b4d000508365938b23168d08265928b21168908165918b271685080e5908b2516810806535800a83ff256400541fd92ae002a0fdc955001507e64a9800a83ef218c00341f590c2001a0f9c85f000d079642d800683c3216400341df90aa001a0ebc827000507464118002839f207400141cd8d52001a0ddc6a7000d06e6352800683431a8c00341938d42001a0c8c69d000d063e34d8006831b195c001418b8ca6000a0c3c651000506162ec80068303175c003417f8baa001a0b7c5a3000505b62d0800282cf167c00141638b3a000a0b0c593000d057e2c8800682bb163c00341518b1a001a0a7c58b000d05362c480068297161c00341498a96000a0a3c549000505162a380028287150c00141418a82000a09cc0070a7e001209ac0070a7a0012091c0070a76001208fc0070a6e001208ec0070a6a001208bc0030a660002087c0030a620002086c0030a5e0002085c0030a5a0002084c0030a560002083c0030a520002082c0090a4e002a081c52300110406290800881ff147400440e18a36002206fc5010011037624d800881b3125c00440d5892a0022067c491001103261ca8008818f0e4c00440c384d6001205ec267000902e61328004815f098c00240ad84c20012055c25f000902a612e8004814f096c00240a584b20012051c223000102861108000813f0864004409d829e001204dc14b000902560a3800481030514002407f8286001203ec10f000101ee083800080f30414000407781fe0002039c0ab000901c6053800480df028c002406d81420012035c09d000901a604d800480cf0204000406580fe0002031c07100090186037800480ab01b4002404180d60012019c069000900c60338004805f0194002402d80c60012015c061000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x196a10ec00704390b0e1618b3685430a8459a429f853e2cd214dc29b166917ee4ca8b3a8bf3265c59d45f78dba2caa2fac6e5165517ce36f8b2a8bdb266459d45e791362cd22f1c25d160d178644f8b3485970b2c59b42c185822cda2eeca99167d176e0048b0e8bb32a4459f45d78fa62cca2eac775165d174e4c78b3a8ba32a6c59f45cf952e2cfa2e4ca93167d12fe25f8b3e8b4f086c2d345bd8faa2cca2ddc7cf1665159e3e58b328777002429243678f36064a027cb3b149213fc232404d809e013459a856716550a261dd836719e633d40a1828906ce33cc674862f19d50a265948cd919ba332414485b9995a02d4657436799b20d9a299cedb0a663b722d9cb330f9a2f5c3e8417382e62caa2d8cb3f15a21d2c29c45ab967a13dc59e81330525111e59487df0b6e111a2d4cb2d024e068c0cf45a59ada1c3c6b745a3874a080a2d0ca570b3f28ac5f88a228adf15bc62b436786ce338226ac4d51f39167626a8f9a84e709cc64145518aa2324a2cdca4f1455166659c883d128223822cbc89d166912067bb8f790b2e121c59e4473890211cc5a445979eee29647bc45959d160b5c74645939b821e846e145919db6244476e458f966a0a64056829a8b1b1c6c0e2820d0b17001410445899bfa0d7c6fd45879b9e37046e18b828b0b249c5a545838b9a024c3c5457f86a22dac1ad45778ffe1f2a2b9c255082915c609984128adb2ce422e8b3906ca0c220cec19d1659153e5508a9f1695119e48689091695103e2e58466872711fc0ac845087131acc35d820487032c042b6435f900a2cca1a1c3890647172c30d42e58686244459c42c7858e2cda155c6cb0d9a081214ac40f16790a4e242851c84d708642a742698d8e1afc102426580fa028c1014263864e0c8c5a442619d160b94746400b84c615c4130826505023464134838106be002c1358293052a33e467d82ab072632bc6568ceb19d231fc64080b70be62ca21c9cc8719360e4c6578ceb0c1632421c9cca9192e329c65e8cd119b2338a1afc35f196e0e4c0a18ccc87030e4c0a1838119a233940058cfa8ae3156c6a142639aae35542b88d4504c6351a2b8c2811a2a0f441f483bd8ab63502140c3bd0ae20d9c67282810702334a2b8ccf706ce336467043678502333c66682ab0513099c659428184ce0d7c65c426786ce15c42b98281051215bc133457384e632122b8c551192915be59b856f18aa15f4629456f965a315402d8c528ad738240038e0a8ad3390c0028e448ac32cdc72882871ca5157e784838d1e15137e2af84df16763dbc5258f6c8abf2cd42af84df16763db45268f6e8abf2cac7b684691edd137e7b681671edd135626a8f9909fe3e5a26acb3b09be3e6426a8f9689bf137c59f455d9f7209747dd43919f8200247e1438186be32f41c88551052632621afc3810aba09cc1af455d8aa2325a139cc7f165e3204139808b1651156e69b8b330d9e34e22aac129034606722a8cc8f0b9a32422a6cb3f154a1ce454c454b927a24dc5a5454989aa29dc2634547800209dc11782248a8b1dec59744319ea210c47a94543965e2a9c3bb4541967626545f689968a7f237c59c42eb8ee62cba0e3c1c716910ba617582e9041114f604882088a773b6c76e8519125e2ce229ccb3f15222fd454c4537944a2f6451644d589aa13fc59d453589862cfa298cb3f159e25bc548452f862e02a418d451d84aa102a282c96712d2081227fcab9165d128e0258b2a892f107420f8208892722a4459820c88db238459c446593222cea1f8cf5113b63d4a162c92b126208320c5ca3910d228920b3c46514862cd201ec119092d00ee37e8b2c80732cec20f811907dd00de59d841f02320fc2014c255166d009e59e824d083a009620a8b77081d008e01380290046009410c8037007a010402a803b00722ca4595851d058a128c5958b35167e144c5208b2916661f942f286b708da1f343e784ff0332148459e8a59144e21a459b81670706062a162c039165600dc59482c516661f9429842c58a5e00e401d80550052008c2828b2b166a29045968b3709260b1459e848d12de13a45994505965a14bc02a80290046141226fcf971f32137c5548b388a67248448d820c8a632ccc35585e50ffe1f3a297c383166d14b65ba819a8a57126c548451d804a00a428e83508a5325cc4b882048a4f0b1459b45239ae636220c3c8e91671059e0b38187040913be1cd84ee83a32cd40e781d1113512ae56084aa8a432cb40cf8b77033114761c18b368a373e0412c8f828a333b6c1958edc8a2f3d447a989e513ce083228acead1d85143678a82371e2d140e7d1850283172cb459a8b29166e0d64162848d1292062a283c3ab0979141659b847f058913162628fac8a0713147d544e589ca2ce2280c9d513a62d2a27fc80516650e361c68b3689fb2b2455e8b4a89df134c2634241848213ba27ac79b0f2913be4208b3a89d31adc515448f89a6130209ec48f027913961828b8b060d13867a884211ea5137e7cb84db1f31137648e8b4a898b3e9c12d8fa889631d4c3a882048937230424d44ab959a2d2a252c74f0e9a0812251c6af16661f943ff85e50f9d062e5958a41093e21a4599818b0d6e28aa24fca270d6e2cca0c5cb2b16521f9423685ff031617a4102449b917e08120cfc19f1659064e3ca8be50f19) (ReplayFast.packedGroup 6 0x1fdc3ec861e8df3068c0d3845c8def056c2b346f58426187a377c203022a0ea40e486ed825a1812375c3b30762080a373c17116f605ca372c1a3034e0822371cb350476118c10c46e189a61322012c0251679136e27f84db16751b7e5958049034e05da36ecb3f154625942e446db8bde169a1bdc37b12822ce236cc28b051a080a36ac96b12da081211fc23f107e2cd2369cee71dd214647678eb11d751b4659986ab0fba175a16bc8a905ae2cd2367cb3d0836138c30140ed965203b45b280e68d8f2cf427b813108151b1604480e88d773cc47a346b99e623d0a1ffcf251e020ffa359cedf1de11abe1e08ed08d5b3adc76846a99d6e3b2a332ce911d490b9e1738e7a8cb3399473d456b9cca3a022b0c56b0ac1195e6e38dda8cab371c6f046538c8e36c2328cd9b1b61193e6cd8db68ab7156c6c4464d9a9635921cac3951abd16266a58d5e8ad30fd432c8ee087eb0f0432b8ecc87830f0432a8eb887830d743298ea686bb0d742c48e9286bb0b9c2b48e7c85cf0b9c1ae83c107ea38b2173c2e71ccd0d76325835d0ca237ca325c64b0c9e3772325c6490c9a3722324c6470c9636ca323c6470c923672323c55b0c8e362a2adc3e10ab635d21f0c39507c23582157c21b055d0e561df83951a99163638a81bd0b19157659986c10ffe17c43e5451b95ca214226fcb0312690e3e580872e80bf0e3c02f426784ce199214ec26719ba0a742ae8cf0877f099c1df851b19bd135626f84d48cbf137c32f456f8ade197a353cf4f1ebd1a967a68f5e8d473d3c7ae46a19e9a3d7234fcf2b1e791a767958f3a8d373be420146999db23bb234bced71dd91a5676c8eea8d273b5c77546919d5a3b12347ceaf1d851a367438e9c8d0f3a2474e46819d123a7a33dc3e71ce10aee6f382ba8cf337a415d46779b7e374a33acdbd1ba519ce6df8dd48ce336446d3466f9b2636a2005c00b1b01199e0058d7e8ccb33741df42678cca099c65a46659962332a1c8cfb107210fa67d7839087a33ec47da43bd9f5e3ed2140c2811ad10d561408d6680170a040058d6a85130d546a742818cca0ef41f483d105120a0468b466586aa354a330c3551aa10e467d98390898b3e9426244d59f2a135232fcf9309a916767c8859c8cb73e3c2ce44df9ed6137a2b7cf6909bd157e7b2856e8aa33d8c2a844039e0e100a200cf0508011436781850d0abe3c3a286c50d1e35196676486579d6a195675186539d1e162673c856985ce398a1f3ce3307cd0f8e71883e2879338bc1e445619c560f02173c3f50ac215a471482e71c7115a62b48e468ac3158472a42bb9bf20aea1dccdf707710d866fa83608ad737c41ae43f58ca20fd42b58def0b1237fa2b5c56b1c1919466ec864f9b8a19366d7864b9b3219266c386479ae2156e6ae83e1872a35221dfccef05390e562ae855b07c20efc6878ced0729156e2ad8d3a8abb336c28dccb1198d09ce6228272880b310c1394391880a0e442ae8fbe87230e447e34405880a146c2ae8fbc8a370e447e244df8a363dfc26f8f748a37146c7c4456f8ade3df426f8f728adf146c7c345518aa23dec26f8f708aa3146c7c244038806157c78944038a1a3c7a200c4010abe3c42200c50d1e390ffe1ff855f1e190ffe2868f1887cf0f9c1ff82e71c810ffe2b48e4e87cf158472e43e387c60f9c1738e3e87cf15a472643e38ac2396a1e4c3c907c60b9c71e43e38ad2392a1e4c5611cb10f061e083c905ce38ea1e4c5691c910f062b08e5685770aec1e085891c0d0f062b58e148773100c1dc85891c090ee62b58e1286c310041b085891c050d862b58e1086bb0ffc1ae85891c010d762b58e0e86ab0d541f382891a260f221aac55b1a7d0a7614e83e307820ee4688429d8ab634f2139c3610aa209cc1ae829d06aa15ba322c66f165d158e2b1804d165116164b686630e8617f21b7ceff06de3bf225ecb3f09d612f229dcedb1dba14ec2c24573967a13ac2b9448f9456121c59b4111843e0e7c08a8110882b123c59f402994ae2cf452e80290829020e10d8093010500f659d841f00790896000822f073a0892292c21b010e020a24fc513093d0bb600282ec8887087c221447b8e2a06f46758ce90c6a18bc2c680f316510e1e18d8b910639002623d8009070e1444292464380d601cc18c41538446107c09481a30232054a260c4c1167d190625e8b3e898f131c59f440b88162cf231cc779165d18de00388188c5b1c0c596430186022ce2315c0011051096612c8a748c53264c59d462793922cf212dc25b15d9188e00288668a3f271459e425d84ba147a074c0e9165117fe2ff8b288c3f1f44599461d8f9a2cca2efc2210bbd18664738b388c2f238c59c413b826e04ea04bc5cd012d185600082248c1f239459c460991462cd2303c8a116690fae1f58b3a8c0b087c08842ff85fe2ce2181c30316710c161828b3886130c2459c4397846e0e5a183c30716710a6610d808281c7038c59440ed81da2ca2072c0e51651039e0738b2881d703ac594421985322cd201ac2190069066e0cd8b2c852f0a5c59a43f387e62cea1f7c3ef16750fb61f68b3a881b103459e4603882a2cf2209c413167910462088b3c8c03088c0a9449d84b212720cbc197165905ee0bd8b2a82eb05d45954075800601d20b8c171165505de0bb8b2a82f305e459545fd843e))) (q (ReplayFast.packedGroup 6 0x191e15a80510c8e36da338c00b0ce119be005866e8d5f0ad43c780510d5d15be139856e89ab09cc26a465f84e6197a2afc2730abd1a7e202869e9147101434e48a186de1002201c36f1df6100a2f5c4051e4d17a62028f28848317a42f58204847f08fc1208b38913f17a42f5828e913b04c430240eb8fbe03aa44dcb330aba1ffc36182050bde159a020c173008205e244ccb3904760d9418045778aee2cca44bcb39040a2244418846c8f5f28c451b8b4a8f571ebc3d5820c912b095418b444f889e3d82075c7ff0d861f5a074c0eb16ba03a230bc61717d2183a448c8bb117a0812057c0af0411223659c845d09c9222e19783371691222659a82d5008e0a7a443c48f1456295c59e408b81162cba442c27704fa080a441cb3f0e962b4c2ec488186d20d5a43fcb3906d21392317cceb0c5e33a243ccb391d66146414e487792be1c6c2fc48759eb23d6c1f88f411e8921be7a8882b1ea50b4e02882b507c2148c2ad85a51ab50b4616882d3169121b659985bb0bae17c425848679cee2cdc74c8e9b10cb165473f8e5f1cd1218e1b4835890c310141b78f2f167639dc59b8e6b1cfe3a6c7558ebf1da63b9c77a84011e523cdc42e8f331e4e14347798ee31d9e3aec754885f9d2a3a5c2ca8e5f0cb121761398f4b10161a9c32f855f10b7131442cc65b0a0621523c6c78d17ba1e2a42bc0b10db1099e3fd874904cd214e1ad877704fe1d0a3dfc9db085a2cf23dec36d06a51eee1c183168ccf28e451645638fba2cba005c2b50cce158c6ac848110a6002a2b1c355001512063ed8d44880b3c843948f22856b342c2028d0b1a1a120415a8b2e8903046c595440596761914686427389022cda028c05104e6158c20240519656014413987ef165215942024051966a101402882728f1f1eec59c878f0f7e2cd21b7ceff1dfa023c1b787bd1669023e0478b2890ab3edc1c8485385120a02428c06b00d203a2427c5a51a8d211e23b840a90872a34541851e907f2ce42da89310a7d0a4e1498b3c905f2cfc27584ee905b39dc73f482b93ee27d41064489891211e4513470983461c22414c7e701fa0822413cad112de2a72412c48908f228b2411c83308c9208612a8383063d207e310814d0c351c8659d8b35041a1c8441c81f70c111dae59f8ad30b9d014e56984f9063d00d62df876a8047008c0298034903b11e4228481b9436176240cca4b02ce2cea2cbc23106ed07962cb81e50bcd0dde128861484672cec119822d08ca28e459a408f811e25241bb8b34811f251459c4043808600d2042c08f010918c631986311695205e1418815870615fa409c137033520465688682901f172c3cb42db85b60822046c08d010920367a586a70efa202e7ac8f5b09c23cfc7a241b79ada06dc6b74805967a04a420f8494900316946ad85888ffb136412e429d9d763b3c77142678b8a1e2a0a1c26702860a723f7c405009a09ca3f5ce950c8739a473f403381d20394321803304111fa6074803301c91f9e59c8089065213923edcd6d035635ba19dcedb06763b723eacb2b04121b9402286c08fa713dc12a8317173a0c823e8cb3d052a2e3c20947cf9e663d123e6c5cd0f151f2e27c84eb0b9d18b66cb8d9e83732cb433f862d03721e523e4c97b0f890b1676d82c51db9063e3c8818f0f151f1e5208a248303061c0c0846c8f8b20c431544e3967a138c20d82948f870a1413f82028e2b35b438a8d6e8f832cf47a084e10d423d247ac877c8f7f38941208e268823125c20847bd9dfa0dec77f47bb9c4a08fc713477b88361dea3dcc83d13351ede56985cb081e063c3c847b58b9a0c5a3d6c7990f5915162a28b3c8d071e6c34147b3811616dc07240f399d633a407980f9041115161298024834306842a247b1836a12723d6c79f16951ea675f87a79da63b9a042c08505311e8e7738ef48f1f389411e8e268f130164385478786d20d4a0afc5f302be17d23c1c60104111e0679b877f9e923d62172c2e504111df62b7855f098a196c1de850307d11dee20c8b488ef31e74106477786ae2e5c1a947759b3e36d23b9c5af0b4d1dae3ce87908b871e742e187908ec311940d085ec8aa7154c135475f8cfe1e6c3c9475d839a06443c9475b907a05862f381610c111d6659d8a3912ba1d323abc45507251d5659c883d156e11b23a9c5c70b4d1d3e34585cb15b61e2a26dcabb09b62ce20bfc5d502fe15123a6cb3b0e361c823a1c0b10166080a11ec23f047a2ce239bcb3508ae012c10c4731816202cc37546838d061e4a0c9c40b062e04dc2e681928e5f28cc516471389a61c4a360cb2b02ea2dc40bd40fd967208e4192830881f703f407d8b488d6b1b0435e82048d631ad435882048e5b0e7c1ce82028e5325fc59f83b5876a25d459e472782aa1812392c29b17120a7a391c22308b913d634184f48e432cec2f685f9107219a410641f38bf207cc232471f8fba1adc3eb471d8b7e1e7427dc79517a61e420d9c4f109f617620d6c1ad0366117238dc9d713b2083238ccaa50b9109b61368b288e2f0d7c30f452d965a14b40cc471389b617222d1c3a30b451c4659e8ad08e1f2ce437c86e501121392386c22d0c291c2e01f80b302ae00d2277c4ef167d1c2608c81788e0f1f8c3ef8b2901621092382cb3f09e21904381c1cb0392080a380c2310c291bfe1af85668dfb) (q (ReplayFast.packedGroup 6 0x84c6f542818d3e0a044c78d6285030a046bd498f9ada35bc6ad8b7f1ab123467a888d11ea5121e2438b36931b144c3c3498b967619ac41e85d38ba62fe423246358c6a18ec10644a189b612842ee49899666261e36188fe930b259459d40a98b96207a052c0a501520c1a4c1c0c301720c1a204cb2904061d0c2044247848e18524c0c08901c601cc18347c196561f743e0445f967a13b422f497f967618a45f585f88e831d0459749798bde17c41024977835206945a4497592ca12c454e496d967a0a4c242825512d72e84206495b9d7e3d647698f491dce249447649598706254a4abcd470c9a2cac6bb8d790fb635642c4495384e2254a134cb2d04d200ea4aac5e50fad24567718ee50b223b1c35444dd922a13724a9c36506b506d6448862a835f06bc0da845c91631fec2b343b5967a13ac1da82928cef2ab412d46738cee19cc6e08dc31b722e0c6d548a396762a9423248a1965e2a940bf4841849e0e0c18b4723967e17245f285d08bd317bc2f8828e89ff3a2c746859511622cd217ac74d16761c6c27f8bcd156e17ec17a8841041a1c8c1844403880617a21e4c40311450d861b083c886ab0d546bd469f850235f22f4c5e90d3d0f9e2f48f3887c70f8c3c783e71ce51fc61f18e6e8fdb0f8c736448d9dee2282243c487167a295c2468b2c890f121c59b42138fda2cbc3f8821316511fb659587ed165d248628289208c57043c315487790ee2cea075c5e501d5165e13f8596924f24fc4934319916e0c623f1c7df0fc50efe59987ff077d1c263848b2a9293295c59e8b3704aa121c2054947870609c41ac4945873a165a3e4c8690f91250e1c18b36846708c411946fd8dfa2cca36dc73d0b5e1b6a2b8cb3d09da15c2219c433167509be1d8826e84f309e41d6880c91a310dc46846178c2e2ce22a3c39d04a6151a392c72516691936330864c8d8b1b14594493b907a28e42f3493995a6173a49ac73f0b9124be30a8202924f16dc493492d95462cfa493c83d156e23aa3d1c7a31e6d249677a88a09243081413486850e6a24723b5cb3f116e2a9c39c876a923722dc48d491d8cc617f22f1cab50bc5246e1478319954e1ce418c42eb874e0ea41014287965e0a1c2ea425f85d62cea05ac0b504be2ca248cc5050a6d22ae45588a292170b7c4858b488afb0f842ad85230fb6356202dc05b0afa2cb22f5cee30a1b17ac779850c8a8314042a0491393da3d4a488c7fb0fad1d1e3a48747040906ee0dd820c921b007c00e80f30c5e2ca243acb3b1e5a3ccc7a586a70ade131442a85030cb621d42af47a38bd23b4c3d188a092173a2c1718e8c8c57141441a862a85bf3a3474582df166d0b8e1718b368d671acc1ff46ab96661aac482c7f90bad216679a8f4b10ba1a9c796856f0d7613147ad855f10b12406595817b16c205e247fcb330ace2f142eb44db89b62cba095cb3d083e04ac3e8477b8d7e295c4b98a2a81d303a459442eb8cd628ec232428797ba0baa07bc287166d03c63bd80f101ee125a47cc0bd041123de6d585931b6a372a3c0c5e90f0115562aa8b2c8f572cec55285ec8cdb102c055841284df08b413783768b0f37442c38dab1b69149e59b82c7171a149a0e1cdc10f56370a0dfc1bf03862d2208dc11b0cda2caa468c421086a2cf410489e511a123d602b820891e73b9c478cf591dea3d2445088ed8bd23cda474c7e1148e178a473cb3d08f2102a472cb3d08f2104a215c42b13b62cf2471cb3904720c0a322cb3b0c8a174a470c74b06332b4c54e423f86362e3418c423d847a08fc59a430396720c245b2830291bb042c08388dd166509b63fd878a8117022c13648df9056000c10448dd8fba1ac430e48db8e7e2a9c54e48d98e962b4454e48d780060cd410448d5809605ca469c12f08152346001820c919f212c315484d954a2a72411c84b109a102a390ca390e411b5659d82050daa208a465c8cb16651c460978710813f027c13148cd92be2b3c54e48c592be23122d9c5b30c3e0d7c0cf48cb8ff21b423f1cb290fba1f8c595804501cd2326595811b02ed231e3ee87e302e9046e08d864516752316567849b1539230e3618b2c838b0da43bb41618c1205840fa820c80df039403780e6837b35b46b781bd038a082204ac173012a05d214ac1370d160a52406c2530e191fbe06182088f832cac3358a3b0be51df6049852480b7016c59b469d9e821a842b784c51e923d642af865b0a06215234dccd90285013e59d8833009d16e659681290346066a202c223041910064318b99110109ce20082731019100659d82731e961a9c43a877c877f17942de4289856a2ca42dc8d590512358c59687ef198a35dc6bc8d6d1ade162423d83be86df09cc1b784051d0a1a0428a86930d361a743e08f371e52100477a8ee71da63afc755882d1d3522ce15a8d5b165a2cac6a387db0512358c6bb48af84e61df2455c36f0d350ffe202836f07fd154613985508a1b0dbc2864661856a19822b0c78f0ac10f263c783c887c71e3c1f1467b8f1e19ea1aac2b506a922a615a828885030ad414043c180a21e3c15a83c11d950b9e02882b50f1e0b9a329c2b500a2194a324c2b500a219221fac0510f1e0ad41fa435d80a20ad43c7835d1d490e5602882b50729192e15a80510c95156e15a80510ab50f8615a805107c1050e15a80510285) (ReplayFast.packedGroup 6 0x17602d805c9577093c30a4ab992ba199a55ac06d080d2ac63f58a7285430a845b0829e955f11a4516464b8c9615823bfc6a111da1dfc4574aab886a10dc104482b9ea220ac7a947699d7a3b3c48a87691dc52aa612282029537083c0ba4a998d12247254bc95d152d29fe41e8a3914fd19f654c8b3a8cbb197433e89e49433072450c4a99956e1d624cacaa713292a5e55188d8952b1f745974a9392f22a2a548c2050b8f171c36d4a8b8ffe15dc5ef85ba951320f451c8ab708c90b9e173835d0cca2a1e2ca8e5e950b25bc56788da94ff19a44cd4a7d8cb2199253dc831119d243e487861694f32cd41b68218926b2cfc553893494eb37043d08dc28d572ccc3a586aa940b3ac45024a1796661adc39f861c8a3f2cf4568851e909f1a142fe453f907a14fa3aacd590eaa2cb23f5ce77166e2cd473085950fd51afe35f868513711d561ca884e8bcf16dc3aa45658aca24fc41e85e693fb01cc10449e3867608244a8cedb066a3b72427c523109e0ffa42fce77166e39ac73f885e8bb725442ed48d79db63b7419d88d70589277e59d811f024619a443b49b585ce199242cc9df13c62d2a28fcb3d0a3e081242ac5570bfd1e3e35980510ed31464758469f967a3cfc7a289b48cb7196c281469b89ee06bc59e468f93fa1a6a2becea10ed21a3a2b4c76910a913463b484d087ff285c4fe857c856b1da442c40519d4227f450b869f07fe1e3c02882b50ad23bc215dcea10ed20aea43ac76910e91a763b4869c84e71da4139485d8ed221721b7cea10ed20dba430c7691d422182169ca1713fa0b4a457c769115d199675086648d233a8434845159d4214521e0cea113fa285c34f83c085cf27f450b82e68ca727f450b86528c9327f450b864887eb3a8450b89fd0d3e0fd21cac9fd0729192e4fe8a170c95156e4fe8a170ab50f864fe83e0828727f40a14523942e148a323ca1713fa191a338ca170ce1002e50b800b1b2236a2357cea1142e27f434f86ae898b1da426245038ed2140a539cea11d5129c650b8d8e94df285c6c64a6d9d423aaa3aac93f0ea9147e29486890a3d29ae59f84c7170212fa134cb2d0ffe15ec13447798f361de242dc1150c090a5614a803a8e6f2cd41b6873686bb285c75089fd1cee0d7232fc7690cbe216a415c42b044220aa322c11b0c522fec3224a699b9a365c3284a6794761adc5124a6388d205d246aca39166a11a451d88d51655297e215840c933b13dc4ce4a5d8cc6228a2a9c5750aa5296632a836094a72cac0258a36949b25bc2d84a4b88d22892523cb3f154a24d2521c129082d28fe5c98296946f2cac08a8a3588c605ca517ca3912ca289238fc7fb0e661c7a47cc07300c623e21c5c38b077528a61ee83df0601287e04e809b02f5049609281130c09287659a8463052d270e275874b167d1da63b48b3d1f3e2b7c7d047699f3e13e47d0466f942e363c33745879b76161a223c13709f2270c3e841af967e25bc2ee41ad835a06bc13141a18d6a1ffc3eb4185839a06820aec769088e17fc0ae81848d931b240ad8b2c943304543764a179b061d046c24a15967e134c25f4a13967e13c44f642d79d160b5c74649ed967e27b4320406180c208222eccee30bb1283e4768f48941b1b0c2d04a0b8cae1582504cb3b0476134c1f94a058d521aca18ec31d16d20c7a185c45d06150d5e1ac8b9906ad27fe34d89fd995a02d465747418e822cca261c4f1098527ee3f68e8293f321a4435820493ef080c4fac093062d27c659d8a390bd927b65d1853493d71cec39e8204920f172c48349e994ae257451448d3967a1bac12a88d293cb1b2c2fe474f900e1d3a202c33512561012303c04d0096181a235cb3b041208e423549e180c603b24eec3611b96377a14ac06d0529274608a88848bb314347994295892e0a522e8c5d10bb1273e08a83ea92b70c040388308877304c408843618d3e0d8215dc69f0ce636ec15d8dcf0cf6378c34683b90a2a1fb43498e8311563a643508eab12b622ba2b0c69f0ac1273634f83b88cf31a7c33c49cb8d3e0aea173c69f05cd0d7634f835c8e8b2ce4553846c8ba32f842e84405880a0822234c81908d22cd22d3c08b0b4e1d145974245848a1852268cf3f167a0f9c7a482730d4e3ccc4578f2f07e23d62266c4cd09a225da040cb3d04aa15cc040840a81db2ca402280ec93931a142c249c792fe07cc0e6820c938b04cc20b48e78d1204dc34288e7165901b618f806d062d1e0627584f90bb91a3e7348e85137e1a04755868f1d7e1a4c76988ab1dce1a844928781115d26fe7428866937717943ef87d6937325a448e48559d763b5434c88ab0d4215bc26288550a06196c2af8f591e9223b449288df9dce1b4c3dfc5911d8d18b66e785870b2618b2215c42b0f7e08222fac7bf11bd06ee0af81bb0be90ff679f83fd1e8126d67aa8f5707e23cbc35c48d19ea23d4c4f388d085b73a2c746826105b5046e08d8b2e91bf10ac46f4847967a211c23b89b18102180a4d6c477082d26a604d83f2933f084c2ea4847908e2cf24cecb3d0266239a3fac7d90fea175a4ccce8b09263a324cbc6890bf9265639c882688bf117c59e4439890e10e45154993826e1a143448b2d167a12142054991890a2cda22fc48508bd248e26d84d30bb911a60b38469167628ec5954619906e248c30c469f9bda)))) (q (q (ReplayFast.packedGroup 6 0x121c7b080f717e221a47778b371cee09542428383104201b45968d59124e11cc36180eb0ffe226c4438e5f163215dc662868f05121dec0c6897d0cf6218c2c48a6f1e8200ec7c68eb10a46367c2bc860d0c9e161c66c8ceb1bc619244e68dcd0fda377c74183610d02219c734851514da39fc3828a7310be3a542b082d70386195a2abc1b316662d6c2438a390aae28b44b3896911362cb42428b368b3b094c10145579472121c434886b166e12145828b2d021a226a236ca390d961b344fc8b168483121c3948b37090a230c2cf415d96b62ccc0d98b2f165216dc3ef893f02ba2cbc0d98b3316b6167459d8b51165224fc3ef85b709d6155c3a0873f0e76105426084db08da20c44f5824110a9155e0d98b33165e2ca43ef85e50c3e1ffc5968485166d057659f8935154e1cfc3e5889f0baa18e42ff815d0aae20dc14785ad166d2d962f287fb161516765948b2f1322167459f84eb10422cda5afc27110292d6e5af8b5b16562cd459d846306da012c14b8b3696b72cbc0d98b3316522d6c59b4b618bca2a2a4e8c9d10dbd2d7e0d98b3516662cbc5958b5f00962cdc59a836d090a0a5c59684690d86123c4b4896715252d7e59781b316662ca459b8b5b890a2cb436185e515152d663fc88fe96ab2cfc147893496a31ca41cd893495f3164c6e54ac1965a356c3ed835c956b0d941ac4931804e1f52239cd6d1ade06f40e0832d066611ca493cb3b08c60db4025827100721e1620382a28087080c44280428a871e142a147eb84aa2ad22f3c407054116762f38b9b124d11ee291847b1add0a9e6758ce9054e03ca281c4d50aa213142ce83d10a060e42382cb3b1e5e138456046ef823617e21f9c37d16910fb659d83f316e20fb236dc5b51262185a21bc7c310290dc6155830a84bb1184267837104220972134c971165a1a2c5ab82690a510c2e399843483672cbc59981b3167a1ccc4b98971061610d64bc88b086172d5c15541b396662cbc3998b2f16662cf43f58b5516560c2c0d98a0d165a121c2cf86cb086a2ae459d8b370d9224d45b1870504361b6c21b85cd0e162104377470587061b2415587c50002095c4fa84370e161bba21bc2850e0a1f0a21ac9f916ad0c2e3f5848716662cbc6ca8b55167a283449a859f0d96375c6d58b511f1a22cc5378d9f11ee377c1b08b591572351c454828114e2368c2c38de3139a1fc42c9866f0ce6272c1f18f610ff61c7473b8e830d02219c53686911dde0c2c2b086570ca21a3c591430b90ce29b47978b3b1e7e2cf442f8a7315f22b047588f511ea6145c1b484d3086e10d4001830b011208225acc9f916af171436d4b5596662d542f28b2896ab2ccc5978b290ff62c2a3e2c6cb055627e43e24b538a52167a5a8caa711b12d3e38e868304192d365538b3e968f2b7c56889ec968b173418d422384460b6a23dcd4708f62caa4f3c9e70ac12d0651c89e894331b045098ab716750016002863494271b040bd811b08c91c161758a188c5f37046e187a08b17330c5948d471656336431783fe84cb055450c420b967e284c38281cb04c9081e6e08dc30386082c103858a957f3d2442e86a71e663cbc1f88abe8fd71fac59b4a97924a23b442e47eb966a2d04594836d1656012c59e8487052e11a42318b3b12ba28ac7308d4711520a043378a711b2a368c3398b410d1e255c5378d9f0b0e19e433d8dd71bc627343f68b350b2a1a1c5958b2906da39dc7418e9914da1a44599804b052e118c59785930d862c8c3278dcb1bbe0d843f58a731dde2a5a5a1c76d0ede183a54dc1a515352d065998b2f0fbe1ccc2f287fb0c3d2cc61758a1493cf2bd432b45d98ad23aec3698f511ea63b3c492843713ce23b446b85d910b92a6639a8a98964f398459a8b371cee165453e4b25965a356c3ed86489647351c5958b2d1ab61f6c57e4b21807e2ca2475ce7f15fd16b649f85ad08da23ac5cd8820963f1fec58d4b1d81ee205459b4b1b816a159a58cc0b50acd264624389650b3e1b0c4c84b178a0a28b251acb2b009628d258ac263063d06fe1b18171808a06fc0b84b1381ea03c223dc52307fe11ec6b643f987f60fe420f8ac8962311a45164b0f9bc62732586cf5108563d4a585c7330fbe187a3a3c7470ff623fa584c3e710e92c1e59a804b14f126464c88b2c960b0aac2828a2a960735dc5374297852e0862580ca2717f6288a2c6c58d1add2bfe74a8a728f7b09c43de42a7844618d214bc2a7052d0be617c871a95fb16242914afb81ee205257ccf2f10ce29b475f8ec71da61a644558f3f167a217c4308a731db63b7419d8ac112622342555caab1ea52bde3a588fe8eff24943bf4aed8a46368254bcb3d1ec22cec5768a971f192bd6291865095e7117429e48ad9d163a3427f88ad16952bc62348a2695df143477184059db63b7419d840495db3cfc59e8b3b1e5a0fc45604a4d949a2cfa575c59d0a051016498840495d3194450540d59d2a29cc75d40cf819e03540bc4ae790be29ca572c4fd15392b8e41e89f095c32cdc12482cf059129a66d08a6895bb2ccc4c3c7f9130d29a66d588f71b6a29a2560cec71d822b022f5cecf0bd514f618f831b049214f256bcddf06c12b2e2918da11b692b2618f806d0fdd2b0e127831695833b4c34c86d31156249435088ed1e922afe7ac8abd8abe197a150c2a11669) (q (ReplayFast.packedGroup 6 0x2b5c47bcd9f11ed23ae59b8e770b2a23aa49fc27f06ed21666d58858921f1f842eb447b8b7e1e521e8ccd908f50e461e883908b6b1fe4399861a83032adc0c04397816e0e5a0c0c5b5121d05860c08161030d249e52289d30bd922ce3f88e8284833a6412042238446266230dc67f0f3622ca0fcc1f90c3516de5e08794850f16dc3ef828691a7193c57c4737906a233a1f4cb3504f61cda1dec3bd07d1230e27889f491671e545e0875e913f23dc56b463599d618d467444bf974a12fa064c0c916910efe3ef83be9127050c2c4488f9d321da207dcceb01f633a2443c7331375217e275864090b32cbc6ca859315d11ae679a8f451eb6157c26a83d107222bac2a88f551eae138479686b890ab397c40e483b9daa3b9a416c82d15fd20de56c85da838335b40e08d6e903b15ac16b8e770cb1203e39989868faf196416b458d8b1a35b23e9cf510bea3d4a3e4c26f084a080a3d4c3e710ea3d242708f590d4e2af21a8c38306a11e16009800f11a519e65948981167106d60858117036919764b9873b0cb9186659c89370c310f8e33c83e28eff272c1f1467b8cf219ea262c9cb0cf50f4626283d0877b13141de469194da1a423bdca6d1d811da65368ebe86ab0d545384281850229c23a3cde513991d166bc8a6e89f313e459e8ade8e0b2cc459f4435886a2cca185c30b16651bbe3a38b328db72a4c59943ef87de2cca35fcb6116651a3e5858b328d172a2c5994687933a2cf2261c4c3167d19be19484f70706024412a83208c57042c31546578732056422a881c8cab2d9459942658752099212ec50904b919164b18a988c731cd435f46158c8a2cea2cbc229048910e62348438873b0e742cb4495892a2cf22ffc8bb0f910d2e12b834a868f016c1a345d58ed221e22d7c8ed10e90ee61dc86ef113916b608d899684172054142820a86df14a41b7457d8d860fba2bdc68904d9158655b89f90aaf198c1e5452380960db43c2400599d633a400280f28a07046c1e5420b84fe082a277c3690eed138e3fd861e899721647a9426d8b9609b2239cadb0d12203a121c2430c2911163fd881e882b055c0aa820287fb2aac7a843fb9bae2b5a1fcc7330fad0fbe3fc87330acd0f4e6e58a5883cf111438d81e704190f2e59d8a39107a11921c3cee70efd0dbe4fc8a7b04090d861758a6a8663148c327429591da3ccc7a48f451eb23d54144c55f0a0509ae2348463087209a64ae8b3a83cf212441d862283672b6c2e588070d161e32019c1b30066121459b4033966600cc0f3424194da1ea449241e7965a2cfc597893512fa25ec39f889a837311b4580403396662cbc0198732834326dc4d9878c806706cc0198485166d05c659583cb07a605760bc8b5d02ed00e64598a6e806700e40ae803316b606cc5998241090e2cb40b881a10b3e25ec4be889a834313ac32081cb039210dc59b4171965e06cc5998b5b02ba155c019803903722ef42d785b5165a1ffc58e8b2b090e05c4513859f163625ec54085e9051e06843af86f50af609ac2a9876511260134447820d0f221ecc4a185cd06d20e1c495818682e3351c45482810cde29c46ca8da30ce62cac59781b316662d6c0ae8557006600e40dc85b7051229bc6cf85870cf223dc6f289cd07c635643478589177a2cdc59d84eb09de3ac412086411f1a164c6d58b2d0ffe097458e84e11e5e3b1c2438f6104aa0e0c4108171062e01b476e8065124e11cc72f85230fda194432a83611cd23bbc21b857d06de04541fe826916220fba0dccb2d04822cbc24381b90b3e17a454541b9837213ac32081cb039210dc59b41bf87061f4a0dccb2d0ffe2c742758b2f16ae06e4513859f16360a3c2f4857b04d6224c4478745128622020dccb2d0ffe2cec59784c709de136c30b8171166d06364ab8a6e82e32cb412a838310420c5c36d892b0b9a06e410680030af20a5201cc1b316661b0c5968485166d00ce2ab81b316662d6c0ae8d95165e05c404585af0b6e0cc40198485166d00ce243818d0386084c2cf8dd70a12040459687ff0aba15dc58c8529051e3bbc59b868f1a8e35642c4895714de367c2438a271e8215841208b2b08d200e459d84eb04aa0e0c0f38317098207bc26587d1083a0f4c1fc81bf00650cc60d98b330d862cb42428b3682e32cbc6ca81b316662d6c0ae8557048213ac595817109b62a9c1f684c107fa0fec19886c3165a121459b43318662121459b43319a8e375c347895714de367c0c68509165a35642bb85891dde079e275856103ce250c18b41c38bae2f1c30e417183862cbc6ca81b316662d6c0ae8557031a375c2848101090e1fec3478171166606cc3618b2d090a2cda0b8c5d70b3e159c10985f11dde14a40b88485166d05c67a08b33090e2d6c2cf85e9144e11a46ca895714de367c59d81b302ba09042758b2f1a8e35642c48561166e2cac12a838310420c5c0f381ef082a13043e884e30c2e0f4c1fc833102e11586243859f0bd23e341208b2b144e11a401c8d4711520a043378a711b4619cc4e585871bc627341f1859309d63d846d588f71bbe0d843f88b3704aa0e0c410806d124e11cc16d8e5f0a461a1c7348651137e195c53685610d221c142b58afe85af3a5c53941c38366043c086889b165a121459b418d9a8e22a4140866f14e2368c3398dd71396142412084eb1656) (ReplayFast.packedGroup 6 0x2cb403587dd165d02be7b0844d089e1e1a035cb3916661d2c58f843f1ec20da45958159008205740b981a3007e10d410f897d00d602ac10186d9075a091c10486c5011201cc18240ab96720da404384a501d20c1403980ae80d7087c1b484db124612842ee8b3b165e0eac4c684a90cc61b640558087055e082403580e8887f3d8421f843d0f0d147e59b8b33118222fc155874b0f6e2ca458f8f61116e2ce41b4838306ad129659c8369010e0c02123c229048d071646088bf038a042459982ab0e9610d20e2cb3d12de2fdc24d86891ec222fc460851f142212942fe88b716722ccc0e28513035e29b43b78b2e838b2ccc59b81c50dde2ca20e2cb1f038927d64fa8b328ebb14b40ce80570eb9289e12b840c832b067401781948b7716ec5ef856683ef07dc51346f18de22dec0cb49cf86520c12129ca3b14722cac0258b34844b094c11249b192ca299a170c2e103192286597873f165e19ac3ee88a0935319ac55285f8862b2cdc1c18314930b1eb439984fa8f8f1adc3e349559daa1a6445586a10ade0e4432d855f123f3d647a488ed124a245e28c8ee691eb28e429b48e79ab22cb45958d450b4a2bf2472c9b10815232648b891f1695092e59e824b0411229659e8255108d089e1138246909f3b1c36989251e822cf479788ed1e922cec35384e10529191e3238ad6909b1a8414a48018e7e2132055c5fd026e213c4cb88e7165a02ac47247fd96720ca403483048fe7273c59d47e5810e03a23c6cb3d0346069c372824d11911cd61af86f48d3f2ccc3ec87f30c3d189e107821c8b63066c09b852d08ff1fec3c64289965a056423f8b64830b3cfc79a8f450d3e3d6c144417f82fe0614106437993522cfa158c3790ff907de5fe8a2483bf077c0fb862680e32c2c45282b080d301c4034831a8a0701cc035831a89971cd442742e18cc22cb46ad8d631001059e6cf8dbb0c5902760b38a4102f1015659d82e1167a015412a8b3680ab2cec1708b3d013a04a445b874b12ca2fd43c08055117622f4155850316760b8459e88b70e9625945fa8781117622f41558055166e0e0c41082cd0995140e59b8383059a0a4447a82c0899702f416542e18e9622ec45e82ab086a1914597409d967625945fa874b0f0202741708255166d0b862068417096e16c2148c383050f0954036409d916e1d2c59d896517ea1e0445d88bd05561fec58c8055166e0e0c12a806d059a0d6416082cb00ae2b24215809d05ba2cd4148836d050e255459442878ff62cec4b288bb117a0aac5fa874b14da0a1c1098b350a0605e216ecae316750b3607b8271145e2cd2143cb2b14da23fc1098b29009605d202ac055166d030e5648497130a1e0202ac8bb117a0aac3a5805512fa10d202ac7e517ea144c4e68b3d116e09541c18449089a14445cc850b087a1d2c265878100a601b4012884701be2b240618057050e0b3459482e100aa0b744a08b4891932b24012428796561b941048057059a015446482868c8f27fc3308d63160636843238af9165d250654d8b2a8d0f2cf412983ad0d0d1ede35a8b588cbf3d6430bc55f0cbd132e2898538893b1fec3db43a58116021c30b43a39656069c0228a1282c325041b4816086e7132c7a8415d82ba2caa0dec72907360f2a0dbc2e10939023e1b9808e83631ccc38f86f7165502566b68d6f037a2cac2d28b2d036e06c2030c6c1012a01821a9c44b074a0e8c224874306d20d4a5b2c1a700ae14b2396cb3d0e5a00923fec4610ff916fe56885bf0f2d2b7e2a78ade8f533d043d48b3c96c327e431582048fcb0a0c3f2498b93162cea5adc44115152c2e3d688a7056126a6276846e8fcb1f9459f8b2f0fba26a450b424b892e092c30149a98fca2cfc59787dd0bde2f1c4d488bb0d6221b24d4c5e9126925861c1805715911f963f28b2f0e650dbe214836e87d726a41f547e58d6e258459487e516151bc61af86f087f31fec1fc4b5392be2cf202cc059040525563fd874b12a92cc61b68743128d2c5e28a869292c3144c40a475d824e08220e6c1cd0b6e1d721c5c21707151cde4b087368c7b33ac31e8ce88eb71d6c59a498b956e2cec524898a96232cfc39f8aa714dd2c2e2f2861c92ab1f944aa4939967e1d2c49c41b183620822580ca550a9513ce3a18358801313cc10b800895d30824203805705992b7e12d8b4a952310a454845bd8e661fec2de46f1826e1bc40ca4abd8fba175a400c80109022c0a040cb3d09d60202555c7f30bad244e4898f50953321a44bc45af9d7a3cb42ea8ecf0a1a3ba449283c90b5d0be64e989d505f10e2e273838a95271f744f5861c9003193458188010e890c8e3fd8322919f11644674785967a13ac3c24a8b967a04a420f87d0852b3b1c2ea86d30a1a123414a4a7392ca2382538c73f0fba29b2469cd951b3e234c5974a6f8b9e2ffc2e44a6d8c3a2f1c2eb4287850e2cba3a3cdcb0e8d29ae4358a5985562d4a522c2490fa909a6234846304d228b22bdcadb0af509063f688ed1d0609024fac5e50d1d272e45e88bb0556272a1b1c36306fa0d5a4e6cb3f0e962b440d749cb951a167a4ddc019136f005c00d87d493673a64348478f9416164c59743c187821e3a4cecb2f0ca6164c505490b8d8223244cf4007915a001c485498784fe2aea4c0c065062d25ce16d82211331255e1b689469287))) (q (q (ReplayFast.packedGroup 6 0x8d61678234843311a412982188bf727e42a445ed8bda2f342fd46e98cd61ba2322c6cb0c89176e56a880314aa176a2d1c5a3167d28865a58aad0e9923264648edc94370e0c57943ab966e09c41d544a189f21282508c6c314ae288a4f7c4d308a51d4e4608752939f25f4147849b0ea526a626d84d30b911b8e79f895489af2cd41ba804b0dc50bfe59c84d7068a0bfa078cb2d034e03c24d0c74b04d9267e1188986931b2ae459a4971847a08ec2f647a9924a143420187a88a4f121c29347218e422cea4a5cb3909a620a2497cb390112273a122c66b0489128e59482130fba128c07249299b2a193c48fc9ff1645197e7a486a30cbd08d611a829e9223255475d822315fd242e59686f9033d142e24b842b13e10ac628582b091ef117419045f385d6080c1178aba88a713ac229450789d6141a274cb35166e20f4552866b12ca266c1e5838916661f7449a8a17016a13a4599838912ca200449a848713422cf42108b510ae513a627485130be50e261c48b32892b04bc24a43898fba1cfc45d88bd071220da470c971131902ee05d80b70601067e596819d16c6067a457cb330d6e1fec450c733157922665998741152a20da42bcb3f0a1e131a3d8c74b12211c4e4b78a57145503765978d9511ed032606e80c88b4725942d1425b956e1e7c49489ef04b50716299800303891c4609482088db32ce41b4888c8d63126c470466d89f22b4c32045a3954a1722146c04508110a2e146828b0b461b6201ec03d0471168e09785a28c1304dc4dc45f385060d422d1c2030b46216a0bec1a3023205f2288c77d0405136626d84a70bb912fe79f89a71e8111f6364848717b20b32238cb3b0cd628ec0f9444b967e134c1cd837887772cf4276839b025506ee450866b037626a21cbcebb1daa1a6445586a1123e22ba1c2cebb12a90df628c8ee286c72cfc4b2854c86af2cfc25f853486a72cec1cd82399676082424b8238861b04dc099878a85c72c7451740c5817e0314180424596561ac42f94179851e1f1a053c4f713ed008e17186b70d862cb459586c908aa05b459c830d06d21f9c01186b71656115450d86c90d862cb426d84d309ae2e2c26c8b2f167e1cfc49185c909f2029c27c86b71656115436486c3165a144423e83850afe0d5c1dd828b089602d41af87430dea1c4438487d515a219b2053c35317160da43f38b2b08aa02c405985a3048a0da459581a30df2069444680c1167221fc04384d91716135c1b487e716561f540bc81a912ee0fcc1b1837d014e0e5a122c15d022a046436c8743048a08221a9c36312ee057408d8119111a08240458087133e05e2186c36910510bbe278853c85c7008c59c416d965604640d1815c80470da435b8b2b08aa280c51086c90d862cb40d389bb02ba0d4c08a80230d6e2cac36484550d862cb40d3815d022a2cbc0228a1b09b6134c59f873f0e26242c0b682ab00021d0c2008383166d008e30480230a2211f41c2845110ae0d5a011c115041e084422a826308e20b8c04382ef01821b642008023061a24ba304c36910fe0c2404380c104621b64011820285c704541b4889906022cd411e823107ae1d0c3d882e300c618242f08bb301d105e6595845502f205d41e18115007e1b645544315967e224449a417382e60c521d6c9ff07590b4e16983ff1655233e09a81230c690d561aa8d6d050222a46a38d4516fa35ba395cb2d165606ac395475d96522ce41b4894a86732ca4026833882c30db40b040ab81562ca2323c75d165906c63fd81b08ab7156c323410f821e233a271c0b509c526de55b8a7e81d71cfc07549a993522cea166cb651659073614182cc832306440e649a394e22cca1dfc3bf166509a622b8268924f249c59d485f90be2cfa487c90f166506060c08b388d731ae40c248878ff6221a2bec57d1665203e4078b32931b22d453d4975916e2a1249fc48714c122761d981c91139172659f85dd17ee17222ddc5bb16650ac610882b08b6f16dc3c94789850a1e2241bca6d16652026404883691730ec449f45c79172171a0e2c1c51db50fce1f98b148a57042c08b8b3f159e14aa47fc01b002e025247dc021003a0252473cb330e7e1f7c53648b1967a06f42b847f5809611aa3dbcb2d05720adc12486e503351d5e4b78b3b145e2ae455186cd05ba26844d181b512e91cbe527872e8eab084c3ef87e88ddf2a9459746e788ba0c72362c54f15c9158e3fa8b328a93259447a451f941a2cf2018c2cb00620b02254c965148d11ae3738b2a889f13e42a4444d95262cca21fc48714550eb63aa88e68757101c1d0cb3705922d8c165430f94de2cfa183c663165d05a6077816885cb0e843ab423984720fb2123c23d0601071676e833b05c9066639f8aa50bb905ce1418b3682d72ccc155874b016a22c2078c057033103be0788b1301de125a0b4c0ed0d8a125a01bc8fb006d02be57b8b32806f2ccc01b8b290e9622fc46082ab0ff623fa01bc1c50a3e230445f88b717ee2ccc155874b006e29b2035c16b02d2039201bcb33055600dc3ef8b2e806f084c59c8b330e962c7c057843f1ec20da41ab8b2d00d605cc04380890ac62cbc5958435043e25f436c8787131a11242ee854d09b62cec01b89b708d505ce10980e502362ccc3a5843512fa0c3c18284e5060e136c59d823d04a61192035c2131666) (ReplayFast.packedGroup 6 0x3342f28b2901be0da459c808f15c62cdc2c585ef0be20c1c05a8957166a05e4595878908b213c41c18bc7096e0d242df80ad097205e41b48b39011e11640418b2f0116035c06d873f154e225c3658a2508d211ac2d640ad840600044c3824f12f20aac52c886d047a0e845128a2f090e084c0568469167600c45978aa712ea197418e806d107e082424981190c0e11aa066c81504fe1c0c066821f04ca22443ab40cd8f86024c0468083165e035c06680db11b625d445d83170a5e0aac15c82a50dca2894517807508d22cec36b820881bf02d42f28b29166e255c72f8cd902861984140800b0bde17c422c8a9305c23694339858b060e2cd40bc8dd7098a2c8c6d08587161e1fb4068872f09e23d841c18eef178e2b443bb835909722cbc469873f15ae39a44df86910b7e1f0c5438093011a2ce475888db12ea1da445d89cb1d8e0c5c18d82ab10da29547698255054a28bc4878e770fb21a6479f8e8b16763cbc73f853b11562bfc7738ebb124a3b3c4768ee31e9214343538f3310163d142af84d507222bac2a88f551ea210c41fe837301be1f8c11b80f503e116fe25b84b90bca2ca459b858b0bde17c418380b512ae2cd40bc8b2b15c6087c0aa82650dda25e42cdcb3b023620cc3778a390ba5162e2898816860f2bcc18389e9165d0c1e59b85e5165202d41c180f70bde0d641b68b3513f21b2c3a885f108b2265c18385ef166e179459480f7102a144c1c180b506b20db459a89f90ea21b2c2f88459132e1a244318eb11cbe33640a186610502002c54982e11b4a19cc6eb84c5164636842c38b0f0c6614546a38ae30f1221a452c8a5517e2166c5e3886d043e39dc7b08b39119213c47778cc515a22cec7978b2f1b2a234c487865d12361f643b18ad71d8e14ec2df87970b1639a434989990b9a182c3b48e7f11562bfc0e9831719d63b4c0468255164a234479f878f10992bce59589e9165d213653e884c95cb26944cd4ae38bde17c422c85e5165202d45968b3715270e0c549881506b2144c1b68a0d16692b563b18792958704dc42d4abd822a0572471c8e316712aee46d8b2e91c70c944714a9b8d5a245236bc11908d51a06109811b0dae1a02543c38310c61df43e14a5d8a262c42222c979088927a635b89a293af356c1aa800b0072369433989ff164636842c38b0f07c61a343488e991d061fc44698ad68a7f2adc29f493b847a20f41f4440187061002087c1170936043a490cec710f11476275851c86fb3acc59c86ad06f91f9659487430fc9241e39987fb0e390f4659a815d07a205da16bc2d71cee1962464c8c91652195459748c9897203dc40a4867890a0c4a3facb3d04a2117a38cca2501ee0c4a1a0cadb120d09664e98258867b0d0419e897688a309ec28984508d031fd4595448d816a159a18fc45d0412123418f465f81ee0d622c5ce770b1512ee394874109761c62319ce77166e03443468a870fd9162e3f8858a8bbf03dc13888f51669162e74188668b1323b432f4313966e0e0c189456592762cd225ecb2d1ab2169455644b582ce2c3a1ffc6330bbd0fee3ee87df16422caa1e8c565165100be0478776805700ac0178174875b0eb4328425384a613c457943cd84a62cb2121c243165508ae59f83b109790626564860281bb297459d40d391923b6a068c6811cee3a0a008cb2f19b2050c0c68a9b16662c8c00886c30ffe1d042b34011966e33640a18d47031a2a6c5918b2b00222ccc2c584b5198a0f442c48d5907fe33a405a85ef0be21e241fd800112422cec0c480d101a603744c3418984fe0e0c1ac40dd921a2cac11580f30dca0464360846b03120f346eb860101ba2b5a25ac7ff13e90ede6ca816686a317bc29441d39586080a06ec1d301b90a164ff858883e314242878b4881430f341eb815c80fb13e40f840118022063466c814280232a6c0508011096a01f414283b706a22cda142c0a1050a2cda1dbc7430b15028e59d883913ae17b2050c0a116562aec4ff818d15360fec5998b23076e028c1d883a7167a2cec36189e9168211a4583858a95772aec4ff818d0b162a6a55dc4b5163902860508cd9028606341fd8a9b096a01f4006858b086e2cda1fdc3fb0e060372556cd6316052aa66eb8b0e8bdb17b459d4a9b91a6375c56b4a959672098c18140b996722cf4104845d049a0c2405c8024876b28940fb83b494db2cdc00f802114d912361248b3686a7007c010801b1676134c1a9438b8a1e0e2a14acec71d663aec76a8917079221e424688ed0d460a52549c28304e22cd43dac96f1419174e2e98b3a81db098c22e820f01ea03b2030c0e700de01823b9cb330e7e1ffc05a834d1632157435e86b5152222443da87728e73134c59f8b2f0e7225bc4d44a8596661fec30f4785967a12143c24a7f9b72373a53dc031159129c609280f2843328e410c42cf85060b3a537c2ab13f228ba536c3830755298602d80f704aa0e0c24282c0949713e45a74a47911211724e1cb3b15460b72283c9c30f0111c62838b3e83772cec5978aa5165628ec23887dd037528fe59d895d0e36083441c89f08e1b093c386498d89f213c42ee4253824e068c0cf421984a611a410c8b34848701240d3817483e304dc0f8826c831f1fec2e5818e843328fc10c42298452090a401c4db077110ee394843b14950b3e07b82711319)) (q (ReplayFast.packedGroup 6 0x1d60d3805700e923861ec8d9702cd1976734865c91a708141558996916f1f9c011827d0fa922d6599873f077d228e769869911552286735856a912f29f414a489582961782443ca9b06f908d611a8b3481531fec054464d8c9a2bd4486858c88af11e44e2445188ae1142436cec70ba90a1e275828690b3266459a8595166d0b6e16d8b368fe31fc4348484d894e15fa25ec63f097a351a023c36d008d20762b5881d0d4e3aec3dc46719ab219c23dccf4112aa1ee2405c6a70fe339dc73f42c7858e2e5c16146b99e921ae23f7c26306391fb60db8a7c8d7b1af44e447459356297a045c0f704e2022a31fc63f16061d144c782848fcb2ccc361868a8f9b121c29647c78426231c2348a188f733ac459c8f410ad11ec659789dd0b2502964c180a508190cf619e86e48a6b136c55285348f571ccc4654725967208ec26984a4808f011c392478f891a10023c5cb0309021bba3bfc3e7157e21d23bdc38300360924373454f870609c455a44fd8a9e13f42ee477395ea120432647698c0a2cba3abc1a70346286a199ca490f710cb6372832d066625da3a8c4eb112909165958a4904891cf67968eb31672223c53e869506fa22ac76a89170a1a24945844559850a2bd2122c55904891cde3fc878a8e432ccc035874b0acd1c7650483eb0fdd1c666da874687fb0ff459e46f18d86159a377c14316061d144c788928ce310c46b18745097a351c449425f96762cac3e0825f0ab2141222cc67108b112d632786510ce60f6425a4295852a2ce2129c25316591b5e3908b3481db03b459446a79d361da234dce9b0ef51a4674d86908d133a643bd40d18fe20342332c7f11d0919863f680d08cbb1fb4742435586aa368a32cc3551b49002e1aa800a85030a046d1465185023692327c28100150b4e169864e8c9b0b4c328464985a6368231fc9ff0c9918b64ff86608287050c32645bf949216fa247c48f0e310a2e0ac828a86272ddc59b8313025e1f0a00ac0150fc917ce4508b3284eb09d42f942a589e20a92057c6c3015d14fe29f8b388a3b147459e45df8506177a1c5c48b0715128e3ef84a28333066459f4607956623a2254c4a9167d04460aa8110821f043c599460593d22cca2e8c5d1167d0f5e43488e085c322d439b418d93fe0f5c170818d0ffe1b4439943d793fe19841408da51bae0f5c3bf8b0f1b2a059a2e9c73d0e7627e22dfc66b0e3620f455b899a86e71b0c35f424596561f7412243119bae356c1aa8dab062227fc3bf82e106e510be01c8d5b06aa10bc4ff8b228b5b17a43d8459b9ab60d5401c83d71bae1dfc587891f085d160e59b82710625149659989e91a8e22a41408dd713fe06341eb8da50efe2c3c6ca816688b319cc22c44b5961e1dfa22cc4b50efd0dce1b98b0e8863050c330442f9b4a36842c343fd826625b21eccdab0b2629fa1ebc00b1b4a19ca0bec46302f90dce6d28db90c590c6e3fd89f4862336ac00586750ce6164c6cb8da2860f0e743a142e9931a13dc5a942a589f21a6a13ec213106d05e613e817884ef2cbc59988bb117a0aac45b8277167a13ac59b838304aa0c5c2e68a83060e087c17484b70a26221c59482a50b56230c59687c30ee6255c59a89cb090e00a401888e515910c1e59988bb117a0aac18542e9843e2cf4275838304aa0c5c2e688e71652205421b81cd01262cec1cd82a5932611fa13bc8bd151e2ccc45d82ab00d6159c3fd4111825e044211bc665133a19620dbc6490f1d06b6675863f19d105e61b4827700961022087c7dd142d03d61748a1c819b2cb41af81370de102be3fc80ae815b09c455a408f93f21f1a045c7c7166901ae56880b519b217942f885ef178e050c59484591dde1984140800b15c62cdc5498d5b05c23694339858b12ae2cd472f808b1b561d2c6dc862d0cf6023c25c84a70a1e14246eb8b0f0fda0344056808500d622bc597406b96562c8c5348ad71cd226fc348806b0e96045c365868910da265c3c98763165d01ae4bc89f9165e033459c8eb3094a14641b4823d021e149404387690d2a0c142e6817916522ce41b48305094a08f408d806b01be04645b883d7015603d4076417986221e443d08d9510b220742c1813702f22ce40d68327165212940098b2b002a0da43f285930e3a351c6d58f6107063314468823716562ca424384750b3e28b407686c9036d08de11b8b390fb6054c3008f3f07b210bc79780fb06ba0a5211bc0ab11f2015c1614179967606e451c89a50f5502b6045874b016a17945948b3712ae2cd42f785f108b22f1c56880ad13f221a4365868910da265c3c98763165d02b604785090a1e12bc25b84b901161d2c05a85e516522cdc4ab8b350b160e0c57185ef0be211645e38ad102f22cac3c480ad12f20004101823711222aea11bc15516722cbc11b8137054a06b45958155165201dc090815d08ba03b4234800308b6028c5a742a593422d143c5423790b6166c30241b788d205b207ac475036d037e59d8a391145033644888da815b087c2bd86890f9a074a047c5e516522cdc2f785f1016a13bc59c845915a2023c2f28b29166e17bc2f880b508b213bc59c808b0e962f1c56888bb11220aac34489970f262cbc3b185d6811f236c597408b816a17945948b3712ae2cd42c5838315c617bc2f8845915a213c4183817916561e2406f83691672) (ReplayFast.packedGroup 6 0xdf2027c085167a091459b8b2915f6257451c804f028e2892027c085167a09140278b29166e205457d80fd059e293c52a86fb147220f4138817f07060d1c2c08381020e082c2748b2b067209942b2837b10a5041e4ae8a39120e1ccc3fd8b470b7e2d3c19c825b03ca00bc2a587d905e503f659b82cf149e295437d8a39107a09c40bf8ab712ba262c33e82dd0246275407e8147144903f651c883d02fe0d1c2c08381071e0ce43958565127a152c31887d90f4a1fdc31b40dd8aea0dba027c085048a2cdc51c8b291672013c001814f029607cc59584ef0f120da405880cd09a60bac1d38829086e1054090885a819b3acc08e811f10b22cf459b8b29167213bc6eb8cc50c5a053c51c814b03e6351c31f8651029a33ac66c83e105aa161c5878e771ade15e46ad855b1166223c327867307c618cc4d9857501623bbc5958f6107e23cfc02d8f2d01ba3cb4759811d023e216473b8cd90ab622cc4478eef1ec20fc40668f8d072e2b9c6ca81b681bb205428c8959086e0b3c34a8e5f02aa121c7348a4d1cfe36ac57f8d950b2626d414a40cd92ba28e408b404f9672021459e8b3712ba28e4594804f1672021459e8b3712ba28e4594805b09de1e241b480b101ba2ca459c8085167a091459b84ef01620da43c4895d00b6041c07e870504ca0bac39f8aa50f86080c4298a0d119a000438088c114de0af4155866313ca033458d40fd810a2cf41228a3905b205240a381f681bb205421b82cf02aa121c37d8a4d01ba1ccc27184d305d603f43f3885b04261f7409087d4809f2cac35b84ef016a02cc087828b01ba130c26d804e85e71ccc27142d9810a2cf4122895d1472045c0428b3d048a2ce459b8b290f1213bc058810712ba28e402d8815070610dc278838b09860b3c0aa812d0a6a121c37d874d0336088426686e50f6e0b6208bc73f154a231408681170cc6279458289a512fd0b6616c82c2820f257451c80dd0e6619143828517020e08aa145cb39142a134c38283c7094909165948817166d08ae39986451189037648387330ff6292a027cb2b0f820374335804f028227aa0f9c7dd0d6e1ba20dacaed0c920e546a38d5b0fba1aaa0bfc1511129037659587dd149219ac2fb897f03e605fa042c08501ba0e6c0da885f0377259418c41b581ba0e6c399808516522ce450a83690cda259440088c1117e0aac58f8777166d05862a5856481bb2ca404280dd10be1ca42758535036a0f2c3318a39107a1d84398847114c228940a3842902c21ddc59b41b59652021406e885f16720ecc1158b2914be2cda06ec73315a6259418c88011672230445f82ab163e13bc59b40859652016c53080dd09d627b44b28a39104a27bc59c827708a60f541cd89950c06104c12b8137036a146c3e2848f0b0a06ec1cd845307aa13ac2a28413025e1d0c47c89ef16720f941ee89ed0cae05641ab828b09d202141e841bb848a081206ec2f312ca06ec41e89c30e7e13ac29a8993135628e406e827714c22b343ad805b02e51d6e5178549145a051c2288b5716c1146e5ab8b3887a31b941e84451840207841a5c93f0696146c53241bb85e606ec59c82f312ca298451c88250e7e13ac594805b08a202d458f80b10afa056c59b831315262082228cb39165213bc59b41bb92ca2cac35b81ba86af056422842f390be2ca4398875b1472217c3948a6108e228b41ab84eb0a6a1ca45948731107e13ac1798821166d20fe51c883d090e2984275805b0b061b5c59b475b96722ca42778b368daf1d8401788210eb620fc36b486790ce2cda530ca61166d2a6e41c899a952f0b3437346f380b604dc379819a95271be40cd433186621ec2547c15509de02c421b4a4b96761d340518a4b0a69293627887570a591e2e75d840314990b5e16b8eba8d07358c3c5453395b61a0a28bca6f021623121c3cf3f167a14cc28b8386942f056c2dd4123823e048c3a647a38e7e2cfa347c7fb0bca1a3a39dc9ff0f450b56324848115d9011e59a827105aa011a38ec73b0d96175a1f5c5930e8d0b96141851305c90cf6058827486132ce41b2833c80932cec59c84d308c608ec1b28309142e09c41f584070e3a01241514a7f9dde0aea1c9c283072529a657f869a848f17b426d824694bf1d0c2774361967e134c1b04a59947214145124a4d8bd61dfa50bc23b09a6256a504c8b310c927fe734880a867b2ce411d84d30612256c19e49f595da0cc22fbc14f029617da4f4c15b106d231655288c486df171c1b7498d80020aaa46fce771cd62b9c3f88e7f0d363b4c34c88df13190ff659e84f707f915b659c85a9143612842b649cb932a29324cfc36910a5022e141808a874f0e9c4cf499584ee26524e4c4eb0736131a4e2c605167d202e332880a937f2cfc4488b1091e71a8447949a1917a2c423f9cd9515e90e5e59c8eb3072d0ea61d487f283332cfc4af819886132ce411d84d30611258e4b1891c93333e340358f8a932f09c459b48199032115429b46d18ffe1b446a3863e828710c40a18d631a8e356c3ff86d0932714e413b8a9c90cb223c43286a6931f1a8476988f391e6185a4c6c8ab124a1622443c23b05451ab67978b3b110e1ab42868ee91e662a5a4c1c5911d8e3b3a48fcdd7165a2cac3ed803915da24a43d8430f80d60c3a48dcb2b08aa05b247ccb3d0736009a474c6cb1449))))) (q (q (q (ReplayFast.packedGroup 6 0x2cda060cb2b08c605b43ea8a350786009a021cb291656118c0b68b390476151c1b4830111c620a425282430dbe030408a804282c32cac59a846302da2ce411d84d706d220a425289d0827304e41fe8b36827305c47778aa7167a1384662862d1a8e18fc3288b2b0fb63d04594805b0e7e3d847638dab07b22c7c0b0827711763e2c09c89e9039206c46eb843519d617a425a8b0f19b2264c247864908d2227c13980d1166a397c5308a2f0b3e39a479786fb0cca356c4ce88de8273058413b8f8b02e21cfc5948b1f0b2633143168d470c7e19441ec8dab165609f47778b3d09c2193c33987db1ec23b1c4dd81f1166a397c5308a2f0cf604e479789e304b618342f48ceb19b2167c32486fb1b6a356c1f586530cc20f4c73486650fe21a4c455869d11da24947738ed300ce3654325425b82e21fec2dd41f19652255c59b416182e21cfc58f87fb198a18b46a3863f0ca20f646d58b2b1dde1f6c59e805b1d8e096c4f481c90362375c48787d919d617a425a8b0f19b2236c2478649159a227c06881f1166a397c5308a2f0b3e28cc7348f2f0df614ec33287f11ab61a4c4ce88ab10aa019c7698d9502c1096e59e8b510e7e2a9c3e5802702e22ca413e825b0faa0a4459b41f19652255c59b417196560af436686cb112217bc5aa80b50bd22cf439f8aa70f962d44013815b1652016c17a87c504ae009420f841b08322cdc1c18291104212143c682c30faa0d1c0638171041e07c426442f596522cd44ab8b3685c7027441242bd967a1cfc55386cd0d9622443e58b51004e2cac0ad8b290ff62d5c37a82ab1376090c59a85ff04ae009424b8291166d090e2a3806196562ca41b6804b08c6294c3a1806080672cac0d382cd048600cc234823d143109ce1098b2b0d020db402585fd0f66150a09ccb3d02da11a421d84891009007e010801f05b5047608e811f10b104d609a813910b1098600b801905b5097e2438aae84b72a2c59b41f3967a0e6c040894a83cf030436041619a8e2cac7b08dab0b26272c560884e828f013c59f814702c205643028b2a82c3013c59f814716520584595815b05c62ca459a8b5f166d07263068611142d06061e383c50949058659f89b1166e03dc40a415f8e7e22ec45e8891055624720a3c04f028e2cac3028b3e828f013c59f8aa502be2cdc594804f028d057e4e68b3c828f09542428383167e2a9402d84a912ca0d8c0a0850700a60a4416082c3039a177c05e81470d961b94448819b167204bc4cf41519bae227a0a2cb3d07321f9c4984141967e1cfc2d140dd967e2b440cc40679cbe21542b5869a809f2cdc0278b2900ce072c0e4843680cf2cdc594806716561adc3e0814114761f74335815f009e016c17984ef16722adc0a2883d01ba2cf41a38485037a171c282825f066610842b9414596522cac3ee82f30f7a2cd206ec95d120e16fa033c04f16522cdc03381cb039210da066cb3912ee13343728089068a0c1203dcb2706f9019e59b8b29102e3bbc3fd8145120e060472f8b35198a18b43278dab0b2619d43228b370fb6013c3a08b291ec239dc06e8b391d6613bc05a8dd705e6336426287dd1a8e004431f8e6906ae199473f880b0cc21a44033874f0b9614cc6ad84fb10b20af40f987651b2a2bd475d8a0b1daa245c53e8699124a0df4201850d07ce01ec3a9851680f73e34268882f10e9019e0278b29166e037459c84ef05e61f74008862d0b26351c31f83570302397c73486650c9e36ac33a8dd7098a198459a81451cee39fc3488eb31016019c1b48f611dde241c51c895d00b63b1c40a8a8f0a32054421b8ed3059e1a5457f807b1dce121c37d819b124a068c0d386f9080605cc4a582f50966208406640dd8ff605144838181166a1914027874104c2176c06e85c715b6172c1b7853303ce27e45a7825b09f60504453879902c109860a289951f1a060459a883d1cee3d8459b8b291dde241c51c8e5f0c5a193c6d585930cea25743ed804f1d8e205457d82cf1bae05fc37d84c50b7e1c6c33e8d5b007236546a38011136e0a141ab8af511660b1442c8661141626cc5738a7d0d261a244368ed30a1a3b9c492840307ce1344139882f140a3cd20a8cb391d1a098411181510fce0bd20f9cae715fe07cc486822282e73e3459c89210a1a0f9c0b984d083e7194c6eb8a0a83032ca459b8271102905ce417887481eb012c0b6823b01e905160278b29167a2cdc3c48145039607ca0a2c04f166e2ca40a28b3909de019c14a4145809e2cdc594814500ce0a520a2c05b167a05cc02d804f068e2ca459b84ef06721d043fd85c703022cd451c8b3d00b616ec0a28505091d0d5e32883b71551060659a883d1472051c36582ab0a0a10a44fc862b030205fc422820d032306444db4347966e2cf4275886707061e1412a89810f850ce659e8b37090a016c2c142d9905621bc0d386f304b10b567a88f53122621bc4f98630857b224c1ca8d4719d61f743068a84852b1e1421b40e38dea038a145caa5093629ca12cc79d08f502e649780b8848b2ca40bc870b101a080a0f9c6eb0fea1c0a027cb29009e2cd459b827110290796000816a829f293c5188258829b2bb432483951a8e232c6ad414b8dd61cc43be414991f6001208bc23d1529043e3a18510820f1d0c04640fd966a012c1ba823b09ae2e4c50e408594fa) (q (ReplayFast.packedGroup 6 0x1f540b6817d08d201344838b3906d21f9c468896f15a21cfc49187fb10220e0c7b086cb018228a405f835881833cbc1e486a101822ce41b488e30e1e2b443c4838312de2cd450683a7028e28b424385270336124c09081570bc103067c580c10c2d05f658f886282f32cec79683f11472028c6eb8635113e3bbc7348cd91cfe267457f889682df2ce41b48b2b0fce05e4109827d0d96032c0b08127034605bc54c85b282f32ce41b487e707062cac4dd8161004205b42d4809f08b6118410a821704c6218c05f887e81972d74108820f07062ce4166848b08ea098c43f831d01960ab403a417596722cac4b7873f02ea03dc1c18b3906d22cac3f3816f0ef605843ea82cd041e08442458475056e1fba0bacb3b154a0ba416787570f9905be5958127034605b412f819a82c31dec1044157840608f4252414795f627e446484b704ce2b0c27941158e7e00fc3fd881115a2241c59b83831652054459c836912de010c59a8a0d1656016c07b814702a22ce428c8ec71d6618b43278d470c7e194433980431cbe2cac3ed803f12de2cd45068d5b050a2bb42c3867b1b5636d41f586610a2a1a4c56887fb0b26241c59b8b2906d2016c39f8f610fce248c46888e30e1e045437a81710c263cfc24285b0822b2ce41b48b2b1246238c38787e701ee2cd402d87d5022a027c0b6804d08d228b4243819b0de604843e184a5047a05fc2f081df169d051e59d8aa5028e28bc51c82cf01ba200451f84d9090e12bc001817f125e20cc18f82ab034605bc2d84151807e272a080c1d503a503d60d281a9070609740a840438c5a351c31f8651165600fc594805b0e7e3b1c29280f5042609f44f48dd71b2a1b0c6cf816712522c3c3d880d102022ce475985190a2a1a4c59b8e77008622cc79f88651da63b9c09c8b3b1e5a0fc41e486a1019e01ac542413984e22ce41b68b2b08c61f9c0b6823b0a45040601f89ca81eb2ca4595804b06da00fc4b7805b0202265c3858157167203d40aa813908122cdc1c1824f0582121c135859f052d03d60ab8b39007e25bc08080f516522cac025805b0e7e058459d8aa505d22cdc3ab817508d210e4389852c82af00fc4e54101807e03d45948b2b00960db44b7805b0e7e056c36181571672058459d8aa5028e0ba459b838304e21d5c296890102ea121c0808475023611a4070826908ca08f443d829f11120ab42b682151629058659c8b291656012c1b68a37137605f451a809f02f220a438583c30b2e10220abc03f139505461c582ef11160cb207acb290e7e03d410984e312ae2cda07ac9cb16721cfc07a89cb167225bc39f8ad1120e2ca4595804b06da016c0ad8b37070609c4570809f16762a940a380dd09b212dc55a892f0e1a1b943a1890102ea044c08d84690412000c43b40f5963e153c59b409f96561c3c360403f807e1adc4d1403f967a016c01f8b3b12ca054401f8b3b12ca1cfc59e8aa50f022cac7a0805b0d96056c361809f16723acc28c80f502ae2cf402d804282af2cd4530899102ae14b43ab8b3682af2cd451c8ec70c5a351c31f865116561f6c6ad828515da161c6eb8b0f0b36247c06885150d26084c39f8f611b56164c3fd8a8502e225e416c883302fd05462478a3900862cd209ccb2906da08b420440f5813e2ce459586c302b600fc59d89650e7e2cf45528781028e016c07a8b3d00b6010a07acb35132216e459b886707060954148834f063e278416140cf9ec23e2c30b80c19dde23c204fc03f16761b34365896511221cfc5528993167a016c5668b57013e010c59a409f8d862cec59e82dd14c2199c22887c480872cdc2428582807f00fc1fe8b36807f2ca409c8b3906d23acc59e84e1198a18b46a3863f0ca22cac3ed873f1ec236ac1ec803f0ff6164c3168d470c7e19441ec8dab165204e459c83690a323acc59e84e10c9e19cc59587db1e82016c39f8f611d8e056c36186cd1ab60a145768db507d60f8c0678a61013e2cac366815b0ff604e459c8b3d1652016c39f804301821ca42f4828f0dea086c5298244813f397c33085150d2605c40f889650bd20a3c79785c5013e169c6ca8a8d1dde2bd47c588ab07a61cec34e40cf8c5a351c31f865107b2193c33986c31ab60a1459587db1b562bb46da83eb07c6056c594813916720da43f385191d663d847638b351cc203f423181510cc239a44ff8e7501ea145473f8ed31d1a1a4c57f86d310f205842698f8b1dde1ea201fc27d163e00fc0ab8155039206c46eb8ceb0bd212d45878eef19b2192444f80d10a2a033c59a8e5f14c228bc2cf8e691e5e121c37d86651ab6267440e8f8b166e0e9c14681f2807f2ca413e805b007e25f44bd8434819f2ca42a3804b084a105201fcb3906d21f9c59e89bb092e2cac247846902da1f5441486d9049a1284043872d004a00fc1e1846a813f26ec59c83691656223427281a3023205b42dc81530a42033c2308483013d07c659e81151cbe2ce428c8eb316561f6c7b08ec709a63e2c6ca8eef15ea0f4c73489ff1da63b9c3d4887910aa375c50541719cbe33146a38d5b050a2cac5948ec70dea375c48f8d950c1a3bbc73489ff15ea33ac66c8ed314160d7477388550baa1aa4492850d0d66100c1f386a10d71045659589bb0fce238c41486e502320b8c2dc40c196720da43f3873f0942030410984e312ae) (ReplayFast.packedGroup 6 0x25bc5948b3701fa28346ad828515da36d43a3864f0cea0f8c6eb889f01a21454349815b0272397c4ff8ed31dce3bbc49284031cd21b2c39f8ad106d21f9c48388d10ff6204442c892311c61c3c1c1806b074e1a7c54286f50faa027c08c804d1cee027473f8aff10f214341f386a3007e03dc0a3403f9dde00644e58b390a323b1c7598d47198a18fc59587db12de28346ad828515da227c454865107b2164c6d58db50e8e397c4ff8ed31dce249439f87fb1022241c42c8e691cfe2bfc43c850d07ce1f840358ad1007e3d843978a2d14aa336402880cf0b8a0aac0e781d10bc207ec038875d0f2625344d284df15be07d459c832b126501463f0873f0ff62044483885915a2164c6d588d910021b143b38f2f035a36543c98f3300a227047a5818482af3e2c06e8f2f11da2174799850d10f221545058d9515e905462b387211332037473b8f2f116622ac6ca89e710c1040e79f8588819f26140fc862481932cf4595804b0756287c05cc1290819006659b8e77167a09542428f411a8e22a4662863f0ca20f645948b2b0fb636ac39f8f611d8e375c25a8b0f0c66054459c8eb30a32145434980c916763cb455289650f020a44410832500322cdc59e825502a22ce41c180c91676259439f8aa50f02208419282911e5a1fec59483691bae12147b0878519b2214c0be84a7096e356c47280b90bbe00c200ccf8b06c612a477788ab19b203c459a8e5f147227ec081801902522c3420687450d42142c2fc81cf1072198c44d82a7019e356c773899d0ab63b4c735806682072ce459e873f154a1e0441083250522146476388a9198a18fc6eb84b50ca20f6458786331d661454349838304aa2ca46d582db041203cc4478031036a3b4c2ef889f1dce356c3d4899d15ce21e2078c7fb07062cf412a848516561cfc0258957075602d409481b10dea287c20640c98ff62ca40a88b3906d22cac59b8789167a121439f839d0fce05bc39f8b370ff62ca45958151167203f41b487e701922cf411182db006a04a427c896c81932cf412a816b02ae3e2c27085191d8e351c454863f1bae12d432883d9161e18cc75985150d2639dc7b0815f16722ca41b487e7165603f459e839d0f120e0c12a84850e7e2a941b18a390f02014c32f8537144a25b419283271102056c094812f04121f54101805701e2083c1088181002a0b0c08180c90c05057e7978eef12ae22ac72f82410d39054659b8b290e7e2a9c08a814913262b340a88b37167a0954553811502920e0c39f8781062e17347778cd900da1fec6a388a9198a18fc6eb84b50ca20f6458786331cee2ca459587db0b2636ac7b08ec712da04dc094836711ae001416d83ab036a0f8459a8e5f113e27ec73489b31cfe1a4c57f86891da63b9c492840302e22a9c39f8b3d0f0225b409b8a3902be2cf44b6812907060954036848516560e6c0bf824b0f1a25841e783db008a123c0ad817682bf24d445d815f021229ba0b8c84f14fa282c6ca8af482a32cec0d48115029205c43c28115126a05444ab41a9966a0b741e586630bf627e453786670bfe08040f0834a834b0aac21a417f967a0e6c2b9417d9dde2ce428c8ec71d66351c4548cc50c7e19441ec8b0f096a2cac3ed828515da227c06885150d2622ac59e8255090a3d045948dab0f0a214c25b88e5032603cc3ce899d0fa639ac350880b1da63b9c49288ed1e923d642af84d507222bac2a88f551e8a3ccc286887910aa05e61378b3082e3255c0f28b3082df1ca42f48149100a06c437a821b0faa080c20e849482d71fec59e848516561cfc05a830703621bd41cf812f137610420abcb3d073a2ca43c4838304aa12143c2839b04ba13ac0408573060e080c410831708320194076850f13dd054645d816a829325f44bd8370824336d4324814915d9045645e8b568183298c509405b9cd623aa021c7d9155500fe39f803f0ff61f7c2f2861e807f00fc35b89a2807f00fc4b7862d0c9e2ca402d873f1ec23b1c5958d470fb618fc328867300862cd472f8a0d1ab60a1457685870cf6054459c8eb30a320da459b8e77070603040ad815513d207246eb859f19d62c3c243866113f6145434981150242375c5958b29166e2ce428c8eb3198a351c6ad82850fb63b1c13f81cd0f863bbc3a18f2f0efa365448f88ab03963e2c4308cd9036d0486160824f09e5045639f87fb15a206c43908613139a1d9c3c840c1966e2ca40a88b390a323acc662862d0c9e351c31f86510ce6010c72f8b2b0fb600fc4b78b35141a356c1428aed0b0e19ec02d873f1ec23b1c060817510ce3cfc0b78b3b1e5a2a941f88a3913be028c31a8eef19b2375c587855b0cc239a44ff85151da61a4c77388ab124a1a844768f491eb2157c26a839115d615447aa8f451e66143443c88551b2a06da060ce7702a22ce428c8eb3198a18b43278d470c7e194433980431cbe2cac3ed803f12de2cd45068d5b050a2bb42c3867b00b61cfc7b08ec71b56241c3fd8db510220fac42c866113f614544478693022a219c79f817900b604544338f3f02a22ce428c8ec7007e241c39f87fb102221647598e770086397c6a3863f12de2cd45068d5b050a2cac3ed862d0ca22bb42c38dab1b6a0fac4fd888f1da63b9c32786730cf6198428a869315a2164c59b838316520da47b087e7124623444718171013e))) (q (q (ReplayFast.packedGroup 6 0x367a035c63b161a1014479401980321da4595403381220ca411f401980321952015c383090a095454b401981d62cdc00c873f165200ac13e803312de0e0c1b4878900d62cec07e809b141a167c243809d16f6055442980cb017e0324093819701c20d3c06f8a8703d1038639f8019166e03ac594802b006625bc0358b3b013a0e0c06c81b081bf0e0c13f82b913ed02fe5948369008a02fc13f840881972ca41af848d150e078a04ec0fd0b3e121c506809b070609f416680c903460f3408c86ff013a036407b81f681930da450d816109f214e43f340bf96520da41c180450062093c204406b965203ac59b83830056073406c81b100321cfc01580eb166e2ca41c181cd01b21bfc55282e90eae00cc4b7861d0fca0f3450d82cd008a10e4463403380562cdc00c8b2901d60ff459d8383039a03640d88b3700320ff459d8b3d165213dc075873f00560e0c0e680d90dfe208409987e5121500ae3168b2901d61f6c59b80190d961adc36186cd02b6351c01c8d5b050a19445768033166a397c1b4802b00d626fc064873f00322cdc594862d0d861adc01c86510fb6356c6a3828515da00cc59a8e5f005625bc07586cd0d9601ac4df80ff02b60d7c5ba8215042e02fc594862d0d861adc01c86510fb6356c6a3828515da00cc59a8e5f005601ac06e40bf967607b41b487e7070602fc06582110dea286c06c816d0f6e116c58a40bf86d21f9c1c189bb0d82286c0b6846108b6098c58a84e50f6e02fc1ac40c9879a1dec06e8b3b0fce1f5406581608177118422d83df07ba2a52035cb290d961adc36186cd02b600cc59a862d007219443ed8d5b1a8e0a145768e5f005603ac1b48b3707060064278838b0eae02ec44880c90d9a1b2c05d889100662cd400c8b3701d62ca404d8b3b14722a942788757071618b436186b7007219443ed8d5b1a8e0a145768e5f005601ac0ad896f0f120da41c1873f06be2dd410a86f501be00cc72f87db00322cdc594862d0d861adc01c86511ab6351c1428aed166a00ac36686cb01762244278815b070605d415c831703d5037e1ac835b109a02c425b85090972037c16683a308ea045a06fca1b0182031411e80df13e2046c4ed86ed02021802064c19f04a604dc099812d00ae0b3423e884310a605d423a82570a120c5c1648b1503b6018c31340c182f60304089823d130e080a05dcb290d6e1b0c0198b350c5a00e432887db1ab6351c1428aed1cbe00ac00c8b3701d6026c59d8aa50e7e209a04dc789074e0994381810e805703ac59b838302b61b3436186b70d96006473b8b3d1e820ff42d5848504aa04cc27b88210cde2cec39482cd081a1d5c192890b14721b9c0cd802b0c5e085410b842301362c5474580e1055215fa019c6b702b62ca40758b37003200cc0648139167603740ad86b702722cec552873f05d20e0c13880d9019225bc07f804b06ea1b0c4a98947109a12dc25c87fd0e1a2cc40968727033e044c1af8a1b080e1bd403a80c1047a02ea064c15b0d861adc39f8b3d090a095409984f707061d5c138866f0192067c06c87348067012c0ad86cd0d861adc36580eb166e006439f8aa711220a940a5896f137e0c3c1c1875704e2254c25b84b90e1a2cc40968727033e044c1af8a1b0dea00ca0a5c0eb166e006459e83fd0b562cec25d8789029612a20a8c23d054103ae0758b391395051e0258463045e29e207ac1a301e903c61248a6c81d7006439f8b39154e0a9459b8b3d090a0954099840d01e21f7c07585e513d21c5c0ca85550706030a078c019166e2ce459e8133090a1cfc55382a504aa10342d5872907fa2cec594838305221e2418b80930dd61b741c488bb117a0aac0e680310856270c59a80f081870a44061405984aa121416088c300b103fe1b48757034e068c250892f02c1036605a8862813f36543f6409b96762c3400c8dd7042e08544b28aa51e5a351c454864f1656146427b873f1ec23b1c1fb842b0136109c28580d913860fcc11e88331d66084407080ff12f205ec252871707f61bac7c58a7e80570d7c59d8aa516562cf427b81330e7e1b94296815d023617e436a821b0bde1c5c37a88c700560fec104842b02261674206405186ca2ca4025827d00de2c7a026c27d00c100fe1c188628033006435b89a28033195400c803f12de2cdc4e58b3916762a9406e806b009a28e40518b2b13be18d473b8eef07e23cb428c8eb31a8e22a4662863f0ca20f643ed85931b563d847638dd70afa12d45878d5b050a2bb444f80d10a2a1a4c45588b310ca3b4c773892511da1a8c66c899d15ce21e42868f331e963d642af84d507222bac2a88f550d761acc3548d9505cd013659c8b2906d22cac3c483830e7e2cd4138804b12ae2d7c426823509c612dc49786e50362084c38680c102f6102411e8113148e0c0a01fcd47115218fc32883d90b2636ac327867516561f6c00c896f1652272c59c8b3701fa28346ad828515da36d43a383e30a323acc39f8f611d8e375c44f80d10a2a1a4c77787fb02a2006477789cb167214647638eb31a8e22a431f865107b2164c6d58b2b0fb625bc5948b3701fa28346ad828515da36d43a3864f0cea0f8c6eb889f01a214543498f6102b604e472f89ff1cd23b4c77389250806055c00c89cb167214647638eb31a8e22a431f865107b2164c6d58b2b0fb6) (ReplayFast.packedGroup 6 0x2cac0d384190a1e0c6c59480ef008a01d40638b49041e26ec0c1821c8197217c032831b052a2ca2064cec70d2e1a4c76985191d6227fa060c3e10ee502ee6eb8d4711520c6c31f865107b22c3c25a8b290ff61ccc59587db166e006459f8ec701762cec796895d07e2032459a8e610b2a1984777895716be02d4179850f0a121f9437b86f51ab60a14576889f1cd219943f880c11cc2375c59587db1a8e18fc1428aed113e39a42c98dab15fe15ac5058d9515e9030634488a301622cd41b68b3704e22cac3c48019167e0e0c02585951e5a2cec7c68f611d8e1a2476986d3124a23b443a86a30a1a185c43c8f59156e3d2479f84eb10420a1c398832d01821f1c3f58150819302ec59d895d19b2375c6a388a90636331431f865107b22c3c25a8b290e66164c6d58b2b0fb62cdc00c8f8d1ec23b1c09c8a391ab639dc31980a3050a2bb444f88b3019216544d98eef01e20a9c4ce8e6b15ce39fc34d8ed30d2e16bc6ca82e681932cec73b8dd711520c6c662863f0ca20f6458787330272356c1428aed113e22cc4ae8a39014612d43198f2d120e36ac7b08ec71cbe39a43f88e7f017e1a6c76986970da60f2477789250b5e23b443a850d10f219f408f811d0c6a08da05fcdab10aa03240a540bb86362ca43fd873316562cdc0658019167e3bbc0af8cd91bae351c454831b198a18fc32883d9161e12d459489070ff61ccc6d58b2b0fb62cdc7c68f611d8e04e46ad828515da227c06880bb02b605544f481b1008609f424687e10bde255c2948e5f0b3e39dc7348a55116639fc3f881051e7e02fc19d890d0d26267403388551da61b4c49284030efe14342ea816b14f902fe2f785290b3e295452784871ec23b1c468822315fe1a2476986970da6249420180df0bde2ca43c483831ec2036405f80f714b23cbc0ab810281bf1dfc59c8eb10a1a14ec14e40bb86362ca45958b370f12006459f87fb0e6602ec4ab80b501621bd409340bb9bae351c454831b198a18fc32883d9161e12d459587db0e6604e46ad828515da227c0688019167e2cdc1c18eef19b236ac7c68f611d8e397c73486650fe202ec75889ff1da61a5c06f833b121a0a1c773899d1e7e249442a878a81bf3b1c6eb8d4711520c6c662863f0ca20f6458784b516561f6c39981391ab60a14576889f01a2397c73486650fe202ec75889ff1da61a5c59c8eef19b22ca448385931b562cdc00c8f8d1ec2088c06f8d9515ea282c42a8ebb0da63b3c492840302e23cbc35688ed158221746758ce91e6603e431d8aee81bf241c59b82231d8e375c6a388a90636331431f865107b22c3c25a8b2b0fb61ccc09c8d5b050a2bb444f80d11cbe39a433287f101763ac44ff8ed30d2e2ce400c8b3f07063bbc66c8b291b563e347b089bb01be052c73b8ebb0da63b3c492840301f614343bf8f3f090a0954275839b1042125c20b8317026e04a42e687d508fe02f44de82cf0595037e18d8b2913763b1c6eb8d471152331431f865107b22c3c25a8b2b0fb6356c1428aed113e034472f8e690cca1fc475889ff1da61a5c00c8b3f166e0e0c7778cd90ff61ccc2c98dab1f1a3d8479788ab01be3cfc242825509d60e6c24b8417062e04a42e684f5000a267442a8d951d762b0435640cb966a255c13880ca82d704d408e88ad158a2d3a082c38304aa13ac4e089bd062e173423f40fb9dc6245476d8edd12a229f449582a7133902ee6eb8d4711520c6c662863f0ca20f6458784b516561f6c39981391ab60a14576889f01a2397c73486650fe22cdc00c8b3f07063bbc66c85931b563e347b08ec70a321a4c05d890d050e267479f806710aa3b4c773892508061dfc28685d51b2a0d7205dcdd71a8e22a418d8cc50c7e19441ec8b0f096a2cac3ed87330272356c1428aed113e034472f8e690cca1fc476385190d262ca41b48019167e134c12e8eef19b2241c2c98dab166e3e347b0822302ea052c73b86891da63b9c492840302e226ec05d883d156e375c6a388a90c7e19441ec8b0f096a2cac3ed828515da227c0688e690cca1fc476385190d26088c3448ed31dce2494201895d137605ac53e85d50a1a1dfc79f848504aa13ac1cd88210a1605bc20b40bb9d6605cc41488790a1e1c2428680bb08b60f9c15a81050d6603ec6ca83f482eb241c4688dd71a8e22a418d8cc50c7e19441ec8b0f096a2cac3ed87330272356c1428aed113e034472f8e690cca1fc476385190d263bbc66c8b290b2636ac59b80191f1a2cfc7b08f2f115636547978e5f1a8e0a1459587db1d8e2bd4505806710aa3b4c369892511da21743518f330c2e14347ac85d51e920d7479f8ceb19d203e40ab41719cee0a143fd87330b2636ac7b08ec704fa1bd42f78d9508da2bd45058a7d0baa14343bf83e7056a3cfc1e089c1137a33ac305847e82df04a422e416b850a375c2c98dab1416365457a415f8212042c366830a82af134c242825509d60e6c11c84971485052e111882c827328343f2855d06a1049e5298274822f0f7c0b6410f967e142426789c881bf397c7348b2b0fb63ac44ff80df10aa282c6ca8af48203020457440eb87660492035cf2d167633ac674890d01f201aa070c9791509037e7638ed30d2e22ac75885d91671032e05a80b10dea01865948b2b00960db423181470b1e105403040c9921a267204ec89f1b2a)) (q (ReplayFast.packedGroup 6 0x9c413f8b3516822cf43c2805880d703643f2402b966e015c0218019167e13c4595802b167a16ac3c28255076202e202cc255014d00ae59b804300d62cd44ab80b5036201647968eef00662ce428c8ec71d66010c0358b35031a39846eb8d47115200e43288b2b0fb6356c59b8019167e33644498aed0b0e2c3c33085150d2622ac3c48b3b07e2015c7c68f6100563cfc35086171eb23d2447689251dce3b4c48f89fe80570e0c12a802b04de1c0c07580a680d7016459d895d166e010c0198b39165628e4035815b0706062c0fb80f710d6218c4f58b1e80d318f4034406b80b22cec73b83f11e5a351c454864f007219443398d5b166e015c6eb8019167e00cc59c85191d6613c459587db1f1a3d84763828515da161c58783e30c6614543498eef0eae22ac0358f3f0d42185c7ac8f4911da24947738ed314123654198406b84aa04cc3dd81eb033d01a659d8ceb19d2233c0d6863b144101660218057166e006459f80331672026c595404396520c6a019c019167e015c59b838300b2006459f8b370706015c2788b2b00662cd402180690a0601ac4ab804b06da02d43fd87330636038a035cb290635016659e85ab0f0a09541d888c30f860162021c019167e2cdc0198b3500ae2cac0418957016a1f9403a8b3b12ba010a032c6690c69010e59a8019167e2cdc4ab80b1016a09c41b68b2b00961e241c1804300ae0e2c27887330ff606c417986f500d6006459f8b3707062cd4138804300ae0e2c2788b2b025a01940f5823f065a1f1c480823d0226179a035c74303a6093c0f5806a80eb1e24132807481072ca418d404386d614241ad40339bae006459f8b371dde015c2788d4711522cac3ed8f8d1ec23b1c021833b121a00cc1488eb11e7e02ec3c48733063604e46628d5b0b3600e4142865115da161c587808304ca2cec79683f11cee18cc66c85150ab61a4c45988ab10ca263a05dcb290635020e278809110821c0c1c1810703a501961e68065033d01d619e89568087375c00c8b3f166e0e0c777805709e2351c454864f16561f6c7c68f610b261ccc18d81391652356c01c82850ca22bb40218b3b1e5a25741f88645156e28e454482dd024639dc08d89db00ea02d42f7897912ae27e40c58e5f0372056c23e84bf01062dd40f581d90a5e1b943c1408387160e0c2788ec7079a094c16d88d704123ac412482bb0a1201aa03ac0431676257451c80a3156e048c31a82dd13aa20f449387330272166c6eb8d47115200e43288b2b0fb60c6c6628d5b050a2bb42c38b0f0c6639dc54483f11e5a2ca43fd8019167e2cdc1c18eef00ae13c47c68f611d8e06c454286fd0dea1db41d18d95123e22cc03a81eb19b20c5c0db82551e7e237a03ac019167e2cdc1c1805709e22cac1e68253041214f412480bd066a0e8429f8b01059d010e6eb8d4711521ccc09c80390ca22cac3ed831b198a356c1428aed0b0e2c3c59b8b290b36057c00c8b3f1dde015c7c68f611d8e026c75880c9016a17bc294807502b627a4021859f0fc2293c52a853b1b2a247c4ab8e5f010619140c5897881073cbc73b85931a8e2cac330851513f61a4c4558e6913fe218473f8ed314163b9c49288ed10ba3ccc2868ee31d9e3aec57f8135003e0a9c66c8b2480eb2cac1328789070613c405d8b7503d6078c42081d3062e020c3db84f301ae036c03a40bb96560974132878907160e0c27883cd00d602ec0328249049e191c3818203056e020c06d84f281932cac00c8b3f04ba015c1328b370f121fec399838b070613c40d886f500ea02ec5ba81eb03c621040e983170e86020c3db80d706b102ee59583cd148a01aa032c1a700c902e61c1878913ed01d659589bb01ea1b02035c31d062e01b40f7832d033d0196196853c80af2cac3ed8d47166e00647c68b3f01762cf43c2807516763bbc06f8019167e02ec59e84eb166e0a441c18255090a1e1418d8b2900ae255c59882710e62089c080405780322cdc05d8b3d00ea0c6c5948b3b156e2cfc12a84eb07060c5c3c28b35147220f40328b3500ea2cec595815f0196015c0ad81b10bde2964282856080af351c4548019166e02ec59e80751bae0c6c662863f096a19441ec8b0f1cbe19840358b2b01762cf459b8019167e13ac410850f05221424196807502be351c4548dd70636331431f84b50ca20f645878e5f0cc22cec59a8a3916521e2455b83831dde3cb412a84850f0a3d043fd87331b561f6c7c68f611d8e14641b4832505e222e410184f3043603dc48c850519b2356c02b82dd11262bb444f8e690cca1fc434988ab0d42185c7ac8f4911da24947738ed300ce267446780f30bea02e2035ceb10a2a2cac59f84eb1042143c1488509065a2ca47778f2d167612147a087fb0e66164c6d587db1f1a3d847638d5b00ae0a14576889f1cd227fc0648665103a3b4c4558a0b00d633643294065852a214c57d80b100ca0da432087290dad037e59c831b165205e46eb88a90c7e19441ec8b0f16721464759864f0b2636ac33a8f611d8e2cd472f84c50196356c33082850a2a2bb4349889f1cd227fc7698ee70f5221e442a8a0b1b2a2bd2065c6c30c721b6c063c9670315015e3e98b0d04b2015c409407580322cfc05d8b3d09d62cdc12a84850ff61ccc1cd817f12da2a2c3678137070620840878317159217343ca87a10196) (ReplayFast.packedGroup 6 0x3d84399862d12f2057c32a830b115e226c0708059036214146628a071a8e166c0718d5b0fc2086c40482850ca22bb41ec80a7113e034428a8cd901ae143c284878906d22cf41ce8203025e216c256811281af3cb473b8a091166255c59a8e5f1cd239fc06b810319d633a448688cf0c760b54488411382d21f42081c7331b56375c2be8d5b133a351c35b88dd08990406159829a81ff2cf41d887f4814b0afc035c0cd0a59014673b8cd908622cdc06f8eef1d661f6c00c80db02823d842c9873300a202d46eb8b1f02be050c3f2871f0d962c0c6ad859b1a8e0a2c32882851f1a2bb42c38b0f0c6614546ca891f141222cc0918dab022901463998b3701be1e2400c814116720da459e84ef0a12143c0af831b020201440808cd908621ccc59b801901b6050459c84ef115e015c328831b198a351c0af8dd7167a121406f8eef1d661f6c7b080cb1ab6166c1428aed0b0e2c3c319851500d6255c59b406b9cbe02940ad86cb059a0a2c07c8f8d00d5029606d801902822ce459b84ef019628e459e8101026613b418d850f0a12172c3fd8733090a037c3c48369144a062c41b80f706160d6410f866306fe030c08181cb010e0a6404680ff0eaa02940f581dd01f203341048647017a10b40b2860080a32cd4025827104de02b407d82350e060dfc06681130d8618e441b827d00a20a2c25187070f921bac092837904120bdc4444113967a04cc242852d033a0afc0f5811308bd048e59e87310b5504566eb8b3d090a2ce41b487db15ea04545058e5f1cd6035a08acb39167a09bc3c2874282270abc375406b9cee27ec6ad8d471bae2ce41b48eb3167a365448f8a091cd2035c73f81b7121a233c1118aff00d5040659b81131d661ccc59b801901b6050459c88af00ae33642188dd7096a19441ec8b0f0c6614546d58d4702be164c73b8b3d090a3bbc1b480df0fb63d840658d5b050a2bb444f8a091166040472f8e69022a1b2c1458f8d01ae282c6ca8af4822b036c59c8b3714720da451280f707060d62089c9571669041e75d899d15fe04d4153410596722cf4269839b01de02ac3e881530f421102081cb3d076209441bb840b04661d9c220410192ae2cda064c46302da250406440ff86d2062c13e830b043e102207dc04b0d92055413e87c881f32cf427684850f1209941dd80550736030c12584b9011903d6231888681c7351c31f40d38fb21f8406940df915e2caa06ec97907f1016e02d838481b7006459b858b0281030e3c480c281b30da43c3835b016a0d0a027c68f009d008e746811d10e621c401140d79d6639dc5738ebb1daa245c34c87a906fa29f4130811d105620740f98f2c81932ce41ba823b0546101c168808905fd030e59e86eb0fea080a05ec2470bf102e61d48b3a814f36ac2c9871880d73cb475d87b90cde1f4a02acb3f073a1c0c225402b8d9610a43e240238e3617b200cc0190c0a01aa00cc0190056008c02a80a7165602e459b40bb8842266a05cc68709ee09542d583af0171029e053860500d5029e0538b370032205c01540a7817a2ce405380191656056403580c312be2a9402a873f0056144c0cc89ab01760154061801900d6144c0cc89ab087a02f459c80a7165605644af8aa500461cfc015897f0236057407f8b3681772cd41f4823d12e2185405d40bd9656006401580c31276029c0ac806b12be2a9402a873f132626ac31485ed023602ee501827d11a9029e00c802300aa01ac39f802b0176029c05e40c38186181403540c39676029c00c802300aa02ec035873f005602f659c8b2b02b2246c1b488b681770e6427b824d083a115a053c0191656115402a8399014e01ac553801900562cac0ac891b00aa0e64011813309ee1cfc2898a5d134222ec155827d13762cdc12a8383018626b2053c393166d0156035860500a9020e00586731b2a0d5202acb37167a015400c802b102e02ea02ac019005601ac39f80231676020c59b8b3900aa02d42004083967a01ac4e5405596722cac0ac891b06d21dec3f381610faa0a243ff86f4804701ac30280190056008c40b8b36804f082412681888047009c59c80bd0032020c13c802b06da01ac39f87fb0a26029c224802316760d8c27c8b37009b2cc40978292804f01ac08a8aa7017a006413d86550a26029c5958159010611e439f844902be052418a8b550f021b2c02a8225004e013205ec019005602f459c836900d61cfc59a87fb0a26029c04184790892008c59d836309f22cdc59d896514722a9439f82550706211c410840103261174271879d0ec6000c4e340239656056448d80230fce09f42b387d5028a17a425088e2817b01ac08a8aa700321cfc28980a7165605640418479005611240a4815f126a1e0418a8055004e1b2c48d827d0faa0a4459b40a7814e006459d80bb0056205c59b40bb8a260372053c0a7167201ac56880191656056439f802b123625bc011892304fa26ec1b48828814f01ac4e54083810600ac00c8817166d020e00c806b0e7e2cf43fd851301ba2cec015808300d6272c59e408396722cdc011878e80d72cdc0158019102e2cfc289801880b31ccc3fd86f480af1b4401c40439b2a0cc2015c31b1651006600c802a806720dc2e981f680571adc3fd85f2803300cc59c805716562cdc00c8b3f008600ac36183830f12026c59d806b01ee)))) (q (q (ReplayFast.packedGroup 6 0x299c4748a251a8e056c3668285015a2bb47c68587161e198428a801f00d63cb403480ab0ab63cfc5048e6912aa39fc75d87d71b2a06da00fceb30032036c0a080df00a2375c662862d0c9e1f6c0158a571ab6358c58186510ce613146a3828515da161c58786610a2a3e3423e815b090e39dc59c8cd91dde1e242ed836907e23d8427785090a1e029479680690ab639a473f801f1ab61f6c6eb855b1cd239fc7968eb30c5a193c6b18b030ca219cc262828515da161c58786610a2a27ec7c6848716720da405f888f15fe3aec76a89170d3224941e488ed10ea143404f837c803f28241ac837f01563cfc4aa8ebb003e2bfa035c0b10f122ce41b4826509a60bac3a187c3045208c4062895b06021b940f3401f9d16007c159806a815728e44ae89a70bda08f441988b905561c0c10d80ab040501a651c895d19d633a446780690c762acc3ac40bf9d160b7c00f82a900d502ae37589a70772136c1bc40a5967213bc28785090f120da413284d3014a02ac08b84a4814b0bac3e1820304520d64380837f0149016e00c80db01be375c316802b12ba284453380390ca21f6c6ad8d47050a2bb42c38b0f01962cdc0c68eb3017628e455c88e9144a39dc319815b0d9a1454056891f1412006406d814101be1e246ca8f8d005628e46a3827100a22ce466c8eef0bb63acc6eb8cc512ba0fc43ed8f610ff60bcc05f87e10a12143c1a680c9019a3cb40348f3f036e016a066c27106d209bc39884ed134e1c0c279880308dd032e59b854f1671032602580c8815b1cfc46240518056257400c873315b619140288ab70b8e176c3fd85cb09f61e7c3cc80ad01ee27e459a8b3712ae02c405a82f304261f743f0876300c210cc5a780a9129e1ebc2a040ad8e66006401587fb0b8e191417089790556159a028c01901b6037c3ed802b16723acc0288b370c5a06cc6ad8d63160619441ec87330b961fec27d8adb031e241c42c826d0b2636ac4ae83f11ec23bbc6eb84b5161e032c17987dd0ece1d8c6ca8d471b3e0a1444f8af501a2282c28a8e6b1016033439980190b9600ac3fd84fb05e61d8c3b387e10fba084c05a8b390f322b6c0c789070bb6257406f8a39015a01c44a789850a02053c2fc899b036206ac39c86c1047a0312066ce6101fa15ac7968aff1d762c640af8a01045617e47c689af0dc5032e59c805101ee2cdc1b4838306b102fe00c8141009e0362056c6450e66257451c886901c211143b387630e362a6c10640518e6600642e5802b0ff613ec56d818f120e036c2ed8b3906d2257406f8b370176014405a82f30fc21d9c3b187ad129e207c310871b041a07fc0fe884905da188c07e823d043217e2028ceb30c5a037c3ed8019005606cc6ad8d63160619441ec80db02822ce40288dd7161e0c444578d47050a2bb444f80d10a2a057c1158f8d0a1e142439985cb166e1e2456d826d06d20fc47b08eef019633647778eb3198a18b406f87db003200ac0d98d5b1ac62c0c32883d901b62ce46eb8b0f062222bc6a3828515da227c068851502be08ac7c68733166e2b6c0c7890710b209b42c98dab1ec22ae473b89c114123cfc05f801900562b6c399826d01b62ae44e08f3f0b962cdc31680df0fb606cc6ad8d63160619441ec8141167201446eb8b0f1d6622bc6a3828515da227c73b8a0912ba28e4512815b090e3bbc18880d10a2a057c1158f8d0a1e14241b485931b560fc47b0804b04e202b46ca8af514162b9c75d89551e5a0c2407a82b30b6102fe72f8e69017e3aec76a89170d322494201877f0a1a0df453e8a0b1b2a2bd2065cb351cc203f40258271015a39a44ff8f2d046a0dfc06688eb1d76255479f8485138203ec13481010b61014606d802b017600642e587fb0bb60504027805109de2cda05dc95d1462293c5164051816a0bcc3f080ce80570c6c00c8051156e2cf406f80db02822cdc3c4848502062cd451c80cb026603fc38185c70176046c0dc83b50d961b342148b3d09da1b34155847d140e00ac08a8823011a1baa05dc86b13f2141433180ba819700640818b3500a2171c3998b3d166e121455b814102be141406589f90cc627940de81370a39032e00c80db02062cd406588af0b36397c6eb8cc50c5a038c32883d9161e198406f87db1a8e356c1428aed113e39a433287f100a21ccc3fd85c702be14140c88cd91dde06ec7c68dab0b223d8409182ab0056211473b8635133a019c42a86951b2a356c2c98dab0b222b0475e8ed51dce1ea44818ee30b862164357412382be296208dc01900a2171c06f814101fe2cf455b80b1016a1cc43a1841508be087c132889d04ae046c3fd85bb0d9a0aac2828429106a18ac5008464822b0aac41a86cd0a0a2cf43e2850b144d040e00c80510b8e1ccc59b827106da05040818115163e0d3415580010f0a13ca08ac957166d040e59b8271102902ee41e8a39156e2cf454480bb1161035e28a869480b30054101405180b22cdc028801902460502028c05919b210c406f87db01b602d459b87e51ab6358c58186511bae01444b28f8d1dde00640a08eb31ec236ac18883d90b261c7c5878d47050a2bb444f80d1014e145440586651b2a0452053c7db1cd61fcc505405980a21ca459b85ab0032036c0a08b39166e13bc6eb8b3d090a01444b28f8d12d2259c3948eef06d23acc7a080df0fb6) (q (ReplayFast.packedGroup 6 0x8c12e80190ff61ccc00a8eef1e5e00bc289850f115e015c32a8f611bae18b40268651096a3e341ec8b0f0cc2027473486650fe22cdc24287890f0a0204149817f026e03bc2db879b12e6013c758888f0ad22bfc73b8e7e809f0da41ce8058805f2cf4275802b166a007c59d839b0032172c3fd8733002a171c59b829309de00bc09b830d0b6e23f4477844f0c1e061c3b28831055620da026c5c702920c62015c01f16762cf41cd84eb0a8e013459b4023965622ba00ac01f002a2cec59c8b350e4a008c5958733013d008e59d8b350476134c26b84630045005600f8b3716762ce44578b2b0136007c59b8b3b167222bc5958789009e397c00a82e51ec2351c45487db1bae0da47598eef1e5e00646d581b3120e01447598b39166e375c00f8b3b115e351c45480e30ca20f645878019002a06cc1888b2b0fb6356c1428aed113e034428a87330ff6172c27d87a10caa3314299857b02be164c6d582e51ec23bbc797839b06a606840a980a7009203cc0e2880b1cbe33644ce869510aa22ac75d8ed51b2a2b043568f8d133200aa028c0510e661fec2e584fb0af6057c7c6899912de00aa028c59301c6356c1888f3f0ca20a141ec8aed161e227c33089ff1cd214540198ebb10aa2cac3ed8a0b1b2a2bd2027cb3b00921c941754033967225543f388d080571ac43b38a84802b2cdc00f8b3b167222bc595878909a60da459e839b090a0e7400a805509da099438185710e7e1b84061830701f2021c25281a70eaa27a40504015966e007c59d8b39115e2cac59e839b0092397c1a984e105ca3d846a388a90fb6375c7598eef1e5e00646d585930e661fec2e5815f01c6194425a83d9161e198428a80330d961b0c6ad828515da227c734866519b2005405a84e31b2a2bd4505881d1f1a2b4c3c887670eca273c35840158caa33142e58b3d073a0e6c1728f610f1209746eb836909de143c0158f8d15a612e4257830d02221f4410180ef002900ae59e84e10fb63bbc73b802a80672ce459b86550032172c3fd8733003e2cec59e839b115e2cac12e8369163e09f4277850f00662b4c257830d022500ce00f8b3916762cdc4578b2b0e661fec00c85cb0caa2c7c66c84ef0a1e09f47598d471152375c07184b5167a0e6c0248e5f0ca20f6458786610a2a33141a984e11e820b947b087db1dde3cbc7c68e770056356c2da80330caa331400c85cb0ff61ccc59c801f16762cf41ce839b16561e2412e87db1bae134c1b48011113e0444260814d0406102403e8ce9008a0412019c9ff1cd2255473f8ebb15fe25cc00e8b3d0736047409a82db0ef22d6a015c8a90ca20f6458789fb096a198428a8dab1e82224c576889f13fe39a44aa881d1cfe041a011c0b91109007e32a801901b600ac00f8b37004600cc59a8733009e280458f8956809f036c01586450e66006400f8b37004600cc59a80f70282037c028895d0bb6057c4ab8a91085202d402782f3106a212c37e85ed0fc21404484894f068100ce55b895d14720f5c41e886b13d62a4408686630d96258c5728a6a8047007c0118a01006602d42dd87fa8067008c51c8b35166e153c59c4023966e2ce41b48023003e03dc06f8b35009608d40c68e6100d202d431687db01b600ac4ae80a51ab6358c58186510032050475980511bae0fc42c9815f04561c7c0d88f8d1a8e0a145768587161e198428a80331ab6351c142891e806739a473b8eef1bae18b43ed8d5b1ac62c0c328828515da161c5878b3901fa3cb459a85951cc23acc7b089fb111e39fc57f8ebb1daa245c34c83c912aa249479f88ed0066336459c8789198a09bc6ca87430e062c9407580f2806721d4505807b0a19008e06d802b12ba02a40518f2d0032037c6eb8cc50c5a1f6c0528d5b1ac62c0c32880331a8e0a145768587161e39dc0358e5f13f63acc2cd86330a2a01a405a801f10d221ac4f586fd1dde33642ed8b3906d22cdc7b0822b05e63e343f0802300ca016a011c08515b63a3427f8023115a01c426e80aa810b156c4478e691cfe2bfc75d8ed5122e1a6449283c911da21d46ca850d036e0212055c9d50ced02a600c814101be014459c809b166d01ae00f887d0c0e21ec03480b50032036c0a080df00a221a443589eb0dfa00ac01985db166e25743fd85cb036201ac05185ed13a627544ec8501129e02a405540ad8232101a055c6210c620832052ca570d8628aa04fc7dd0d6e20da034c01f16722cdc07b836907060d62019c7dd0d6e00ca02dcceb19d2233c05b82f90179007e0158019003e0b8402d80b50b8e0aac2dd87fa80b7036c0158b37003e016c4ab8b3480b7257400c8a3911d22894366836e809f2cd413281470e85007e06f8b370f1200ac06d80190bb6050459c8eb3017601446eb8cc50c5a193c4ae83f10fb63d847778cd9003e2cdc06d802b017625740658a1114ce016c027834d0b2a3acc730801901b6050406f80511bae331431680390ca21f6c6ad8d47050a2bb42c38b0f1cee27ec447818d0cc2145459c80fd1e5a0da40258271046a02d40158cd91dde1e242ed83f11ec2057c11582f303623e3406980691ab6351c142891e80d32ac475d89550e7a3cfc13787311b2a1c0c2798a71036d013e59b80190282032c05a8b39009e254c1c68322803f2cd472f8a39157239dc52b8d5b1ac62c0c3288673098a) (ReplayFast.packedGroup 6 0x1ac00f8b2c80072b4459e8ad304aa0e0c53b8a8100a602a42c580e715062f9427c8b2b165e037c0358b33165a1b0c3fc801907de158c58d859f0bae243c52884ab01d6121c0548b3300d62cb43fc80df167a09541c183170b9a0e6c12e817f013602040138419026e07bc00187950ef21d9430c84ef0a1e03b2075cb3b039a23d406386bd10c60d64435820502c61662073cad315a22cf427c8290800b001459940e596661b0c39f828f0ac6126446d409d8e520272070c733120902be492804f815e013a06bc0d7107622ac49286a1141e010c06180390721013e3218ec7009d037e59b8b33000a2cb459a86c30d1602d44ab40db8d8615da051cb3b01ca039c17e82fb01de0fb2030cb1713fe22ac3d380a2809f018408f804e81472494026cb3d1e82138402640a193ba028c004c9dd00d2036c004404f9d8e3ac459c87a7009e028420240619d6227fc3218eb116721e9c027806105890376095824a80cf2cdc08e813512e621643bc806681b7233c2c640ad9ab2224c1d688cf0159031606287151595036606289dc819b3b1c28c85ea80ab20ec4c18054818b3364377812080170d5400540c18cb2002a032c0650cb101c6062865880d327d43d8405b91420b5a02cc0c10f7e0142026ca0f00b2013202bcb3b1e5e015a026c04d018601c202bc05700b6010c1de8039018601a42708f3f0f9d032606a80cd014a0322069c5190181033e3bc820d0cfe1e5a066c51901ad032e6ca8166819322ac3508043124a0ef450780c30071026e52b809b16790196316806500f9031633884310d0501a67ad806881873d6403440439ec2010a026cf6100990146348805081831a4434a40bf95da161a05ecaff1d7902b632680ac81770b1c59b40b99ada35bc0e081c6815b2cb46ad80ac816f00c40408026815f3b1c28c87a6815b1f6c2ac40ab967a0954242840c81532cbc32a8b28814f1b344358a24814b146441d40a3921a0022050cecf04c2035204fc729174e02761cd851e8137121c4b58948810f14a42d040859ab22cb45958d450b4a156203ec62d097901ee3e1838306b101d659f8ad309361742039ca4113f214da038c04b072101ae0028b3280cb019431f40699ec2157a033c5b70b86107c223406589022ab2030cecf023a035202dc6a500b2138479f40579e66015a02cc8ed0d45015e4768f4a80ab3b5477440519da61a5a027ced31dd1002e0058672809b3e2c2b7404b9f16196a021cf8d0add00e67c6865a804f009c59e40378e3a2cca019c09f166500ae02b8b32804703c459b401f8f562cca00cc0af1665002600482d2802b282459b40098c7e1922002ceef003e3cbc59d8019002a2cfc39f802312ea2b3c4b785310a562ce475981af11820aac1b4800511fe098459b8e77008e1da45958d470f12069c022827d0d8205640aa89e91bae00ac4738a0d0fb21d9c3b889d7001210246ad842f1b2a0a1472f827f128a2c3c6cf83311e7e39a44ff8032800b005459f873f0046006429888c112de14ac15588e70032005459f873f004614c4460896f0a560aac56781af106e1dbc00284430db5001600a8b3f0032008c4ba8eb30e7e14c4460896f0a560aac59b801f16762ce401c80fd0ed2351c31f862d0ca2375c56781af106e365422c8167161e09f40048e5f0cc2145455085db153e1f6445687710ece001479f836913523bbc7978d5b050a247c73489ff0066056448d882880672cfc39f8acf035e2a8429888c112de14ac155803712ea3acc2ed8f8b0b3e39dc5278e7f09fa2bfc75d80330b8213741ff400996720da4138804b08c608ec33c82a3015a11aa002c019002a2cfc011873f12de2cdc00f8b3b12ea2ce401c80fd0ed226a400280430f122ce459d815908aa00241cc82b1007a022443f833f068a01cc4bb8abd009d010e59f873f159e06bc29888c112de14ac15588370ede167c4e089e5061500e600a8b3f0e7e027c5954023800a007c59d83fd166d001600a8b3f0e7e006456987fb0b961e4400281af12de14c4295857b0ece230415580dc800b006400a8b3f15a61cfc2e587fb0f22001459f8ad30e7e3d8401b88831272206c3b385ac800b006400a876b1d66375c3168b3f0c0a038c32883d9161e12d4569873f0b961fec3c88d951b3e227c0688515093a1e8400f8b3b167a2cac0a980050fb6351c59b84e11e822ce42c98dab1f163bbc7978e771412255475d8ae7141633640264015803e2cec0118b3700a2005401c80190b8e0f5c0214051966a01d459588ae809b2bd40608893198a0dcc6ad404385561ccc3fd815f086a070c29488d30ec611ca01cc01f1676008c1fe8b368057351c31f4023802a007c7978b3b003236ac2c9873300461f6c01581b30af6356c59b82e5009a02c405a84e31bae0c6c31682130fba36546a38039050a0a040b38d9f08b22bd40218b0f1416034473586650fe201441a7815f06de018459a40519ec22cdc48387fb0e6614cc42c8adb04da25d47c6857b0b96171c2c88eef102a2d7c07b8b351cbe215403383d706de1a541558553115639dc53e80510342270451140519d7a3b541c3404d803200540158b370e661fec2bd85c712ae2cd41eb82ab12f2159a017c7e1147a178a015c7fb0e66006400a85c700562cdc3c28743131a2c62015cb3d09d600ac72f8b35003e2cec270839b1e82))) (q (q (ReplayFast.packedGroup 6 0x27740688cd9013e3bbc7978eb30092397c32e89ff0022282c6ca808480233acc59c805b11420294069892501450036006800916722ccc5978005165a1b0c59d80ab00222cdc3f285ef010e2cf403b839d0e0500465978005165a042459986c302161b6a007c00501c22cb2006cb39015202cc007800d06d201ec59b4001965e39dc59b800916722cec2698f2f1bae2ccc05483691d6600145968d591dde1ddc36180b1016602d4175807300f2336402f80490e821fec02184310ce201c427c8e5f0ebe00441db8aa9096a00d406880151166190c42c80d301aa22ac052892500ae03340d98b3d1e8213840004009965e2ccc3d18005165a025c59d806b00060024010801b167202a41b48063124620a2004cb2f16661e8c0028b2d0d8635640548b390aba09f42bb89c50056018c59b809700262cec04a808910fe02a41b48b330d861fe44c48b37163e03a43f4800913f9009605480f7004902ae0258b2e81470f2401c40a19bae2772017c93d005d02760518b2880031a9c00080c880cf019c025409b8c7e0312042c0ad010900260048b3e81330004087409780060d8a046c4e70002215a00cc0190151022e12e80a880872ccc3ee85bc8073283c3508043018600e41c8400b9b2a2cbc0028d59001502066ca8b2f000a35641aa404b81be02a201cc04b000200e2009c013167d000e0018b3e80ff000406b40438002010a02bc00100ad01e6000836080ef000422540758a922cfa039c0010e0901be000820a80c717a459f40618002130202fc001098d01764bd8b3e80a322f459f404d91762cfa023c965167d00fe000846e805b25f459f4001965e02a4000836916722a9c5998005165a1cfc03585e90099000659b8b330e7e0014596805100ea00b459b8001008e2ccc0028b2d00ba2cd43da8255167900060238b33000a2cb402e8b350d86031c59d809d00021a2c2f4859f090e1cfc41b87ff116a1ed459e80510152102c0398137081e00fc2e683830ea100b65998047000a2cb4361868b0bd21cfc41b87ff00ba2cd43da8b3d113600b4599873f000a2cb40288b3701ee0e0c1ac402d8a922cec03784ed008e2ccc39f8005165a226c10f805d166a1ed459e8051166e01dc0238b33000a2cb402e8b35013a1cfc44d821f0d8622d4054868b0bd2167c5288a5b090e20dc3ff890f0bde15743da8b3d00a2158c59b805f167a2ccc59b87e3005a018c12a80ba80bf0374030827f04a2251402f407787060954461807a80eb12bc3bb4073967a2cdc599840b0262018406e87e3005a018c05d406f800a2cb400184cb0d0a2b52030cb33042601bc1fd870304262ccc03783fb011a080a02fc40b167204dc13b846701ca279449b8b4280bb2ccc054836d165e001439f8b2d00a22cdc138838306b1014605a80db1665013659980030e96264a023c0a90a26205c59b404189622cfa01fc74b00061cda012c03f166d008e0028b2e80132ccc0048b2d0ff21d2c01189891651008e597802300122cb43a5897b12fa226a011c009165a009401180df00122cb42c587b50d862cf404e859f083e121c2b9402596761fe43a586c30bbe123401f402380122cb43a5855d00122cb400f874b0056356447d86c300271964001854d1e5e2cec3a585391d66007c6a385dd01be375c77787f9091a175c3b782851b2a132c05f806908b201d458780d11d8e1464200854f0f6a0182002c005015100260548005165d000e0128b370152002400185df165a0014597400380062cb40548005165d000e59987fb17ca000c3618b1a80072f942ae8b3300122cdc0128003015200fc59c8aa30e46224435e8b2e8013008c27c8ad1167a2b4c59b825507060c5c0368b3b010233640128e7700062f945998dd70ff6011c72f8051165a35643388add0d8601c40608cc51dde167c262809b026e07bc4708b0f0c66004c03f8dc1165e007c12c8b2b1a8e3654111889300120132009c4f915a22cf45698b3704aa0e0c18b8051165a2cec040802500462ccc361859f013607bc2438be5106e084c03585ef00da010427c8ad1167a2b4c59b825507060c5c0288b2d16760204012802316661b0c2cf809b03de121c0068013027604fc02f805d09f22b4459e8ad3166e09541c1831700062cec0408e77008e397c6eb8cd900a219c46ac80c1098a01c4596802500462ccc361859f013607bc4708b0f0c662f94777806d05b601343fd85cd026e36ac56e8cc50152022c5978d470b260d9c14280d880bb01741604041812e026409e813b043e0e7c03b807900e627e41258b2b1032010202ec03100b901460548005165d011e27c8ad315a22cf459b8255070601b459d8047166e02a45f28050808f2cb44b681290755008e27c8ad315a22cf459b8255070601b459d80a917ca2cd4023849700462cb4028c06b016a255a011cb3700460142030ce5f00c1020659b8ad307062b4459e825509f211dc1418399114a29ec301402595a22b4c5f284f90e5225944be897b1676009444d8b2c804b2cdc5998b3d04aa00941498a8b12c20c4c10d81a480d72ccc3fc805280a32cf41488711015501367978b3b13f63b1c3218a6900a222ac057804c80a72ccc37840279a8e02845954003966e2ccc0018ad315a202a42c58a810706039c59e825517ca13e435b808b163e20544ab84b7166a290421f80b68033) (ReplayFast.packedGroup 5 0x2d42f885ef003635146a38a410fba00cc44c803713d600fc04789f903ae136c24f84870052007c36380ef06921f0c0748093037e0e9200dce771cbe375c0078b3300722cf400c8b3b01022cbc0028d5911fe2cb43168aad01962c3c4fd80a9166e005c35f8cc50776006c079800b098a001c16d868d1b2a3cbc7a08eef00020a140348643006a29a44558011124a015405e804314f90066599800f165e001459686c3166a1ccc31c80c71135005e3618018801f144c0548817166d00265998005165a1b0c007880f04260272003c007165622bc5974007965e008c01c8b3d166e0e0c143825500422cec27084eb000a2cb43618dd71ab229d400980271e5e0cec110801d002e02a43ff83bf00fa01940658b0f07c639dc319802b0046012c01c8b3d000a35640138b2d0d8601940108b3b00fa032c0098dd7161e0f8c1108b3707060a1c3198e770b961ffc270808b1e823bbc000802f1e5e0cec0548091006219bc0248d950a1e2c64758832f066e002405c895700d2397c00a811d026a033c56c8ac7000d00ae6d585b510b200ac758836911ee2c6413e88508057001459686c300fa1ffc01c8f411dde2cdc054848d12ae365472f877501420052013cb2f0e65008e0008023004e13e429c805d005a2cbc002889b1659009e59b8b2f004e2cf4000876b0521008e3d18b2e804300840258b2e804300e459e8a3900020084023892d014e141c0118869166e010412a83830b9201b2011c07500462cb2010c05712d2259c3948039167a13ac015874100c20084597402b913600ac59640579472029c01c8b3d00562cb436180c7166e0e0c1438b2f0d86000454889eb0d0a26e2024c4eb04aa0e0c190401196763cbc008404399b206da010c005165a1b0c34585f100422cdc01c83d5018e1f4436d89eb0c11008600280211659009e0138b2d000a2cba01cc027165a0014597403594d2016200ac64301aa005403f403180de2cda015c005165d009e59986c3004e042c08486db165d009e0138b330d86021c0258b2e804f201c59986c30e9217bc2b3402196661b0c3f285f10bde012c0008b3b018e2adc28285570db5007e59b8255070605fc018849680332cb40028b2e802700146ac80828023138401c4009800a35640048d470509003666c80051ab2351c1428dd7165a164c0134009800a007c596400180022cac5978005165a007a000c00100122cbc59680ab16661b0c0638639061500260028b2e80032cdc59d8b2f000a2cb4000800916660034399855d0d8602ac2be85ef010e2cf42708f411bae356400c80e30cb223845878d47115212d42c98dab0152203c66282850136)) (q (ReplayFast.packedGroup 4 0x1232000c00100a60054008400796660014596800f001a002435a80070db5003e007800b0006004a003c00b00060044003802c8007001c0014015800e018a009c0070b9d00460038538801f001c5a6400d800e0142005c007092100260268007965e2cdc0548007000a2cb43f280b512ad001e5978005001601f400c8b3b1bae36544a1800d1d62134c0548dd7165e002c002800f00fa36544a1800d1d620da45998039167a006459d809909d62cb439987fb0736005c0038001011a17cc58c8b2b001200940228497007a00a4578400d9cee397c3218dd7165e002c0028d59001e01941ec8b0f13f6004c2628661165a2ccc39987fb00722cf400c8b3b07363cbc7a08eef000227fc02c88ab0022249402780550c36019c06a400b9cee003c5998039167a006459d839b09c2005c7978f411cbe2cdc77780071bae13b41dd8b2f1b2a020400582db098a1a3400d8497049608243e8848712a204dc00e8b0f001a2ccc00780070072006459d8b370776006c1048b3d002e0d4c03b8b2b113100367588015000a35645968dd716661ffc34586bf007633142bc860d00fa081c6758cd9001a27741ca85a513e90076002807d02cd006e00c8b3b001e2ccc59a8039167a2cbc0028b2d01522cdc3ff84ed0736005c0038255013201bc28785bb0d7e) (ReplayFast.packedGroup 1 0x5978b330016000c0028b2d0ff200040548b33166e001c59c8005165a1fe400584010d86))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 7 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080004004000008000008000000000000000088400000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080004004000008000008000000000000000088400000410000040000000 :=
  ReplayFast.finish_target 7 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080004004000008000008000000000000000088400000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 82, 87, 91, 159, 183, 206, 218, 235, 250] 0x400080004004000008000008000000000000000088400000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ false
    have hv : Q7.OrbitH7.ext p d 79 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
    exact (j5.mp hpred)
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
    exact (j11.mp hpred)

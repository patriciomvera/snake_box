import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1b6334658c3)) (.fork (leaf 0xea1b434865) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1422744681d) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1c23746d8cd)) (.fork (leaf 0xf61ac2d83b) (leaf 0x115623444))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1da3ac668cb)) (leaf 0x1de2bc5388f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1ae35469893)) (.fork (leaf 0xde1ac3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x15222414809)) (.fork (leaf 0x16a2b4528a3) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x16228448889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x121892)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10310d) (leaf 0x1de344678c7)) (.fork (leaf 0xf21a433849) (leaf 0x12c828))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x19226444809) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xbdd742e6)) (leaf 0x17a2d459895)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xf21d432835) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xca15422843) (leaf 0xba16c2a853)) (.fork (leaf 0x1d62bc5588b) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x2023c4748d1)) (.fork (leaf 0x1722644a889) (leaf 0x141852))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdb5af24a)) (leaf 0x1ca334628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 50 [52, 54, 58] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 1 (by decide)),(up h 103 [104, 99, 119] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1da334658c5)) (.fork (leaf 0xce18c23827) (leaf 0x12a8a4))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0x2023e47a8e9)) (.fork (leaf 0x14227c4d897) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x2022043e841) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb4d62234)) (leaf 0x1e22c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ea3544a855)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x105e04406))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xea1941a825)) (.fork (leaf 0x1d22c454889) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x16a2744c895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd45a1246)) (leaf 0x1fe2fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1c2344678cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x6704e)) (.fork (leaf 0x1822844e899) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x15e27c4888f) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11f80e)) (leaf 0x17a2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1b235c4c859)) (.fork (leaf 0x1021e43b839) (leaf 0x110619430))) (.fork (.fork (leaf 0xb214424809) (leaf 0x1de33c5788f)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f63cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe05b9370)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 102 [101, 98, 118] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 106 [122, 74, 42] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 93 [94, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 60 [59, 64, 28] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d636c678cb)) (.fork (leaf 0x1ca1d432825) (leaf 0x129822))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1c23746689d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x11862926c))) (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0b015e2a85302e)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x1b635c69893)) (.fork (leaf 0x1021c436851) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x13a2540e815)) (.fork (leaf 0x34c3985b0a814e28843026) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1e23b4758cd)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xd0d9a244)) (leaf 0x1fa2f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1d21a432849) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x5)) (.fork (leaf 0x1822844f89d) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e63ac71863)) (.fork (leaf 0x19a2b44688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x1ea2d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1b235c6a859)) (.fork (leaf 0xf21dc39837) (leaf 0x10de14266))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x2023e440879)) (.fork (leaf 0x1da2f4568a5) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1ea3cc718b3)) (.fork (leaf 0x17627c4e89b) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12681c)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [55, 7, 103] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 83 [84, 81, 91, 67, 115, 19] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 86 [82, 94, 118] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(up h 121 [122, 113, 89] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 13 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0x1721041c835) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x17e27c4d81f) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0x240280300400420780e010) (leaf 0x1be35c6785f)) (.fork (leaf 0x18622c41803) (leaf 0x139842))) (.fork (.fork (leaf 0x2a0340380600a213024010) (leaf 0xb8d6a236)) (leaf 0x1762d459893)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c69897)) (.fork (leaf 0xf21d439835) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1d62b4558a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x1e23bc678af)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124818)) (leaf 0x18e31461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1c234466891)) (.fork (leaf 0xfa1b43282d) (leaf 0x12f82e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x16629451883) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x120810)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x1be36c6585b)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1622bc4782f) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x13a26c4a81d) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xe35bf24e)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [15, 14, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 40 [38, 36, 48, 56, 8, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 119 [120, 103, 87] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 87 [88, 71, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 14 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1d63346588b)) (.fork (leaf 0xea1a432845) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2f44e895) (leaf 0x148689510)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x104a07) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1be36c6b8d3)) (leaf 0x3b85f0af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1e6354698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x12e25449883) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xced96242)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1de33c6584f)) (.fork (leaf 0x1d21a433829) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1e6394718c3)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xbfd782ee)) (leaf 0x17a2e45a895)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1c23646b8d5)) (.fork (leaf 0xea1942a835) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd219c32863)) (.fork (leaf 0x17a2c4568ab) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1b22e44c889) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdc5b1360)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 103 [101, 119, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da344668c5)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0xeddd4254))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1be2fc5089f) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be36c6b89f)) (.fork (leaf 0x20220438861) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb6d66234)) (leaf 0x1822c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b01e03005c09006) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x106e0640a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xf61ac1d82b)) (.fork (leaf 0x15e2b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1aa2744a815) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd55a3344)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1c234467851)) (.fork (leaf 0xe21b435865) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x2102202402803004)) (.fork (leaf 0x14227448821) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x19e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc758723e)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1b23544c859)) (.fork (leaf 0xfa1ec3985b) (leaf 0x11161b434))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x14227c4e89b)) (.fork (leaf 0x17e2c45788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1e634c59873)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe619431843) (leaf 0x12789e)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 102 [104, 98, 118] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 64 [56, 48, 128] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 43, 75] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 24 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 10 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d636c6588b)) (.fork (leaf 0x390360680ca18822024) (leaf 0xea5cd252))) (.fork (.fork (leaf 0x820e41b835) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb2d5e2ba)) (leaf 0x1622bc56891)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x1e636c69893)) (.fork (leaf 0x1e61ec39863) (leaf 0x131832))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1422741081d)) (.fork (leaf 0x1622a453889) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x1da3ac728ad)) (.fork (leaf 0x16a2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd259d338)) (leaf 0x1822fc5d8af))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d61b43582b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x4e01c)) (.fork (leaf 0x14227c4c821) (leaf 0x15d6b3294)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1ea39452865)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xc357f2fc)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1f23646b8c9)) (.fork (leaf 0xee1cc33837) (leaf 0x134838))) (.fork (.fork (leaf 0xd212423809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d88b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdf5b736c)) (leaf 0x1ae33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 49 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 114 [122, 82, 50] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 13 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0x1f63cc758bb)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x116a2b)) (.fork (leaf 0x13224444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbbd702de)) (leaf 0x1e62ec598a3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ae34c63897)) (.fork (leaf 0x1ea1d439865) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xa611421803) (leaf 0xea1942a845)) (.fork (leaf 0x1762bc558a3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de3ac5786f)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xd8daa248)) (leaf 0x1c634c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1a233448851)) (.fork (leaf 0xe21bc3584f) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14620c11803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x1a224447889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xcad8e240)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0x1b632c4d85b)) (.fork (leaf 0xf61cc3585b) (leaf 0x114621440))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ba354668c5)) (.fork (leaf 0x1de2fc578ab) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1ba2744d81d) (leaf 0x145683504))) (.fork (.fork (leaf 0xda19431845) (leaf 0xe45c1380)) (leaf 0x1b633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 87 [85, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d636c668cb)) (.fork (leaf 0xda1a432825) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1fa3d479875)) (.fork (leaf 0x17a2844e81d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x1368bc))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1b235c6a8d3)) (leaf 0x1de2fc5782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1de1bc35867) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a29451825) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xcdd94242)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1de3446784f)) (.fork (leaf 0x1d21e434867) (leaf 0xf3de0258))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1d6394718c3)) (.fork (leaf 0x11e23445883) (leaf 0x125643274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x11d88a)) (leaf 0x16a2cc52895)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1d432855) (leaf 0x1338b6))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xf61cc2d853)) (.fork (leaf 0x1d62ec558a3) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1722844c889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xdbdb035e)) (leaf 0x1aa334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 50 [52, 54, 18] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(up h 122 [121, 126, 58] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 82 [81, 86, 18] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da374668cb)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xed5d3254))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2844f897) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x2022043c861) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb5d64234)) (leaf 0x1822c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x106605408))) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x7a0ec1682b)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xd4da2342)) (leaf 0x1fe2fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1a233c66891)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x6b056)) (.fork (leaf 0x1422744c821) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x19e2bc4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc658523e)) (leaf 0x17a2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b235464859)) (.fork (leaf 0x1021e42c839) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x1ea3545a895)) (.fork (leaf 0x1622bc5388f) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x1e638c69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xd619431843) (leaf 0xe0dba372)) (leaf 0x1b232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 102 [101, 110, 118] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 24 5 (by decide))⟩⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 13 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1d633c6588b)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe95cb252))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1ba3546689d)) (.fork (leaf 0x1021fc3b83f) (leaf 0x13783e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb1d5c2b6)) (leaf 0x1622bc568a9)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x1e635c69893)) (.fork (leaf 0x1e61ec3b873) (leaf 0x103e00260))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1171a7) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x16a2644a893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd1d9c244)) (leaf 0x1fa2f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x1d61bc3686b) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x7)) (.fork (leaf 0x14227c4e821) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239452865)) (.fork (leaf 0x19a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2c852094)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1c23646b899)) (.fork (leaf 0xfe1dc39867) (leaf 0x10e615266))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc4087f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d893) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xdedb624c)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 101 [103, 117, 69] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(bitC h 18 1 5 (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 114 [116, 82, 50] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0xd219c32849) (leaf 0x12b8a6))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be35c4f85f)) (.fork (leaf 0x18624c41803) (leaf 0x12163b272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb9d6c236)) (leaf 0x1e62d4598a3)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xea1cc32855) (leaf 0x10960b414))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0xd7da8248)) (leaf 0x19631c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1e234466891)) (.fork (leaf 0x10a16d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11620c05803)) (.fork (leaf 0x15629c51883) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac6586b)) (.fork (leaf 0x14224447889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfe1ec3583b) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x15e2ac5388f) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x7e0e41b827) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x144e82502))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe3dc037e)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 11 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 104 [102, 120, 72] (by decide))⟩,⟨(bitC h 53 0 4 (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 19] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1b633c658c3)) (.fork (leaf 0x1ca1a432825) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17a2744681d) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1021f43685d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x1da3ac728e3)) (leaf 0x3b85f0b015e2a84702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1b635c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16625449883) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x122814)) (leaf 0x1822f45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1de37c6784f)) (.fork (leaf 0xe21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x14227c4e899) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1e63ac718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1ea2e45a8a5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1ea1d432835) (leaf 0x10d613266))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xee1cc33863)) (.fork (leaf 0x1da2f4588ad) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1f63d4798e3)) (.fork (leaf 0x13e2744d893) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdcdb2362)) (leaf 0x1aa33462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 50 [52, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 103 [111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(up h 121 [122, 125, 113] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1ba3446688d)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xee5d5254))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fa3ec798db)) (.fork (leaf 0x17e27c4d897) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6b8cf)) (.fork (leaf 0x12622c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb7d68236)) (leaf 0x1822c456891)))) (.fork (.fork (.fork (.fork (leaf 0x104117) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10760740c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1622bc1882f)) (.fork (leaf 0x15e2b45582b) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13e2644b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xd5da4346)) (leaf 0x2023045e8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1c2344668c9)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844e821) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1de3ac718cb)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x1f63746d85b)) (.fork (leaf 0xfa1ec3583b) (leaf 0x111e1c436))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1da394568a5)) (.fork (leaf 0x17e2c45782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17a2744d895) (leaf 0x143856))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe2dbe24e)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 102 [104, 110, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [107, 103, 127] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 14 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x106a0b) (leaf 0x1ba344668cb)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14c691520)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ba3344e85d)) (.fork (leaf 0x2022043f841) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11a804)) (leaf 0x1622bc56831)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61cc31853) (leaf 0x105603262))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xda19416825)) (.fork (leaf 0x1622a452889) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x123816)) (leaf 0x1822fc5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d61bc3582b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x5b036)) (.fork (leaf 0x1822844f821) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19a2b44680d) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc4581300)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1f23646b899)) (.fork (leaf 0x1ee1dc33837) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xb212422809) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1ee3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdfdb836e)) (leaf 0x1151c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 2 (by decide)),(up h 102 [101, 104, 110] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0xe21a433829) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1be27c4781f) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x2023846c8d1)) (.fork (leaf 0x19224444809) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbcd722e2)) (leaf 0x1e62cc49833)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1ea1d439835) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xbe16c2784b)) (.fork (leaf 0x1762bc5588b) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1de33c5786f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd9dac248)) (leaf 0x1ca324628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ae354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x12222408809)) (.fork (leaf 0x16a2a4528a3) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcbd9031e)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1be35c678c7)) (leaf 0x1de2bc5588f))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1ba2844e895) (leaf 0x145e84506))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x1288a0)) (leaf 0x19e3346588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [73, 121, 25] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 7 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6334658c3)) (.fork (leaf 0xda1a432845) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2f45089d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1f61ec3583b) (leaf 0x13683c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1de3ac678cb)) (leaf 0x1de2bc5382f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1ae35469853)) (.fork (leaf 0xde1ac3382f) (leaf 0x130830))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x19222424809)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1a228448889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xcd593242)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910d) (leaf 0x1de37c688cf)) (.fork (leaf 0xf21a433829) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1922a444809) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11d80a)) (leaf 0x17a2d459835)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xf21d42a835) (leaf 0x133836))) (.fork (.fork (leaf 0xca15424845) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0xdbdb024a)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 50 [52, 54, 34] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 4 (by decide)),(up h 103 [104, 111, 119] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x19a32c6288d)) (.fork (leaf 0xee19c23827) (leaf 0xecdd2254))) (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4b88f) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6b89f)) (.fork (leaf 0x2022043c871) (leaf 0x138840))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb5563234)) (leaf 0x1622bc54831)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x106605262))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xee19c1b827)) (.fork (leaf 0x1d22e454889) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1aa2744c895) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd4da2246)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e2344678cd)) (.fork (leaf 0x1d61ec3582b) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x6a054)) (.fork (leaf 0x1c22844e899) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11f88e)) (leaf 0x17a2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1c23646a899)) (.fork (leaf 0x1021e434839) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xd214424809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622bc5582f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0x1e638c698b3)) (.fork (leaf 0x17627c4d88b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe0dba24c)) (leaf 0x1a232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 51 [59, 35, 19] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 79 [80, 75, 71] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 87 [88, 85, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(up h 121 [113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1b633c6588b)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1298a2))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1021fc3b85f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb155b2b4)) (leaf 0x2f8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1e635c698c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xea1541a815)) (.fork (leaf 0x1161a7) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a2644a893) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xd159b244)) (leaf 0x1fa2f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21a432829) (leaf 0xf75e725a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x85)) (.fork (leaf 0x1c22844f89d) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ca38c62865)) (.fork (leaf 0x15a2744888d) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e88c)) (leaf 0x1ea2d452835)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1c23646b8c9)) (.fork (leaf 0xf21dc33837) (leaf 0x10de14426))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x2023f44087d)) (.fork (leaf 0x1da2f45682d) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b627c4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x12689c)) (leaf 0x1ae32463847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 101 [103, 109, 69] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(bitC h 18 1 4 (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 108 [107, 112, 100] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0xf21a433865) (leaf 0x12b826))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1be27c4d81f) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x104121) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x14624c41803) (leaf 0x1398c2))) (.fork (.fork (leaf 0x109151) (leaf 0xb956b236)) (leaf 0x1e62ec5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0xfa1d439865) (leaf 0x10960b264))) (.fork (.fork (leaf 0x10210418821) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124898)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1c234466851)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0x17a0f41d835) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x12223c46889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x120890)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0b80f) (leaf 0x1be36c4d85b)) (.fork (leaf 0xfe1ec3585b) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x1de3ac578ab)) (.fork (leaf 0x1de2c45782f) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x13a26c4681d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe35bf37c)) (leaf 0x1d236464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 15 0 1 (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 104 [102, 112, 40] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 94] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 79] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1d63346584b)) (.fork (leaf 0x1ca1d434865) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc72875)) (.fork (leaf 0x17a2744a81d) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1021f43d86d) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b85f0b015e2984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1e635469893)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x13625449883) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0xcf597242)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1de33c6384f)) (.fork (leaf 0xe21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1e6394718a3)) (.fork (leaf 0x19a2444688b) (leaf 0x125e44486))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc05792f0)) (leaf 0x1722d452895)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1ea1d432855) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xea1cc32863)) (.fork (leaf 0x17a2b45582d) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdcdb224a)) (leaf 0x1ca354668c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 50 [52, 58, 114] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 103 [99, 119, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 33 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1da374688cd)) (.fork (leaf 0x398370680ce18823026) (leaf 0xeddd43a6))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6789f)) (.fork (leaf 0x20220438841) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe214427811) (leaf 0x11b806)) (leaf 0x1e22c4568a9)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x107607262))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x1622b41882d)) (.fork (leaf 0x1d62bc568ab) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1da3345686d)) (.fork (leaf 0x1aa2d44a815) (leaf 0x140850))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd5da4246)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e234467851)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844e821) (leaf 0x1616bb574)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc758730c)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1ba36c6585b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x111e1c268))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe619431823) (leaf 0xe25bd24e)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 102 [104, 110, 118] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 17 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(prev h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x104a07) (leaf 0x1a2334658c5)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xeadce252))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fa3746689d)) (.fork (leaf 0x2022043f879) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1e22c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba3646a895)) (.fork (leaf 0x1e61ec39853) (leaf 0x1318b2))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22a453889) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1aa2744a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd2d9e33a)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x4f01e)) (.fork (leaf 0x14227c48821) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1ca31452865)) (.fork (leaf 0x19a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xc3d802fe)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0x1b235c64859)) (.fork (leaf 0xfe1dc33837) (leaf 0x1348b8))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1da3345688d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1ee3cc718b3)) (.fork (leaf 0x1b62744d88b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdfdb824c)) (leaf 0x38c398670c818e30843046))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 1 (by decide)),(up h 102 [101, 104, 98] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 5 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 121 [123, 113, 89] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 13 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xe21a433849) (leaf 0xf15db256))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0x1f63cc7587b)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x2023846e8a1)) (.fork (leaf 0x15224444809) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbc5712e0)) (leaf 0x1e62ec59893)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ee37c6b897)) (.fork (leaf 0xea1cc2a835) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xde19c27847)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1fe3bc678af)) (.fork (leaf 0x1722644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd95ab248)) (leaf 0x388690ca18c31061842))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21bc3384f) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x18620c21803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x14224446889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0xcb58f240)) (leaf 0x1822f45d89d)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1f81f) (leaf 0x1f636c4d85b)) (.fork (leaf 0xf61cc3583b) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x17e2bc5582f) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0x1f23d4798d5)) (.fork (leaf 0x17a2844e895) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x128820)) (leaf 0x1d633c668cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 112 [110, 128, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 119 [127, 103, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [31, 47, 79] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 87 [85, 95, 23] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b63346588b)) (.fork (leaf 0x1ca1b434865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x13a2544681d) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x102a03) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1ea3cc6a8d3)) (leaf 0x1de2bc4782f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1b635469893)) (.fork (leaf 0xfe1bc3584f) (leaf 0x101dfc260))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x13a2340e80d)) (.fork (leaf 0x16a2b4548a5) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x340580a012223846010) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xce595242)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x19e32c6384f)) (.fork (leaf 0x1d21a433849) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x2023f47d8bd)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1d6394718a3)) (.fork (leaf 0x13623445883) (leaf 0x125643484))) (.fork (.fork (leaf 0xb215429815) (leaf 0xbf57723a)) (leaf 0x16a2cc52835)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1d432835) (leaf 0x10c611266))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x20238440861)) (.fork (leaf 0x1d62ec5588b) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1f63dc7a8f3)) (.fork (leaf 0x1b22844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0xdc5b124a)) (leaf 0x1ca334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 50 [52, 54, 114] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 59] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 103 [101, 99, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 93] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 4 3 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(up h 121 [122, 123, 125] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(inc h 12 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ba3346588d)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xed5d33a4))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0x2023e4748b9)) (.fork (leaf 0x17e2844f88f) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x2022043c841) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc214427811) (leaf 0xb6565234)) (leaf 0x1e22c457891)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x106e06262))) (.fork (.fork (leaf 0x10613f) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1762bc568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1da394668ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13866927e))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd55a3246)) (leaf 0x17e2bc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1a233c66851)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x79072)) (.fork (leaf 0x1822844e891) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x15e27c4788b) (leaf 0x12be50278))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xc6d8623e)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f23646a899)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11161b268))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x1be35c4f897)) (.fork (leaf 0x1de2c4578a7) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1e638c59873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xd619431823) (leaf 0x12781e)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 102 [101, 110, 70] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 17 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 95 [87, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1d636c658c3)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3545a875)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ba3546685d)) (.fork (leaf 0x1021fc2f83f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb255d2b8)) (leaf 0x1822c4578ad)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x1e635c69853)) (.fork (leaf 0x1e61dc39853) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1aa2644a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xd1d9c336)) (leaf 0x17a2b44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1d61b435863) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x87)) (.fork (leaf 0x1822844f899) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1da39452865)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xc357f23c)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1c23646b859)) (.fork (leaf 0xfe1dc39837) (leaf 0x10e615428))) (.fork (.fork (leaf 0xb212423809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1f63dc798b3)) (.fork (leaf 0x1b62744d893) (leaf 0x142854))) (.fork (.fork (leaf 0x10218428821) (leaf 0xdf5b724c)) (leaf 0x1ae31c61847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 101 [97, 109, 117] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 9 5 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(up h 121 [123, 125, 89] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x1f63cc758db)) (.fork (leaf 0x13e25c4781f) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be33c4f85f)) (.fork (leaf 0x18628c41803) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xba56d236)) (leaf 0x1e62d459893)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3646b897)) (.fork (leaf 0xea1cc32835) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x9611421803) (leaf 0x20230440841)) (.fork (leaf 0x1d62b45588b) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1de3ac678af)) (.fork (leaf 0x13225c4a889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x10c15d) (leaf 0xd85a9248)) (leaf 0x1c632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e234466851)) (.fork (leaf 0xe21bc35867) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x12620c09803)) (.fork (leaf 0x16629c51883) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1d638c6586b)) (.fork (leaf 0x16224447889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xca58d240)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11462126a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1f63cc5d8b3)) (.fork (leaf 0x17e2bc5588f) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17a2744d81d) (leaf 0x145683286))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe45c124e)) (leaf 0x19e334658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(bitC h 45 0 5 (by decide)),(inc h 11 4 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d633c658c3)) (.fork (leaf 0xda19422825) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a8cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x117e2844e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x1f63cc758e3)) (leaf 0x3b8580af1542984702e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1de1bc3384f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xba1540e815)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x2542a83502e0580ac1100a) (leaf 0x1e23b4758e5)) (.fork (leaf 0x16626c49883) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x122894)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1de33c4784f)) (.fork (leaf 0xf21a432849) (leaf 0x12d82a))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4e891) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1e63ac718a3)) (.fork (leaf 0x19a2744688b) (leaf 0x126645488))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1ea2f45a835)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1b235c6a899)) (.fork (leaf 0x1ea1d42a835) (leaf 0x10d613424))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0x2023c440871)) (.fork (leaf 0x17a2c45682d) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x1f63d479873)) (.fork (leaf 0x13e2744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10115f) (leaf 0xdd5b324a)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 50 [54, 34, 18] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 5, 53, 85] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 33 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 0 (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1da3446688d)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x820e41a829) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x13e26c4b81f) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x240280300400420700c010) (leaf 0x1be35c6789f)) (.fork (leaf 0x14622c41803) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xb8569236)) (leaf 0x1e22c456891)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0xf21d439865) (leaf 0x1328b4))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x720dc1a833)) (.fork (leaf 0x1762b4558a3) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2644b893) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd65a5348)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1a233464851)) (.fork (leaf 0xe21b43282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x640a813024043084)) (.fork (leaf 0x14e29451883) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac7186b)) (.fork (leaf 0x15e27c4780f) (leaf 0x12de54278))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc8589310)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ba36c4d85b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x1622bc568ab)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x1438d6))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe2dbe37a)) (leaf 0x1b234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 102 [104, 118, 70] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 16 [14, 12, 8, 32, 48, 80] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 109 [110, 77, 45] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 14 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ba334658c5)) (.fork (leaf 0xee1a433847) (leaf 0x12a824))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x2022043e879) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4561234)) (leaf 0x1822c4578a9)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61cc29833) (leaf 0x105e04262))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x15a29416825)) (.fork (leaf 0x1d22a452889) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16a25449815) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x123896)) (leaf 0x17e2ec5789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1a233c668c9)) (.fork (leaf 0x1d61ac3184b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x6604c)) (.fork (leaf 0x1c22844f821) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x15e2444788b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc4d82302)) (leaf 0x17e2f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1f23646b859)) (.fork (leaf 0x1021e43b869) (leaf 0x110619268))) (.fork (.fork (leaf 0xd212422809) (leaf 0x1be33c4f88f)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1f63cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe05b924c)) (leaf 0x1181c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 102 [101, 98, 110] (by decide))⟩,⟨(up h 51 [52, 59, 35] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 13 6 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x1a233c658c7)) (.fork (leaf 0x1d21c434867) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x102139) (leaf 0x1f63cc6d87b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x202384688a1)) (.fork (leaf 0x15226444809) (leaf 0x13a844))) (.fork (.fork (leaf 0xe615429813) (leaf 0xbd5732e4)) (leaf 0x17a2e45a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xf21d432855) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xca12422843) (leaf 0x1a233c2884f)) (.fork (leaf 0x1d62ec578ab) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422644a889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x12581a)) (leaf 0x1aa334628c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xfe1bc35867) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1322240c809)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a224446889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x121812)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1a233c668cb)) (leaf 0x15e2ac4782f))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1422744a81d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xe5dc4250)) (leaf 0x19e3346584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(up h 103 [104, 101, 99] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(bitC h 27 0 0 (by decide)),(up h 125 [121, 109, 61] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 3 6 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x24e04985ab14c5080e45e82031185135e16987350d0219e226ac15b084912f639a84b9941a27b2258c7290e5a117a255c26f03a20982254c2d30d021ac433c44a7838a098a252ca2d0947280c4d48a4889431e243c88a72892f2964047849584de0392248c86510be0ae223aca5f0aae219441b445f9196117a239c34106860ac2228c4511152117e46782b888b7187452c445792d21c3222ac87d11020aca229c85714c1114653188a5042e22a219fc339066a0ac219ec33f067a0ac2227ceeb1df50e2e1c58d3c88870e2c69d4441871634e221ec38b1a6d108e1c58d3485c70b8c626442185c6312a20fc2e3189110461718c46881f0b8c6224313862630fa201c31318790fde1898c3a87eb0c4c61c43f3862630da198c33118390fc61988c1a87b30cc460c43d78662305a1eac33118290f4e0058c0c86a30d445dd43cb86a22ee21e4c351176d0f1e1a88bb4878b0c445d64107820e2e5a1e0c10717290cce1998b84877b0ccc5c1434986922dda183c34916e90bf65b382fd060e2d621ddc2fd16a90ede52b87da876b295c34840a994aa02a204bca51012d00fe528803e807b294401e43958e262b8438843918bce28f43ba438f8e2a1a1c36e438b9a620004699438990e221d45394385929a253c15943838dba2b5c36d437f971a2e3c04ac5a9012a298a1a5c5b514c90cc660882d318250c4e6198c3502bb057452e4309983e2a7c6104303989e1ab462842e398820b5c62142e197fa2fec5e88a9917a5002e0058bf717cd002e1bf838306a22ef41888baf06962e6c1998b8b06620b8c181830906260b840058ef91dee2c6a005c00b16510b861708b3686270c4c5a0430986122d3a181c30316bd0b8e1718b6e86630cc45be4383977e2f3a1bfc3510622041c5f18be517a22f4c5df8bcb17762eb45ca8b8d15222e3a17ec2fd16860af45a242fd85fa2d1a1a8cbb105aa2eca188c10706962e62083c35106fe0c4418382fd16d22dac5b18b5716b22d4c5a3810716890dfe1a48b7886a30ccc5c3434b86960d241988b7a86970ccc5c4434996e2000c5b9433396fe0b245c0433185c60c445b642e386060b8c5ae430386120c0c5a6430986260c2459f431386260cc477b8ef516310cc60058b2686270b8459a431185c60c1c5ad42e386060b8c5a5430386120c0c59e430986120c4477a8ef3162d0c460058b2486130b84599430785c60bf45a442e386060b8c59d430386060c1c7798ef116290c1e0058b2286070b8459842fd85c62ce417e83031dde3bb4588430380162c7a17ec2e116590b8e17182fd1de23bbc58942fd80162c82171cb2f05c32954595400b94a22c72004c00915aa002a16fc00915a6002a16ec00915a2002a16dc009159e002a16cc009158e002a003c009156e002a002c0051506001a16bc0051502001a16ac00514fe001a001c00514fa001a000c00114f6000a169c00114f2000a164c00114ee000a15ec00114ea000a15cca5714a629ba15bca5514a229b2159ca5314ae29aa158ca5114aa29a2157ca4d00150ab6525800a8557291c00542a9944e002a151ca2500150a86511800a853b28840054299943e002a149c9c100150a3e4df800a851724fc005427d927a002a128c7f3000d09363f8800684771fbc00342318fda001a10bc7eb000d08563f4800684231f9c00342038fca001a100c7e3000d07f63f0800683c31ee400141df8f6a000a0ebc7b1000506e63d6800a836f1a8c00341b58d42001a0d3c69f000d068e34e800683331a6c00341898d32001a0bec697000d05de33a800282e319cc001416d8ce2000a0b4c66f0005059e2e4800682cb171c00341638b8a001a0b0c5c3000d057e2df8006829b16f4003413b8b76001a09bc5b9000d04d62db8006825f163c001411d8b1a000a08dc589000504662c28006822f160c00341158b02001a089c57f000d04462be8006821f15ec003410d8af2001a085c575000d04262b98006820f15140014105800e150c0024103800e15040024101800e14fc00240ff800e14f400240fd800e14ec00240fb800e14e400240f9800614dc00040f7800614d400040f5800614cc00040f3800614c400040f1800614bc00040ef800614b400040ed801214a400540dd8012149400540d78012148c00540d58012147c00540d38012146c00540d18a2e0022067c5150011033628980088197144400440c789ca0022061c4e3001103062708008817f137c00440bd87aa002205dc3d3001102e61708004816f0b7c00240b585ba0012059c2d9000902c616b8004814f0adc00040a385620022050c2ad0011027e15580088137058c002407982be001203bc137000101d6061800480e703040024071817e0012037c0bd000901b605d800480d702e40024069816e0012033c0b500090196059800480c702c4002406180ee000202fc07300010176037800480b701b4002405980d6001202ac0690009014e0338004809f0194002404d80c20012023c05f0009011602e8004805f00bc000402d805a0002015c02b000100a60028029000d009e0028027000d00960028025000d008e0028023000d00860028021000d007e002801f000d005e00080170005005600080150005004e000801300050046000801100050036000800d0005003e52e8a6707ba12dc53384d90396299c2548ac50949) (q (ReplayFast.packedGroup 6 0x14ac0a58a5d038a07dc26481ea8b1b29643c185d10c2d160e52f81fd040220c2290c58d0c661e9c52e81c504b502be2f785fd015e133e56e864684971e0c12542a78bda17ec32242a594be12443fd883484971ad40d1c6d903461b5a120ceb9099e3aea054c1610151034635a8a39131102be2f785fd0c8902a629082b8803b296c006801f069602a4057801d054e299449a80d10196025c01a8a5f0066296401b8003057a090428080d08483267c3558a3b0afa1e9c12582410ae616ec29885bd0f1e16dc38386db02960a940f8457d94be00d40198a5914761aac4cf8037005a16a42da40d194b60d2c5328935006a297c0198a59006e00b401780030c4e15f43178003006e00d40198a5914be296c1a58a65126a00bc016862701a21e9c488891b0b0a183444b85828c5f18bc2984633926e15b42b9463194c2120418c46098c122962317c79704ba07fc52e4583933e1aac36c85b70b05189e5328935069615f430ec25f1562096a2beca6514b21e0c2e885450d4e139422d89111236225c328864d0af918662e68590834f06d40d386d48c1f337c28a460d923a242c1cc44e594b213942a2891d0731182629185450a7614c2290ca5f0a4208ec41846078bba1fe430b883502be12422fccec109ba3b0a1b4c36715720da228ac0ab19fe33ec6898d111a42347c6978d2d0716110c6a88d4d1ac2357c6b78d6d1afa33dc6bd8d911a1a36346798da71a3a368c6848dbd1a5636e468d84411baa34a46a48de9087a35746ff8d451ad6384c6ad8d791c4635a46c48e311aee367c71e8d851b6a39246cd8dd11caa36c46f28e631b9a37ec7388de11c1e39fc6fb8e1f1d16382c7178e971c3638ec7508e2d1c8e3aac71c8e531c8a397c7288e6d1cb639ec7348e871cf23a547428e9f1d263aa474e8eb71d4e3afc75985148a43058429045db843e29c22ebc6ab136e17264c38b0f1309171e38b871b14e5170e16d85c28b8b39d421c8e768b8711a421884770925170637486f70db1132e75c84cb1d7516fe42d8ae110b116ae4dd8a4e8a6b297c4198aff1061079646e8a7281573b2416e8eca813314d452c409783ca16ac15e8033006e00d452f8a59012a296c120824b01960d2c001801f001a14044cf8a3b012e07942898a5e812f29841e180a9015602bc00c801d01320a9c04b8a930f4e1aac2b985bb0a621e3c2de85b70e0e1b6c0a581ef054b027c0fb82a48b7b00d40198a59006e14c43ca878d0d561e9c5328a5f133e000c15e800d1312253c1c2853d0b9a15fc2c8861b13b6193432982030af60ae436d817d0e2116ee2b986ab14ca267c488891b0b0a1b6437789890b0622541c245738ae6296a2dcc17d03121b522d5c035005a00cc01b8a5f14b2025452d81e50b56144c28086ab1476267c530834b078616d62da89890b6e1b642968a5c8b6f296c37786eb0ae516d653280350d56297c4cf803314b200dc001802d057a00344a783850a7a17342c8873d04c61e5c298845b0db2244448d86510c9a15ea2d5c1e514b60d2c0198a59012a16ac0198a5914b60d2c49b858c8b5729841e185a994ca00cc52c80350f0600dc2e8845b0c9a194452f85451236244400182bd14821a9c3cf87750e7214f42be458f933e1fec35a89848b1b296c2b685708b17209441588548aef1cec39c82b283cb296c0198a59012a297c01b802d03ca242c272858a83cb296c0198a59012a00dc016858d0066296404a801f001a296c1a5857714c202a405580190132025c1e181e501a200d452f8037000600bc488891d12360e6419d87a7133e1aac2c286d90e2e15ec2c1864d0dde19022c6c5450b1714c43cb825d0b13071452e453d912a14f22c2ca5b0bea180c322458394ca1c5c38d857b0a52230c46e8a730b0328cc527457f8522297228bc2d11179079652d803314b2025452f8037005a079448584e50a2d07962bb8a6114b60d2c0198a59012a00d452f8037000600b401781e507861e0c2e8854508b6244448a891d123619443268a6307320cec353857c8a2f145c298457d8af6267c36c457b94ca1c6c38a85290af3080c15c457794b624dc1a5803314b200b42b6857103ca1e9c2b9457594be218c4d188348ae718fc57486408ae3296c3cf85d10c7d14567638ebd0a29151e74789ab1d2114c62988a588a8b29643c185d10c2902b600d80ac8a87077412d45239216148a2a0c6ab131914fe0b486d68a6b14bc29a84ff8f0613fa29ec893056514ee3cb81d104b914e63848aef0e1514de430886314e513d627a8a5e8a6b296412f8a5b0a671e5c298c61515d2184a297c91d12160e6a0f2c25b03ca097a296c797094d14ae36b8aef0da905c60b882b28a53286450d8a728a4f1f54428452588322ae420d4523922a247453183370731148610b82b88a130b14284451f94ca231458588be8a3b094415c451b94c2214c57f885089cb29643c184e48a2f1e5c12f445188a2298a28acecf1d8a3b5c7668ee11daa3ba476f8ee7089d144e28085050a23267c355850d936e0c6e3fd8984862f298418d8abb062d142e522880513090c6e18d8a6089cf0b74273450994c621fc48a845f0f9a22aa283c7830d6a138227fc4e514b2296c1cd85d1123a185227ac7f709e31efc41944e594b2242c2ee861489c70e9453844e18ab2267c36b44df94c20ae424887d110b1) (ReplayFast.packedGroup 6 0x1bac36c411b8b7218dc33b86610a56298424783191cce0b446ab8e991dc637b453280951c6a33bc6cb8d051da2297c2a38d7f1b56320c6b18d711a2e15cc09a811b0572331466a86711c5202a435582311c0a181c36c8e770e2e1c6c3798d2518e231d46448ca5197a334467681710b7218dc69282311cee38a47338e991dc637b45328cef1a0a3b4452f85471afe36ac6b884dd0a523b0416f8a2b070a3b6c2518a491c9a32bc4e58a0513fe280430e814b038a32dc64d8eb903d6395c6ec8287199a327c10f822103ea33a46598a7119b633242e1843119c6337c7418983092610b440283f91c2e19ca0b8cec3118e223c43f88970a7a05c470b8a631bb20e64341816d0d0a1a0472683a91cae326c6578edb0996132464f861d038a32dc0f58cb3050e333410f822103ea07e46648ce914e2336c6728cdf0b8610c47418493085a14541fc8d3e8a87014c01a802d005600cc01b8a5b00aa000c01782bd0a86296452f86770a56025453085db0cee14ac532809514c22b8c2f78911123617f430680af14c619bc321833b02360ae42da86ab070a1b6438b871b0a52160453982dd11b2231c3e987cf06320acc23d84d70d0a132430e81c503d20a1c31645db81521aac36c87170e3618ac5328a59012a19dc52f85830a3e046c303862314be286c50c838514e60b7c5158a4909462624502861d029607142e182870bb607aa311c8c70a7a05a430e82910c461c22315c2b9026a168c2d0851f14c60b4430e814b038a0c64143825d08f609c453884c30c5519ce69f85148ce317bc2fe86428cc31bbc37e86d88c57087c0f546238c4618ac30b460790da181a316c27114e1139652d85a9054a298452f83bf09ca267c01a802d0066296401b86770b571aac0d144e5806a00b40158033006e297c52d802f00aa000c15e899f14ca296433b8531122a298c306833b1236244427285b10d561b6438b871b0a52230c46e8a730f4a15cc377858089cb296433b8531122a298c306833b14ca246c4888a610572139435586d90e2e1c6c29485aa89cb0ae452c86770a5614c448a8a630c1a0cec532891b12221aac36c87170e3615ec2d984e50ce218b4330467194ca14a4530858114e6236446382d10f9e0c64159848d02d21c22331c8d914e51986312845a89cb188c315845a87870a94530802d0066296401a8677005600dc52f8055000600bc15e86a70786296c2d483bf09ca14864cf81a289cb297c4cf879f14b2174433782b914ca1a9c33b8a5f0db21c5c38d86610b1a02a42c1865309ca198c29444e5918e224c26743c3854a2984016803314b200d433b802b006e297c02a8003005e0af41e183bf14ca296c29884e50ba2244448d889708b61944326899f0a4119be09a815f0c89198e16f8a2f1492272c3ba46618cee1a9c36c871715c6244448d860d14c60cec29045b99d460b6c75245218f3e29943538a6103461b6415c871b0a5214842d5c48f06320b4446388d9136a29ca290ca650a52148453988d9118e1f3c2674521946a293a152c02d0066296401a8677006e00bc2d58a5f14b2000c52d852114be29644cf86a703461b6438b871b14be15b42d4879f0ba219bc15c8a650fa219c44dd82a51222246c306852914e6225c3394521933e15b429087150b7218744db8291052e1c2a290c521136e16a45328a5f0ada19822d5c03314b200b42d5867514b600d452f803314b200dc0018a650d220a4414b86330b6226dc4cf85a90ada198c3304691805a16ac30e46778f0619d63cb86670a5914862d481350a4119ce46c88c68ce315b42d4879f0ba21984337c13502be192a333cab304b9198e38a85b90e15198615c84910fa21fec42e45ab806a297c0198a59006e000c01787830d4e296c2d4854509ca1e7c2e88911122a246c22d8a6314ca1944326833b133e068c36c82b90e361f4429488c711b229cc0048a350b5514760a6851c8c0f194c4a0453b8f060a442964097812e198227fc7830a75026615c87c51159025e52e801d005e00b452f8035057a000c01980370132267c04b44f58a6a297c2d1859b09ea1f1427f82b905661c5435286da89ff14d452f85a309fd025e04b834b14b2187452d856d0c0e0a5c2b94607925e299227fc59b09ea1f14159867b0571025e52c8a5f0a5e1e0c35380970346298c30381ff87362b041cb4099805e00b4019803714be007404c8a590a5e13fc0ff8a5c8cc3007402a802f00560c5a1a5c34b14b518f66e98de88c731aac4db87fb0b9114ce75c84cd1d7507fe52c81ff14b614cc12e46379c7e0b6472045fb936e26322f6cec50c4d13fe0178033006e297c00e8a5909fd025e3c1853514be13d43e285a30b36025a267c7830ba228e435a85770ee9025e15982b90d5e068a00ec0350066296401b8003057a296c00e85a9012e16a41a582a7015e140451d862e854f17b42fd84cf054d18be3558a5f133e1b640d185b70152262428f83850b06164c15c40ab81563b3a313c0ab1d990da61b48a628b5324d4532409794be267c52d802d012e1e7c2a1c7a70c39025e01b803314b600740018035005a025c52c834b015e1aac15381a3015216a428f41e18f3e1e9c2a18a5c82e307840b845bd899e1912118ca5f0462093441845b58dca1bd436c45a994b20d2c05785830572057c2d085a314c6163430e87a7054e))) (q (q (ReplayFast.packedGroup 6 0x7604b84fd00a6320c01a8c5d005a313c0278bfb07a60cc45df802b16c20bf41a48333020e0f141a88bcb00662f445ef8a5906fe2e4c5d483cb178e2f6c5fa8c0907e230c418982e318b631b401b8b5307762d9418383bd17222e941e48bc317ae2fcc60283d9185e100c2108c5918d2320464a801d173a2e841e38bc117aa2fbc60083d718560fdc20f8c5718ca31fc6488cad012e032c52f8055005e0af452d85a9015e1e343c78795195e144c65f8a610a021aac51d85b5071a0dec1c383b91c2e29945f38e6717d62ffc1ea8c2707ea104462a8c6118f632346548cbb19ae090438a83c30db60acc29e817d0b9a16cc153857d0f4e1914329857f0e2226e44d783190a52145a120ca5d0c6e16e46f68a651b82389c04b8a3b1da6297c01a86ab0b6a3a0c0198a590f06144c6cb87951dba1e5c681878f195e1e346928cef1c6a3ab477185471afe01546d580531906008c6b18037000600bc6b8802d057a14ec29681c50bf231c414b8c9918ea345c6518c89196e327c6698cb319da333c67f8ce91a2633ec6908d111a5e347c1c58d2d0886354c1208a650d561e342c285f50c0616cc3218385131226bc377829d0db509061b585b10b66331415c82b3070a33242c182311c9a26246728d571cee26e44da89af19ee358474c8d0d1ade34746be8d2b1b2211046d38d4f1b7a357c6e98d6d1af636346d18db91b9e37ac6ff82410a52194c29488b710da2502120c2a110fe22c45318dd91c0a181c1208de51c2629cc6fd8e231c1e38c470f8e3d1c5e392471d8e551c8e394c7328e711cfe3a2c74b8ea11d563ad475f8ec701563b5c7708ee9089e3b9c76f8ed50c4e3b1475e8eb11d523a7c74a8e871cf639b472f8e570d061f1c4fc895c86d700cc52c80350f0600b429682971a2e1e3c0e28c990a7631c46f68a65012e28ec7698a5f0d5616d474185131b2e29843ca8edd195e1e346928cef0f2e38d42a38c5d1afe01546d580531906008c6b180370006313c0178d7100560af4153853f1c9a26244dc89af0b6e3a6418c86db05a2052c6ab851f183e117c61183f3081e314c62f8c73190e32746588ccb19ca15e41b58683056614f42e688bd0b7619121b5c5b90c6e380c53182411bb217e47138d031cae171426481ef06d608842848cdb1a82183a057c035006e16ac52e8053190600d462e802d189e013c5fd83d306622efc0158b6105fa0d241998107078a0d445e5803317a22f7c52c837f17262ea41e58bc717b62fd460483f118620c4c1718c5b18da00dc5a983bb16ca0c1c1de8b91174a0f245e18bd717e630141ec8c2f0806108462c8c691902325400e8b9d17420f1c5e08bd517de30041eb8c2b07ee107c62b8c6518fe324465682bd005e015452f809714b602bc2d48a650a021aac51d86d90dda1bc437985730a862622057cc7118f232346548cc10b52144c6cb80cb1b56000c0118d710a021aac51d86d9071a0dec1c384ef1c2e389c6e08edb14ca2f9c7338beb17fe0f5461383f5082231546308c751912329465e8cd70bf214cc3d386eb13120e142d9857d015e18ba299c6370b72296452f86ab0b6a133c6778ded14ca1b6438b8d250e363b4c741852b1a0a38d47568ee30a8e31746bf8d631a2e0a7429880a9023a18bc7028c9b0b6216cc64f8cc505720acc1c28cb919a2160c11886810d061a147268989199a33b46ab8e77195e395c60f89b919d233fc659853318463a6467d8d1319920fcc6888d2119ca103c68f8d2f19ee314c696838b1a1a317c2218d1d18e6354c6958c871ac2110464e8d6f1a9e32c46be8d5f198e36446b68ce11b4e35ec6798dbd1b1a34246e98da31a3636e46948dcf087a37ac6a58dff1aba384c6b58e231af238c46c48e3d1b3e39246da8e551b96398c6f38e711bf639fc7078e8b1c3e3a5c7178ea11c763aac7238eb51ca63afc72f8ec71cda02ac73d8ed71d0e3b8474a8ee91d3e113c7548ee71d623b7c75e85ed1da90a8653289f5118e0a844698a728b77194c294457991c2236c15c453f94ca0af400683850b9a225432286190c9a276c2bc429d8d5616d45328911123616ec29485b10b660ae429f82b3070a207440f816d13d626244f988b1117226d43fa829d14e5133e3cf84ce8b6b200c4a689828a8716cc1c2453f85660e1435889828a5f230453243f9900620ca04bca5d0056025c017805507f20c5a28acc89193d13d666c822119b50fe60198037012e296c0178a5914be14bc01680350cee14c400182bd133e13d453181ff07f216aa272c8c715ce2302251c8ad14c5047608e816d05650fe652f8a590ff2174c41a86170c9a12421e1c7150d4a19ec36d4097812e2972152c4c103dd05de0bb853e82e31abc08dc6830cf1025e52f899f0066296401680350cee00dc2d584e50056013c04b83c314b616a41528a61005a00cc52c80350cee014c6418c5d189e2fec1e98331177e2d8417e83490666041c1e2835117962f445ef837f17262ea41e58bc717b62fd460483f118620c4c1718c5b18da00dc5a983bb16ca0c1c1de8b91174a0f245e18bd717e630141ec8c2f0806108462c8c69190232545ce8ba1078e2f045ea8bef18020f5c61583f7083e315c6328c7f192232b402a8003004600bc15e83bf07722f9c5f58bff07aa309c1fa841118aa318463d8c8d195233042a1811b0df2) (ReplayFast.packedGroup 6 0x1a7c6b443f58d3a35da1c5c38b07ea1bdc69043f58d4234ba1ebc44307ae1bdc68f43d78d4234b21e3c441078e1bdc68e43c78d4234aa1dec43d077a1bdc68d43bd8d4234a21ddc3bb083e0f2461483f687770c0c62b437f86fe10441fa83d718490dfe1818c54860f0f1c34b837f077a0c1c1dd86a28d93298452f8491057220e40fe84528cdb15242be82b30ad219b20aac4b7099a1324364413985a606040aa8138903f09b40a481ee8e4b0eac39248198756298c50387248b230b242cb8590902f0b7c5158a488d230b24041807a8637267c18d466b8ce626242478a60827f0b4c1f0813f027118ce38c86908b0b0b242e6866a8287086c0a185850b05185e15e866c82370b4c08d4241886e09022c0c2d302fe055c09c400980121602065ca590baa032a2c5c58b14c1146650e84d514b913ce3198a5a892709bc253443b88f60b6c21d83230925121e2438009077e13cc28c445b94b2185c571845a82d709745538260828b0b5c21b8151035605140b5466f8cde296a101c20314c916fe2df8a60818b0b5406247af800e1eba1b1c36314c51eee00087ba90170b74514480190a22982287c2df0a1d03960728a588c2b185452c46138c2629623fac61714b1172e16a85ca8fe722ac53147f1918a29923f7c8c714c91fb64538a62814b0d2c52a80a48577000415d47eb9152298a2c3c0030b0d1fa641d8a5e8fcf20e452f47e590b629823f1c85314c11f8642a8a608fbf0b4c09c436186c2298a1b2c36514c50d9e1b38a628fbb0b2403d40e981d22962070c0e114b1038e0718a5881cf039c52c4031857a00c2172c00505c91f6e16b816a8fa70b6c24943b582ba0ed233cc2d30cf1083e1078a5c841b083452e42b5800e0ad2109c21314b90c5618a8a608f7b20c452f47b99066297a3dbc2df14911ed641b8a5e8f67230c53247b1917a2992322c64514b51eb616485908c93192452d463f8c7e296a323c64714b519063208a5a8c87190c52d47ab80121462365c6ab133e1b6a2aec71b13461b6a1ecc55d14bd0f261ec86cb180a301c1708be717da2f5c1e445799c0615e470247a985d20bc415847a7875e240c1cd458d94b215642c647a199061c74642476b94c224ac3fc885887cf0f9c158476391c6239c539476193122c044c046a38d462d9201bc0371d7d1d4601b8ebc86ff0dfc5c846978d2e2e823a3ca630f96245c4524743906a297a39ec1cf0d291cbe74c848f1d351cb60f68aa103e11ca6245847b14e11c9653183af14be1c2e3e588ac8d2b0b2419c86948dfb380c4688e048df31e7c2b087128def345c14b8d148deb33a46628ccc8de336ac4338dac8ddb25bc4b989ec8dd32874166842e8dcb056c21646d394ba084c105842d00ce150a368c9990ce51b3e50189fd14e5167e2ce859f0b32298c52c83ab01c11b3646688c914e51b264f8887f14c51b1652e821904250e861d283b9074105ce244817308cd1ade40485511065152635886b705650a5e14b8a5c87a709d412e43c182f609721b9c14b05410cc61b988d114c50c6618c8a6086271b1436382b286230af42a443098d821aec15942e39b560cbc6d6400b86121b241718313066630c4198800b177e0f045e383d305c22f6a005c3d305c20c445ef8bf50016303a364c30318b50c266378c6d0d920c2462e46c9866630b4201842107e30c0c62c433387e21b343648bf506660c445f046cd98161b2e3648bf117cd1b261998bdd07932efc1a4c2fd17850cce17e83c117910bf61e486c90d960ccc1a486a305f91b2e1bf8b928d931a5c5d146a394b62d8c2b78b608d43348c0038d248d3f358c0028d648d3b35c452f869d1ae20bbc6b9469d94c21ffc6b945a994b638cc2d48e348d373a3c14e8e9087973b6c16f8edc86a33b8c0048ee486230f045e683510d2e0c445d543c187961a6c1bf83c08d371a5c5d3437f971a0dfc52c8091171d1a6653286991aae0b446aa469994c235543ec8d568417082c52e4697973a0d2c5cf466997f62ff4334866505711a56043807a84e7340c1398d048d27297c2ac890b0a691a462a986de8d0b244c4878a728ceb28ac4ce89828ce7262458189828ce3250c4cc89868cdb173c2a685488cd7222c2cd85908c5f1a4c49c87dc8c5b17342e782b28c571fec4cb89868c4f219c52f443f9cea10fc73b46238e1a062430dc1190571183e52d814d02ca1902301c8a314c5062638481890e190f1652e8153078901fe164860300fe01ea301c06300ce07aa2fec98315e6262a2fac79f0c7d17be4a289470565176e3fd8a5e8b77296c32181370b6f193c15c41c9838e072415845ab8c3629622c2ca9303dd160e10d814303e1130e261821f03d915f640788150565151e23683e50829150e21a8437056d0c76530831d0a7f16a452d453390de21e415c452d94c61f2c4818885140e142228eca6311522bec455413794b6190c09b863e8a2f09741328ab50ee914264528a6289972994463851d11790f1610d8212871b087415b437b811e03821b5c8e511d20ae2153c9971006260a150c1eb151a07ba14ec9a114bd09060a28524820f19ac3368a728197166c30a40978e5e1cb4539402f90020aca00ec09714be0154017802b003a144c18b40af8ba623f201bceb91d76132c5078a62806b32bc3a3875313d9007652f899f003900ce3888add0e1d)) (q (ReplayFast.packedGroup 6 0x5343d84a258866287a511c3ab07660262510c7cb12b9287e13c826b14e119ee33d8678943b27c458789ee942f2b6c3f341298ada296a049c0930b4e0382091cbfd17f6048c09482b6941f19e4159467d856619f433c4a0b9bf6383a086c119021a1c4a03ec07d0fb928160c2825a8213043c08486408fcb298424882b90fa21f924f1c3ab073127463e387b482231b5c08886dc933b264c4ce8a72939715244c1496d92da29824e2c6cb13872bac36c49c19cbe39b473d49bf86620ada4ddc8ab0d2e02ac42083f10bda10824dcc43114e1268e0af864085370a6c53849a1873a2af41cc497f996e33324b6c96d15fa25fa4b9ca5f0aae25ca4bfca610aca26dc2294973933e25be3a18af90f6925b65308565136e1f824b5c2510fe1256e35686da92af1694457494b8aa20aca23ec43108fa10b24a4ca6508be0ae43e887ee928f0eac1ce494184b62a94130493f8aae1d0c08c86d88a97152c188493d8c922b9c321411394be265c3e587b902261fa204cca6308a2117c2d280989277117c15c87c50fe524e652d864d0b6219120b9c46d02e524de53187cb142a142249aca5f0ab2269c3dc49318b661eb223cc47908cd24b652c89150ab229642d3878f0c29249e135828704c124163c18904923f298c50a8746921b0acc4768310920f1df4482c6a70ee912162428481100104ae096812b14e123fe2a7831091db1af435c82b291d30a4413248e790021f84100862291cb1acc35782b291c7154418848db87c20f7c15848d1852e0d2c31f411b8d5e046a463c7c10f7523163be86b50ee90f9e0ec8138812b025452c43e587ca0f9a1bdca5904fe0dea461c1dd14b906ae0d581af056d23060478362917f1ad44cf8672917b12d425646d18d6a1b4245dca07128627b2458c5df0f590ece1d9891714c522b656c8a5907b21f3448180e1108f023c531483b9292252c159483992921f543dd47cd921a297a252c7cd14bd0b7e48482df0f2212921fbca5901d22a3c07143c78d3621546728823071633dc1e3869d10b233441fb8d8b104a21bc67386a11b6e20a431e8cfb1b96378c1eb84111b1a368c6dc8dcf1bca21e46fe888d1c1e224470f88a3088222ac72980ab1cbe100c73683511cf617b434b8840829f0adc2a1814f085520de04580e4906b3964735443d9c9e38ac21e48339c0e3862418c4231bf120be6ee8df8905737746f948299b62371a412cd851b351a866c28da087ef1a841fb469d8d421a72411ccdf19e5208666f8cf887e70fcc664469b9966332234cccb3199d0f561ea8c9e86070c0c63d461998c231ea303c30318e916e66308c748b33166441d8e088b33108c41c8df48847108c41b8dde88470fd441a8dc887eb0ef44198db2877b0ef44188d9c877b16641de83f50846351a2ccc6991b0d0ef62bd83bd105e342a2bdc44f105633d2227c44f10523382227c3f3104a332a1f9c3f3104632d2207c7170e3215ea1f9c3d5104232821eac3d1081e322a1e8c30307e631da181c3d50606318a16cc91105b2181a1e6c53f079901ee164808503b601ea11fc8950b320b2439b85b30c3105c6169894b0e7205c2099c79105be244c4d48a131491010e1e880428037006c0994019803208fa1a4c84706922f5a17ec2fd108d0dfe17e8bed06fe1a6c60143d585fa0f542278bee806f16e401b483d907a00da421c5b9108522ae41e8842915339cc74048a79ce23a02452ce731cfd228e7388e7e913b395473248919caa398a446ce230885221e7008e1490fb37fc70a48799c02384a43acdff1c2521c66e98dea90df369c6de48679b5236f242dcda91b7d216620f8d90871733fc1c548579a020e2a42accd519d5214e66b8cec90a332ac65f400b8016325a424c00b1929211e5f683d485fb211c17e8bc4908f2f045ec43519da60d42210ced106a1100e7698ed687e33b4476b4333866631fa1e4c33318f9002e199800b19010eee1dd8c648667211c1f8842108060f241998c2e908f0eec63548458776319a1a8ced506a102ae76380aa806f3adc01b48439d6a00da3a8ceb30ea1210675887508b733a342dc483d9d1616e2351ce890d451a5e74386a28c6f3a1434b44439c62110a220ce2f088116a671686370b5238e231bc6371c8920ee6f888399bb620de6e288359b5e20ce6cc88318d32360a20fcd51083d10466a6841087ef352c1fb469f9a920fda34ecd4507e91a66211869d0d3e350c34c8d588d3f1a7c6b3469d8d3a35d21c5cd1307150f5e68883d6878f343c1e346f79a1a0f1a350cd090779108e41784230d42341c37b8d188d431a84693482f99e220ae66e8829998e20966588823993a2086643840f98e60fce1818c5e87ab30041bf43038d360c0c20783f318462ffc1ea43038606314a34dcbeb089f2f045ea430796a60c1a1e5cb51060d0d46227835107963b821a8c3511dd1113e227869b07963b7a34dc3511dcd16e62dc8ea10d363a5a2dcc5b91d551a8e3518e9f0d363a52351c5b91d511a5e34b8e9d0d363a4a34bc5b91d4d110e22185a91c79110e31b8e48888311042d48e3a888318dc723443d887a16a471b443d8c6e390a20fc41f087a1a646b0443d8d3e35ba20fc69d1af91046208841f0d32357a20fc69f1ad9104634e8d7a87ef0fdc20886991ab9104634f8d6a87ef1a746bc43f587ea0fdc34c8d5a87ef) (ReplayFast.packedGroup 6 0x35fc6c44ab79b6e35fc4124ab5815621042f68ab495631fdc3fe82b29397267c4e54a2d84de13f40b548498a7e24940ff400b94fa21245168c7103662ac40054a2d8792002a0d9c1b318b91cbe72589511c990f2e3978a61136e3a6a183c30707b20f2a513ca27145a298a514ce291c4e24745148a5e923b247452c4ab59db20d42558c3bb066524ee49d8a62953f05ec54dc48108cd2a662f2856711c52a5e52c82750072038254ac48108490d361ab834d01c12a46100823b0fe1012e025801d0061259e6cb8d9e92cb259c4b282b8951f06140c38982951717842f282b295131c64543c6ab13892a0e10b81fd0fdd0b3e15d89c7059e29844db8800950300e40184a7f8d021b5a322c645021618fa4b5c21112d529ae328865314e529a657184a28ac7296c15c85630b75294e53089b70ada0c244734049803a01240184a23933e150250bc9a70d1a14aa502c559133e15240d148179336205a4e8c2c1138d273653089b70ada200210ac743042a1ee24e4c6ab071d19f615983090d1e19f24e3c2cd057526ee11d82010a5d247648e8a5e934712bc256499d94be12444e882b8872b05741ca47e9942e1fa24b6c325056d1ec626c84ac871f1c54343838f15b61b7a03ec09d00f91c8e0fb81ec8d2311a453846798522281232bc13b02c619022fcc715057112fe38b870c881b0d2c10540c984de0322145c5c51cf5032606489a114c20e741cc858902d6097423286ab136e1724145413582be04d4320428b94c226dc52d856d0a7e239c30787e114ca16c43d986411432286c145865713390f1e7348e7886ff26e425f84e685fb131428742e185fa0b841bf4349881a10b2139c3d90ab20382103cd891b3d013e072804f01c106ce64181b3190904364ce86d881b32984432896c819329744d1858914be0ecc1d58a63075a0e9c1a4810d14be0eac5318349141a13341d383ad14ba268c2c4826f04c20a5449389b9133e296c355825d14ca032426e81f9040e134c534881f06e61ca41cb842b0a7e1c5416887b10db6291c2d98551070a0acc34786788193399c1d383ad14ba268c2c483ab14c60d24506826f04c20a544938a07137217142fc8caf193629f40b58c7107921c8c6488ca71976002c4288be714b61aac12e84cd09ea09cc72b8a650dfa1cbc5138a5f1452375c6bf8bbf1c96385c6e18cef149a29dc756815d02b207d41028cc50e5a29a440f83730d22036c06c80c9072e31745e983cb17f614fc38a83bb0c0e0f541ca87110e2631e46478d97091e159c651842f196e0b3416882f9199a0ac45238dab031a3a0c1e389cd138e19e44dd410d84de098452d816b0d560a5412e89271372288c2478a5b141a13341378a6514be043426e81f9040e07bc2158a6b05a229fa086ca5f133e296c5328a77085e05740ac8205059a0b44348810d0562117c0c684e5138e27244c14a2394be281c266899f04de1aac12e8a6514a617241758459072e106c20e853f14d6129422f87e909ca1ecc1008a2294ff117c2724a238b620ae24ddc7b10b660aca1a4c26f144632bc64d8a7d0756297c1d98a5d1346162453a8c710792002c42884f504c22f9c14a825d1a0629943558a630dfa37b4493872f144e28a46eb8d7f075a0e9c5df8e4b1c2e370c67785f914f226e45268ead143a331453f8a7710aa26dc24786ed02ba05640a981f5040a0e2c6cb842f0dd23a0c396869110b20b2c06d80d9011202441588123021a2f4c1e582b70e8e11440bc83490c0e0b8c72b872318ba211430c8c8f10de3244651863d194e32dc43a8cbb111a334c44886f5137633ec72f83d71ca610442208d8d1c3e368c7078db91bf6373c6f24a7d9842052c60f4a2394ba268c2c48261052a097453283ab14be0ecc53a86ab124e298c1d683a714fa26bc4da8a791372123c53b842f02ba056410282cd05a2291c0868a23150619f43488a8694fb299452e89a30b12098452d829514ea1aac49383ad074e29e453e8a5d14f2268c2c48261052a297c53a86ab124e0eb41d38a2315012a1e15e82b0821b04344b94a8394c60b242ce82b10fd605e44cf838f0f221e24366467d870a19f253fc26114b60a5453a86ab124e0eb41d38a7914fe29e413082950d56249c540c9b914ee057438a871094ff29f452f83b307560eb41d3845101221cb44dc81f514ed29f62b08709137229ee0ae8a7689cb13945324a7989ba136450e4a7788522aec2164a7584de05aa4d1ca5d0756298c52f8a61134609bc0e2816b0d5626dc52d8a5314e9268e52f83ab076616241378a6514c205ac35589b714b624bc2b687e111ce062443285b11346114253aca610ada299449788e714df233c2d887b294db396c7344a6b829605242ab87190d95273e4e989cf130529a639681ef010601dc5224a6793861b6a52bc3f1084129564ee89d91301294e4e389c914a3267c4c64a4f829207a2526c4b70959292e4328972948f2534523436b9c060dac7024a49933e260a0b0c4a302c21422523c7bf0f7509ee13d8275133e0e3a522c2ed05ce0ac2520c1d903b60ac251fc1cd039e0ac2229ca610fc22bf42294a3b8ac61f824d5ca5f0aae26ac4b74639933e18e251acdd91bc11c8e6418723190926ee73385c5114639b473d89ba945b34fc1628d409453389c1d98e28944f34fc2528d40937310cc4dc414d8fde)))) (q (q (q (ReplayFast.packedGroup 6 0x2e6e55781e697330a5c132858887470e8c1d683a714e1135626c84d48363177c2f182b2835b06c40d68a70972f250c2bb89f691ef23dc1778398972b14fc1cb4b93856e0e340468b5980d601bc5ac80c4972314040c28264971f39ec6fd8e6d1c1e2dcc59b4b8d84ea199a5c5c29702521c32333c66704bd2e261368a3f04b92e1e184870891d307144744b858ba21dd246ac9b70a81079646a81e497071c5434486dc970324a429f839a8adf15bc52d42d185a229925bfc08f03d1225e44b8a648f931f2441e461781e6185a5b0c26f04b916ae2d58a589687057c5b045ab8b4619342d54a9383de2a4c0f846178a92185a429c853198a3342597c903110a23f20afc7f502be185253fc26f113b074413248918bbe178c1c245818282160243bcdab1b5a21dc52f403195020af401882b307b229fa221c44311391bde22188908d3f1bdc34f43c987923242589c33319252276589889c8b532c4c730441f8b52381c70e44118822289c20f8d92962b10446c749bd882236322d4c5a91629110671084408f2f137452e448f891e26f4530428385061e5c52c4b2383ae2cba2f7c0f70bdd2bee20084051685231e07b88c68eff17443bf4adf8a0209bc0c288e8953321ec2ce8b2293a30b9c19a89d09183298c26488c0801326d40044a298a0a28a2523ca5d09ba2bea354c6a9153116ee07e85ba938f0f7c4e848b19006291a41cc89310711cc6398859d11611ade35b8a5e8dcb1364372449794b20eac24b42e985d2271a3acc80915bd11162b38758887f39d473b843f08892bb65768a6292df25bc52f4619908a186241bc83714b12df64cf821496f71f2c4cb87b893e328344f84b798e6627b25bbc7cb142a22ba5bac7cb14bd271e1f789c696e7387c2204b71929e12f25b7c56d0e112db60c18b6b80ae00c25b4c27104ce29c25b3ca5f133e2d962ac87b896c7250c50389f496c3085415c4adf8ace2b7a2e7c5670b9d294e5308a5313992d7e15e8a4094a71f545294a1394261eda347c297128119ee347867a96bb07743d843eb84de07b21f4c3e907d60ac249ac7cb12691cbe397889096b70ca41968a7086ef0ddc53286fd14c52d66031806703d92d5e7058075962a386c2d4406f80de01d40f6406b80d601c40f645f98e3217e25aac1b505710dde70183771c092d4e0138025024629645698a5a942328443db432d9b560cb46d645ef8bde1f0c3dd43299b5a36ac1948abf94c21bc452f46279b562afc6d6432d8c4e0cb45304833906610f2017c807005d2d46530892b0fc315b43f04b4f94b624ac31f4b4d886e054c53b4b4b8b622992542c17502f20ac23ffca8514b10bbe1778a610ffe297a5a4c9b90242049c2a14b478ab21e5c36b4b4581720ada5a1c543168307a403681ee967f33346714acf8ab22b3a59ec4c9011e07ca4e0c69716262702004c7a500110e3610d838c96770cdc25d84ac81671094059842c967326bc4da86cc8d2311ac34844c3838a130a2dec5bd14b5153601882b0862315ac354854d062111162228a708eb31aa430b41c399b21d6466d41c18382070c5384b379626397a296c08f0a59037e06f80db03d12cd64b285eb82b229da2f4c5a30571120e241842c812b17ac2f482b28123024404a4b3392ca000c15b4b31828207a2597c83909022982596ca0913ed2cae13f81e896530a0c0f44b2787b214aa3ebc7d7085d2c961d5833b13412c8e2f089309643038403580e2897f1e7425f447988d211e22dbc64d0b6d026e0f4809b03d92c7e2b68642920f1a344cc86d68fb31e7c48342d18fb20b445304b1d85c22f9a58dc4b70f612c6619f89e294d3178c35985698ad2238a514c4fd117526c625d8362918f20ec463488d9222246c539486394c226c44318452907b298c53487ec87970f2c41e472f9452223221ec72f145210f231bc3cb0c6d16a651485a8908b29f4422469d944e1a7234fca270d3d113e53e8307089e33e2208ca27082121665138858879329f41e443bb94fa0eea181c30714fa0c0a199ca7d0665108e1838a2714fa108c6f943bd94fa289c18383bc87e729f418383f287eb0c1c53e8a2707ea371a303c30714fa181a2bdca7d060e15ea58bc30714fa113c67943d594fa0c1c1ea43d194fa0c1c1e842e194fa0c1c170485180162142418ca7d144e0c1c41848ab879622aa01bc3cb006d210e1e588428d470f2c351469787961a5a44ec72f113922463978890888328a42204443945238942214b158e5e3942589c72f1ca5129648d87b6858b12941628a62962317542ec8384961305643ef4b0788b20a742e4477f8efe2bba581c2b70a860b0c20b4aff82fe060c1584afb82b6084a2e7c5cf0d820c4257cca6305662bac3df850895bf173c36088fe932b062c0c682b0931f13d4673475d931e265453945bb94b603fc2b085ba8c6718cc2a9871915bd1d663ae875905712bce2328e8295df1e7c35f8774950b039c54280e495db1fb457c87ea95d7222444582b295c702d415b4ae18dbe2b7e57686d88fdf0b443f74add8a0a28e40b54ad994c6023c264836095af05d41e94ad594c60eac1b44ad397fa19545fd4ad18f3e1c4a567c78f0dad2b361838a7d07a21e8428a4acb928628dc4fa4ac7924a23f2561c08f01221422546ca5901c62a340734a6f94de2992560c089043a07c255dcd9f1573) (ReplayFast.packedGroup 6 0x145628a869890470fcc27a8822815f28dc4028929015d18de2b08640806f1a5c31b803698b716cc2de4c259b6e309254ec38518f9266e2a18a768f2725441ee8c7c8967059c45744a59456266c3c984a4883b2ff45fd8c5b0245105e20e8a9d082d0a1623884b3075a0a142874c7d94722de225cc50509fa12e263dc2d712d931ce639869c98ef001432d4599950a0972114c2290b3111262248a5c98eb16a473648699b5621a46d64c7390ee208a637cd9f18c104b65fe812d17f531b62608433082d31ae0928b4898d30e141848760851b297414686c498cf33ec1eb4bf982922fe2632cc8d18412c364c28b0d1301318e0ba813e827b04f45844c619b6a309262fca0d0e6e27b262dc2d70cb507c60fb81f098b337846fb4c57955e083262ac5151971314e3cf8b6e90ef145434d47519b5636b443b887314e517b631b87510bd91d763ae898898a3362c6cf4c4f9bee31366da8c251bc107ce0fb81f2864b36ac1928dac956f2adc6124b13940e2c4a625cdf716ad312650389f6988f33dc34f4c458a2a32e466648d18d2e2342621c4c714e131060e284c1043e207a1f4c3e9149915ee2bd869c987f1c5434486da89a3134450f4c3d8d6a2942345c7cb132e1a2a61dc903100a23f261cc2b30e6316cc3984c379afe0ef208aca5b14c204542b6892f0bd130d61d6850e8d171a2c4ae4c33904a20a2618c8cf15d9032614b80c8977328dc5dc4b79941a2de24c6c805131908b666c822d19b530be5308a5b0ada2ba44978c2f0b9a294a617c5b10c8130b651c8b32821b171c08647df82821f7a615c57715dd19b633682b294a31fec528466d857a19b2290c5590a412526532892f129130a62fc8710984f16dc22d4bbf8e32154c36c4b1798e2181c58b4b95850e099249bc5a7126d045608a8a608b3308b415b4037806e1d442cc4b178f42145255bcd971b16367c55b4b138f9614223e1c7c31071295e26e84d913e90fd652d879f07e908d666c823519b516ee2db85bb0ac22b9c32441158afa295a085c10b022a1c32550c1530fb529f64bb897b13d9295e530856d125e04dc5294a27922a2be2420c7350e6e2be2268c4d113450b3e16789251729166605585ed14ad10f642085ec867712bc2598a70860f0cec5df8aa1162610f4513830714fa166470c4acd95422efc5664829867620a2227cbbf1542113a438c33b10e118f619d863c86072efc181442386762efc5508b1308450fce5df8aa107e5181e5df86068af72efc550857a91072efc5508b1687ab2efc55083d487a32efc1e842e1977e0b8228acaa10a292146550885080172a840058cab198120c619d8aa1177e2c4c41840ab910602aa2f6c8830bd9309619d8dca98472a846534c219542328a60fc33b1b9d17ee35f89971472250c3fd85fa926f245449b4ab58922114a4e6c149096e10522b1c92f13990fd652d85d1125e24e42b143bd95420cec5df83bd1052189c1fa48d19106210c55a43c594ba054c52e821b078a23441074b55800a17e2423c84716a930764cc86b51305211e50388469837221445d4c198ada04dc4734c178ada26dc386482190421a7a60ac1411765304e4cb894313052d16039805b168930462ab82b8981f05245d946279b2a189c6cb48839d821e5c761433b9b820cec6e08a651106370a19dca630676370a37accd30de930360ae879714ed302e4cf80d08473174452d422d845a297211ac239046a0ada550cc9903a6326a4c7ca5d198a33444c74419883a2a8420c4c09871a1cb21d9c3b314bd301e28284fd13e9270670789c0980b2cdc7364813901a204c1594c0182863002601c8230d3930061c682b7011a07c25ffccd90452336a5fcc4b703dd2fde43f8a6497eb140433c4bf397fa2fec32f865d14e504e60a0813895d72bac5314bf1977e296c5f38ad307a12c765df8b1c97df32e4666844890bb15b4497885c97db26f46d1460394c624542d3860293832dcc4e04beb900620241594be582922e725f1c09103d12f860a381ea97bf298c1cd8397122e225c25146a9900e1aa25eec091011e1fb25edc577178229725ecc4fd16c12f5e1dc83a707352f5634f8ce319ed126e24f849b04b92f3e03a8e5a97932f244f54a8d94b22a3407487cd15852f3653185a7179504fe0ac813e8d3f2c4c34f469d96261a721ebcb1307ad215e589885687172c4c1c543bd96260ef21facb1307e92f2e5318a0d0a112f2657a89f4978f27e45354bc58ba6242c47e4bc391b6150c2924bc18522096a5deca5900760fda5ddc26d11d1185652c89150ab218525dcc88509712ede0a4826d147e021c0f44b8781f203d42b68b86976b1bf46f74bb3899207a25aac4cd141207a256dc56d0f3e0622224c4f519c5111e2248446822304445aa86dc92db36ac6d682e312d91b7e36f8adb0db92ec607f8103127525265378948975f159438c870c88a311445314bad947a2cce39987d8888f111c599463f843607ba2f4c5b30c7d11462f484508f93298c46587c897571c5436d4ba9843e0864538466b890219aa5d3c7350e6e0aca299cdab0a6636b226ac48d09a92e9644b89ea962734141418d0286672c4c1998aad18f10cce1998c90955b320c6428aad18e117662ec88fe974720ec5074ba1866e278a32dc6590cb60ae25cfc50103fd02860f480a103d52e76047827f03d2)) (q (ReplayFast.packedGroup 6 0xa3665a87de82e7297c0b98a5d06a213ac39d873903a629643c183db14ca056c24486150ab224544cf809108b6108432886530a2e137429480b3090611f41468cc108660a7c2358401080a1a440f583b9071a0c9c0288317156215d228bc3db091233041ed8a5d14ca05cc1a884eb14b21e0c30a80910912267c2ac81d310fe0a7c236846908d6145c16884e511961db46134517987210d4200840503d60e345d4832700a20ee418f44eb94b228e426ac79f12090d462748a5c850311ac275828106a113460a48b2a82e705cc52d42a18ab21b620b9ca5d0ba213a452c4157907627b209cc3e3030a13e452f817306820d0c1a2815714ba04e415882bd0e721cec4f38b1317d613520b9c4b702ae074c1f18a3909f212b44ea89e913ce295c52e40c3880a030c150415794b6055c66e8a6482af0f8c51c848909f21ad40b9818508ce13440ab8a5a89a3296c52f8a59122a156414e858d170a309c31286290f8a1ef4532887f1521055e26883e309f2061423c84890d6a28e40ab877d1186297428b8bd70dca0a7c512415787c6122427c818508ce055c13781d10f6211cc0258afb0dca29723d8c4b709f20f8c3d844d189f21ad466f877d0bbe178c532848907c606142338a5f053a13441a28b911006297426a838489a30f8c27c8bd7072e0efc2688a5c99bf337c25b84f917ae12241f1818508ce11ac23c849f14ba0a7c5d486e5080a0a8266fc4f9096e0f8c3d881cb14b91ec63d88a5c99bb21ec6558a5e93eb27b44fa81d3148d335e1668518940318f443a4919934a246249fc2cb084d0c9e1c6832717511e160d581a888431e14500429b85120a6a192c93f14bd0b8e6308421064a0b8c11a8c0296530a0c5944cd597fa19745fd4cd38e321b6a0bec17d0db533465068098999f1e6c3664b3f919a2cfa49aca5f122a24d452f4c2794b217443c181a3184d332e16582b689ab1efc26a87ba979f382c5e783c6984f29643c18c268fbf0e343ef82b68273071c09c40cb922a032a664c9150ab214d25c2c7831709331e0ad84829983061428084669403244c50041218242049c15b4b3f9192117c2ab8b3e93e31ccc4f84c4f80ea313c7054b2997362ca2517c04f071928065178a010f6d121e52f8915197d0a7e26d829f090d30e60ad842a89ab0b4426a43c79cce17141e34ae58132117c5724409881210ba5c8c3450e621154169847300ae00c2268c1850522077423c84d11721115622a8c388fd31fa452f4233846e08cc15b472b8e561b325acc44d0fa52cfe04b86d8807f0f6401f48a19142375a3efc08916b107563de81190db5060665b8b3f188d032e2ac80ca82af06040ea81570fbd05460a8843714ed32d610d8cb4997f297c2ac899f17d61ee265ac147054132ce67183d6930325444c04c8f937a323a582c7710ee626024f2c06f056d277e4f289df1301180e5828602996336e443849cd8de236023a8c7cb1399001e3a8800716b52dd65ba87b8995b29846ca86f1186515963fd8564986b25b416a853293170e9c4dc445193161142393c45f0e4e1b324c5c7c510791b064c585c90d820e12094c129169d2f3648a8bcc86a3131c61a40ab81560d4257ec80514862612297c7b315fa14ba655ca430bce3202654c1cb1675329e50a8c30889f331422745d98ad61762618c5a518613296307813515d9165e467859715d916ee07e85ba9947382c2204ca18522129a64fc17b1719327658a8da2993738342204c7b98f614ca2dfc5370b7d255e46789568acb298424887e50aca114a507c8ed141d041e5fe810717f532662d188cf115d10866c58bd887e30fc421045098b361422390ca5b15b60fd238fc71f0e4229ca0f8c1f10fb9325e17085b8991f368c615cdb91761308e6f6882a98430d041a1859883db12ec04781ec82572ff40958bfa8f87203c3e146c5850e1b125eccd7f17b1307e07480e307ee024448f4bef8faa22225efcdfd1c1d259e4b38c6097b31a846308c250de2365c4124ae595ca1fca3f8c8cf0fe1234608080fb08a104f60ba813c888f39d42238e76915316a473685c51cf622a44684bb78ac21c32591c2b908be172a00ac015001a2eda0efc1df11262c8a42bc1d117b116061f081cd0b01104642b841087170e2c208485990ae2162201c38b10b102ae055840287e302ac1f84871983e21c25edcc1f1bcd2ec660f8de487930f2461143338666308a1ebccfd07ad2eb66478c20972f07fc5ef4b8b947230aa57aca39172d210657a88409627074c5ed467d974e19f209ec1c702792b7e5898a628ac7158c5304a69820a2ec230bc5e7175917be077861681e703cc2f7493785222e2a463c0f3118d13a60e28ade850b13a414246a5926e298a33dc6a50cf527461ef89d091631ff45344889911222c21dbc2d1076d208e5f78a5c8d3b208c34e49c19bf6270264ac3ab123d157e4818ac68a97157c2a54c7797fa2fec63b812299270cdc1d589a0905320944148de29423383c6f68dfa858f0b1c15d4919923228425ddc16f1775220e441869c80cf082c03382129043338c4104bef998a2fba648cded1bed1a7e15c869f03d5323652d879f022916ee52d80ff0b751a7e002838c889f113c34f4c8b8eae0ae23f3c7e716021ef2644c4cd082d129e13684a6990f0eac19f89a0990324a461d4c7f8b62172a527c4b7149d) (ReplayFast.packedGroup 6 0x9064d284cd1412090416a89b714b6297c4978adb0ac9221611c8a5904ea023c5cd44fb89f629740ee84d91109237e04788de95cb08e452c803b07560dea528ca09134928ee66f8a5c84830904528488587da2cea0abc88502ad2196530886514750d8652f890316e90cc6161833106c11fb63f6883d0122038224aca5909292b161a5820e955713641ee8b4c87a72a141e94a9f98ae082a471cde1110d01d603a8c231c191ace35988e2950721fc4a18c4894a30adc2a18c0e913b09b444e4751858a1d42486ca39070a29222d6c049056116562ca85ad0f5923fe2648c1c903f1ff447f461f8ba2168c48a864d0ab21e0c30f4655896e074440f455b8566159c48643c98792320c19983bb18ba2aac642413194b6296432a8130831f1ab40c7403d94b2297c2ad803c8a9f153c52f407380e629620f8c1db03e100be0178a9e91ab1fec46a44839472120a228ca63122a1142517cae514c526fe0e58b1a90470fb44df43d587aa208a171c2e314c1280e5628c20918721ec640468b942a1a2a3bfc7330efd1af607c8ca888030bac46140c38802030a26ac5d109a9101643d84048bb31af42ec45978b2e298a4ffcc3114c527ce5e68a629353329c53148d1820623424d2c9f3161627b2210c9a9084124663ca8918894b280c252473191021cc2323c6471c051f863f08a60912f17841c247b787b20382390ca410cf1178e17382ed14820b9c5228a85027d173e4cf86ab0b9116be4a18b328ad7164c2d744cf97b2297a220c4411c16383437e8dd910550ba64d289ff05d10e8654182b886130b5c2bc42f593fe2f1a179c48f13110ba63ca87b6859f0bcc52e887f14c6225c0e284c9145e0bcc52f8a5d10fe298c44b889314b61d6426782f505d20a0c52d81c51d0614043fd892f0ada0f6c167867704c2265414b85cf0d290ba65308e83050613240e285010cee09842f1899505820ba217ac87f14ba0bcc390889314b6297c3ac84cf112e223c53181c505ea15644cf853d09923a0c2808895061213840bb814b0d0619e41d089b707b62e1c14b825b15e61164306856b08290e862648a6105d60e844d083970c1a0ea41df8531012207ac050821f0d2230e2517ca5907562304047826f07d60b0c517494794c6023c1b18367013602d43ef48b994b2013c146472385061e0c13045e3810e1c8c34a45cf869615ca2b5c2c50a69118e4db8a5085b3234c49182d885eb3a0c280846316c10bce52f8a5d111e21fc5318895112e3a0c28085cf14b2118c5a48b2505de0bcc17a8a61148232ac52f887f14c6223c74185010b9e2964592889716920bd452e82f3128e14fc231856b1172178c5208e8319c314045b04cab91aa28e45b045cf94be1c844cf8893112a0c24655855905662fac2e78a5a859f3a0c28082f305820b3a3bfca390efd1c86741872115471634530454789920b042a3472194ba3a0c52d856d125e2a8c39088b90ae615c414b817b094d1c865518a5b125e15b452f87fb136e3384449889506122974741885d10be1c840bd8623052e129a311ca5b0ae616c43114aa394b624bc2b68a5f136e33844498895061229747418a5919ba1e7c56d8aa310fe298c52c83ab14b624bc45c87d10c82196c04787fe9547163428d442b885e2a8c2154ce194ba3a0c66fc501177533762808c9e8497267c2ac824a995315244cf8caa98d70ea41d289b8981f0b0c20b4145843605125cdc14909922e6c60741e7843a079a4dfc4f909b232a2323ce0506ee26fa2faca5b0b6e0ae42d886468bc7296c2b385e30be92d2628089e28feb0bac530454f94b20acc5f5862d0a9e08542db87f4823f2d24635811f0a8532b60fe82010f6932ae3408ace98730f6c4dc852488c73a0c2318af313c501ce53183ab010a30e43ff836700e62b8a2c6c3db0a020bac2c64ab594c226dc55a4c3994c60eac0428362983b02340f541e7811a079a2b5c56b14c106ee0d781ba8ad715ac4db851a974b21ec65541ef83962ea40f74b91928630725bfc2b115fe015c0d446139d5a184a524c6b51491221e6fe88870e5e228c45580ab087a1a5c73d8e6d166e2dcc6488e108aeb15d45324b33932e17f2596c26f097607445bf48df83a212ec04d48d791ae237c5394b2b89b217aa183c42310660c1c589c6fd1bb1139e27382b691ab0e144cf88d48a4f24942934afb9c1a01d2570c73316590c861908ba89563024404d4aa1810a1ffa111c96d04462d6a2a3c1490a8d018e031806906c92a7e1598a8b11c52a46177880503fd28962d38915115d27a629f89290739245e48b8a5e93ab150c48ec2b7071a2a82030c061072d230e1778c1314bd208e58e884518f2319441148a98d4e0e3a441c559134e1b8241dc99913051f4e5e9869c8f63245464c46e5998a220a268c08309a1194e6bf8cac8ca329642d184dc8b5f16bc3d6462986561f4a1d7c3af123902be485888f015d06ee0dd86d88c4b29045e042fd88e20bf230ac3371749184e73388a88b1b11b454f45758a7e24e22afc2d1084903ce5f580f30565145e1e386a289d7155c570413985d604e20b9ca5f134e2dd209cca5b02e628e409c8b3289cf150c165842e89bb296448a85590c2504e652d813902e628e4532887f11222de20abca0702ad120e1c28c3c88b7052c0a486da82e705cc52d44058ff2157a14fc4c109cd))) (q (q (ReplayFast.packedGroup 6 0x4a652d879f0bce04a20d3c1370c86045c15c419b980608b40e1417395e21b52089c477086210aa088c80d0a1d03ce0a581490a5503261ee89b90835025e0da87bd0462186a02fca5f0f962fdc3468a091286257404b81d30e661cdc39a8a5d17d6121c52c86ab14ca03cc5328a090d1a2fdc52f87cb1286257404b87330e6e1cd452e86ab090e29645f582d10422044c02f82d114ca28243468bf714be1f2c4a1895d012e1cdc39a8a5d0d562fac1b08903146e155c2a8895710762e9c4b281df07b610aa02fc1730e661cdc39a8beb0226296452e81d31412250c5fb83d90aae15445d380010f8629840cd891712262684137868d0f96257421c8a5907b2199c139834d0192017c4d487ed130e0f4c59c87890221066e50489430d1a1f2c4ae8439022629645fb82ab12ae0ae40db81b504de199c1308c1f01920a5c52d89870336075459c419b96ee1c94049417382e625bc13789170cce296c126819b120e1dc461f87410e7e27fc46785b10b96196c24a8357034d09360e9873314b209bc52d8261052e05ac48b87cb14121a344a1895d04221cd45fb8c1f012609340708a5900021f0c53089a1069a017c4d483d30ee109365d38567049a06d438c85f908be196c2d885cb0c8224cc13e424d8422305c38983b7033218bc1da40f381e60af42a886b712de0d8413789171226243c12682930226097452d856313420a6466e8ad70336261c19f89a90fda17e459c87890dc10a6636d87710e2e233c128c52909c907563c4865d0f5d069e1cc89a108ca18e453041138a02141460940c987b6117421540978d56297c3e58a090d1a250c4ae80c917ee28a4089809717d60b4c15481a713fe29920d3c68d17ee297c3e58a091286032440188090ff62984514895d0226069c4f689ef012e2e8c21c8c0d07be0ab45158beb05a60aa452e89f314b206644b8826f0cce103c2d28bf714be1f2c4f98a5905321a34504866703aa29440cd816f1482024c52d826114ca0ebc40c8297116628bc45b82ae83ab024452f87cb08ea226c12882b90aae075223ac7cb0e4a128c139890f0b8e1b6a207cc9515da23dc1288ae5150a066c02f80e0855f042c31b42a9900a0bbc3468a5b14ba13744f18b1914a22b3c13782a3869a00b433340979412250c34687cb12ba2fdc17788050ff6298451481a713de10e43cb81130592025c5328a5b14ba137411f89e304de0d34333802d05460cfa04bc59d059228244a1868d0f9625745fb87fb14c228a40d389ef087227b44b88a2b055a0a6408989f315da2f2c52c890f104e09bc53289a914ba199c1548199181a117c1ef8097150a1b6a154c26f04a20714130816b052e30a2151c8db0bd5069e5fb8a29034e1fec5308805192606e626e8a5a834f29743468a0907ba250c3e5895d08722fdc0d389f71456200c40487fb14c2044c53c81b9174629ea0dccbf70f9627cc52c8a65135228a4177868d14120b242ce8aed1796247c1378a5b1192209c3d388f7093616cc29f8341150a103c36d41a7900620243fd8a6117ee28a453287cb14121a344a1895d02261e5c4ec8a5d08720f740ee8c0d17460b242ce866b0dd2046457689f30b2e2f2c1288a59104e17e41e986da82330cdc45e41138ff62984404880312862fdc51c8ae114ca10e43c98c0d0952115452d40c994be1f2c504868d128625745fb893514b20abc08989171226243c1518a5f0226240c4878913122e28245fb893514b20abc3e5868d128625744168293019211d408c811714c2069c154868514ba06e437086d50d6a1b0c5148b8c834f250c5fb868d1412069c34687890f5e1b8414b86b50d8628a430e41a794e60a644fb89ef147214144d0826f06860d0424f849b07a6256a064c7cb0d1a2574149882d049a240c4878913122e296413e81a70d1a16943aa877d0f1229cc3b18a2905322bb44f7833709560f7406441a78572258c0da86850f121d540d386e10122167413f86b50d8603842a48039000228a45c442a392de25cc1518a0917ee296415787cb0d1a250c4ae82a9036e12cc0db87cb17ee28243ab82b904a209bc5ee8272896729cc4af82b90b4a059c5768a5904de023c13942a387b21f2c346826f012609cc3aa8bdd0f120a8c539896108be299213ec293049a0aa40db8c8b0d09044e5048bf714be24d415787cb0d1a250c4ae811316ea1fa435b824d04fa06dc15c85a5096509f63e58a090d1a250c4ae8bf71616024452c83d90a82205c13e8724902f09bc139454194120aac3e5868d128625741268bf71616169415c8963052629cc2ce8a5904de024c2a08bf70f962824346894312ba093415c8199095203cc5148a5904de1e2453288b513ee27bc52e8a3903a20f7435589bf140604422a0c72514b10abe4a18a3313ee0abc2a042ab82660aac40b4b0b852622bc3aa82a304fa1282574c3ab04e524b66648a5e89bb2964496878f0b4e2ba426e4a178ab2285a0e1c1c314ba000c5ff82b695d703fc07d85f90db2155c52f4ae598221dc256dc87f164a298a106c06500e20832516c1d11459149e048808f15d61eb2287c52714c109e613c850e94a305e45c64a3b92862942297c52f14c922164db8bae8ee31aac2fc8a6689f715e4001864688db24ac3fc8bc484832974442846d07b6163453084fb14ca2b9451d876f0ee21dcc120889114b5) (ReplayFast.packedGroup 6 0x257a3deca6310fe1ef24afca3d12bd234e35a899f14722612331c8d30cc505460a884e6963b32744c649ad9b1226b258dcdf7179d2c2662a8b08962f315428a49bf996e26fa570c2d712d91276175849c935b25cc5704993935a264c4c2483994ba0e3452347f78fee20e24afc88f12bd2ab63528aac962b2fdc4fb4aad98e22f9c52c8bd115a6181c55646f98e321be2585ca5d198a13d4639498d957626320c0c4f503012c266668ad589ea2f52544c557151121ee43d809889d7269c5c185f909d60ae244dc481113526c604789b08f7b334453142bf8f7a0afa4b1cd8912c523064cf8bbe86d3297c1b48ad5075e2d9452c44f99182298a08cca6114be29941f684f914ba13640ee811917de298a454c77d1151257e485895e8d43362c3504adf9866238463d41bf837e2d62554c2631552098241cc7c110712afe48a8ade8a6714cc52f496d92da2afa578ccb1157a21c2574c43702a6109a10dc21b17c12b86615898d157b189c6cf431586322af418a4adb97d6243256bc17b04da0992284ca6311161422244c2eb09123302567c6e518652b36141877d04b9096e14b879f04b52b1e0c6804a955b1e8462a44c18982310a24ec2ef0939186630c8c65175a2ab42dc48e995fe09bc4744829905237da550c08f15d12a666018a7b8f4221da52bc515146b2f544ad89fd89ea27f2460c3ab118128be1b3804f15c528a652d8be715a6181a513cc6503660b82490c921120223f2510c16f19411fc62648b9c87df0fbc1668a948f6b1204215472794ca16c43f8471f934e288219ec8cd0e3e1c9a11dc21704761ed20e5c33d03950c86190832b07190c9e63387a486430c8419347638ec617e246cc7ed131d12b640588dd11b20ae20e5c4d9039612b250bc78f142d28562dc887693fb330c43b42a594e22ea415249f194ba331427a89bf999a32ca4deca2714c50b861708c65175a2ab464b46a591ae1dda301ca630f96285430186a48ee321443b849a98f3a1fb43b8430391ae0c0a4c6cdbb1761262e6dd8bda90e336ec43849879b722f6a374cb150dd125ce58a8da492cb26f43744963937a36921ebcce507ad256e6728c4687930f2465d4845879232f2005c3c900150cce1998cba8fdb0ccc65e479d8666002a34ccacd0d311a6e566869a8f332b3465c4619963a1862357cb1d10890b861708618820304044ad40d781a6035a293c0ef0a4d191e35787ec827f2a1409f455b929e191a198c33114c5113e0d8855a87ab0f5422747758d4e1e643bc87748eaf0bac3ce4595804a1d5a169c5e10b29071e1698a5e8283071c0a044dd928613724b0c88f15b51ff61ee89be85c70b8c52f43f987f2297a35ec0f50d7917663fe85d892bf1fe4563495b8bf21a1c370493d94c226dc5a8477190a61dc2498c89118591dc63b8838a923f1aac483c99f11c728dc40289828ea71d4c36b48db936e18aa42aca5d198a13d442a48d785c2211245ecaff11d11b4651c89430da1226e1ed87248ca7194c52f465f97fa197c5fd415f94be29640af824b0b4a0ae21d9c87f140e1f2c3d840e594b20ecc0724899839632d224eca4914bd126624c849d07311f9e3f38a5e8f571e243d7409d8c6e0992040c081013a0ce40ed87dc89b7136c3d54887804e007c137838d0112219e0e2872c90b70e145d38a98905b051c1c68b3c88132a8452c42bb88120aea412c3851771057e52c855902bd20660478bb2895b12ec27c83ed0959205e6308c250c4e20920b9c1730db5160e13f8582901b316c52d413f948204fc15847ed8e721e7c5c247eb85061df4130450387e2140c05547e9844229723e1c87f13e11ef652f89150b491e963748d7f13791e761778b3314bd0c8e19183208f0f2dec52f45878ac2161a325c56d0c951dee26687ea8eef31c43d086ce8ee3263c63343f9932e1f041fc459984da166223fc3af134111de23b847f14e1165644c85948eaf007c0138b928e7f15dc26a472b962e1a6a1abc77b0f0e29ca1aac35706aa07a2323c6bb146e2632184c3090c8d10c62188e028e4b0b2c21a842a8dd3216c43386271b451b5658f8a5a8b732c742dc464b925e192a2b2ca610ac91b4e53087fb0fc911262248c468d9f31e463246b797ee295a335c4c9196907ee04287dc82c707ec0fb81a8827704ec0b185bc8a5b0244296463f87ba2d7231bc287052a29c22f5c3ad13150a7e663842b085205742f540d781ae2ea414f462f838a09bc130461b85be14da2f5c48f09022dbc53044a394c621ec25145a594be15645be456794be201452f899f0acd0a864cf82a08b2f1e743d28a728af729846ca86f118dd159e52c8a5f121615642908325168515164db8b6e86270c4c5f58c128a8328e45c844f1995e13d42bd44dd93320342116c777045906be02881af035112ce7568e67110d126e37e8a34849b168c126449597d616ba243ca611b2e25b44374475927a296a218c8d71c09103e1fd83ff03d10ede0a3863e876b15642a2436182962eca1a6c6b517090c764fe8a1914390b4e48a84f0858f269c3468ace857f0c9415c42af8d9e2692156c89512610aae4a783850a7a24c2154c4cd096a269214ccead11c50a4e2ac86d684fb0afc163424d8c9a233c63f423189621caa116c79b0721077e168842a83ab29740ad86d283872dc422a414182822c220dbc2cb0639)) (q (ReplayFast.packedGroup 6 0x1a8c21e850293773a0c428496f8f1e0a8246cc7990e5e228c52f8e8311ee1a646f080ab087a1a5c73d8c0516e6282c7018e0506ee238463d8c611b3e22562888d9680c30124030849394ba0a44249400994360022118cd951bda08c453247538d2e0c245c7474f933e2fac2fe4519912a224c25ccbeb139512d6246815b0522267c5bf8a4505622dac1ec86ab0e3a2712101c20315c911f651b888f179108c66c484b51b3e1e6447b872f1bc2228c630869916ba2d9405583091381018652f899f030e01840c28a37120e253c2da8a650462094e2228a5a846308c40308a6304a5111654588c284a7267c0c38805030a28dc2e48907129e16d4383818713a2296c57f82c9005d08c65308b5e841b1d3c3a941fb8d322a7a0a8c43d015501860a887fb14c2200c5638809174e0bbc5328183154e07ec506887f143a29743cb848d170e056c28c820b08fa10b4166843315fe0b245f5838516e212e456e8bd700c20efc50f41fb8ff629844018809174e0bbc0c1817f030e0614531833f075608344e38aff05922fac1c284a90e061d820a8c99f030e06142e48a65166e28345c4850502662a3c118804902fe060c5638a65166e29745af8b8914b617144cf8505151e29840c381850b92123c3928e67048a094c6cb805f1cae21fc37e8d7f1bda385c7418c5d077633bc19f83ab13a22bfc16481fb010a01f41c2834b04e605445f3896f0f2e0b844dd88d91352107463387a517da299c22283d094cf1e8452e8d7f0f4636245788d9f10ea1cbc4518699015610f434b8e7b180a2dcc5058b3f130d08c64d786f3136a08c423183850aa2299a222c44517a52e260248aa70c5e29725c3c1d31482335c50e4b37933e061c0c285c9030605fc531833f07562cdc5afc1850c712cde53089a1048a274457f808504e62cda59fcc610c2a25b20a8c151088a013a59ecc7508862142206c797081908c646488cd094208c259bc6f314cd1f5e74186968747257421c87d685770b3415d40ed81da0ee41d14b1b8d2212222b4c5e50ad1292e52f87fb149500de58d803686df0dbc1b88a7095f720ac20f4ac7809228b255fcdd915f620ac54c86528093012430b8a5a955b37b447b48c590f22f7c37b88c491571a644554a9f908602aa429c79910561bdc64d887c860737dc5b28c4c83670b840d9830290a3229c4294231967e1a1c11886de8f5b396c2d487ad05161a6442849c1938210f254ec43d07e127362e287c29363396c3d649459b2a298443789cd12c923de3cc8df70e5e1e4c462c8a316e61a6460288ab815639ec42148a58e5e2dcc43ec8a3180a214e34c8e7b10a30fc4421c6970879107e705841e8b5316a4452482d8b5239ba3e1cb3711491eb659b8e6e8f3b37f470847999bf621f23c9cdfb1c211d0e3ce88528017002c42946b390a2214a34ccead115518d67568842887b3ab421e437f81221eb2069c0d306fd1856010882c867b232419e410580262c62080c1050201035e06a80d68a4f03d429344ed8e86297a231cb3d14c50f9e3558462876326c45314323957e298a190c3230641017e4cc805e85e313b41d842d3955a296a147c2f1158d092654f8a5c837f11bc0df41a983521a62121c73705a505061f08140841b141447b41a98c321e62024ca5b14ba2e1c5c4820d14be0124001848d02b628e453287c310fe2dc45bc87930e622a7428c8beb11220b4414886150d8e28e4399877d0272267c4a285510d66234c46286d903460a3c31a404994c61dfc5c4820d14be01442468a5d02b6296c51c8733075627443be86b50522090c0d781a90fb21c7402c80530bbe224436f80e31722052c12482eb07b60f9c0248b188c2b05bc0d7420d94b61dfc5c4848d14b629745c38a3914ca0a4410687c310fe2de43c987310f2e14641c281d5059a2d7a106ca5b041a24c2121caff04b20ce44d0420d94b628e439987d90bbe08341ed8b9114bd083652d873314721f642ef8a63075629741488b89091a056c52f8b9105d62d2430a879702a20754121820c97231ad451c8c0b14921c0c26b8bea9713296c51c86b514c2297c2318930946309bc550475384de2a843a94945933e1df45188944901714a44054b8789fa23a65c28341068623a452e4b858ffa29725c1c9b710b90546246815088530b442144303860631925bdc63d10f12af65b28c608af7297c6bf857a8fcb21943f2451b94c224bc28d45dd822e04244b744c588de18a21d8c46b098a0ec413c456794b2177435a8566841b083441b4855801621523c0c78114e5284e6bf8a5f14c236543788c8e8af736242bd49459226284a153c945054d261e4c38abd13152c3635f89b716192d0e5bd869c896b36545308c9d16850ffe27e84b486930ffc1a445ad948a16b25becd8118652dee5b08b75083908b6399822c96ef336c3f48cd896eb00a4013896c96cb03ec07e853296c3040c082853296bb007c010896c96b3298c22f8b3c968730ac4e689ac90c31ccc4304b3d8b3a2204576478580ce1e12599c4730ff912d61ee84b4964b283443f88ae844b089415a4b1f8a2a2b52584c90b08fd28f640b8de0944f31e45134861947228ea3d1ccc5161229723cdcc5513e112d619b84b48cc7376461544b5896a2d7231dcc61131518d653287a30f3618ec31a851f03ca198c15c4743922221843a1495f8bba) (ReplayFast.packedGroup 6 0x375c43a898d0e5e282c5b9882d06aa385c52f8a650dfa29746f684831bae18e46cb80cb195e2f442818cb70d5e0ccc4c789f1193a26345058b731cae1d0c20886e90de221d4397887f133e1aac3d08cc51d0631c452c878308420d345f4835b006e317412588c105423784228871b156e274c4fd84f1020e0342416ccef0ed22c2c55b8de1006d208e2418a62820f26d4083435594ca296452f83550ca702bc52d4355995e140c65b86af0666263c4f8874308221ba452f86391b2e3274378882319de1e847418e5718e2385c3b48b0b1b162adc4c388490f4232bc52e80cb18e2194c6f08de31bae0d546bf882c8ca7171470b8e830ca521266ec8de10b8a399c3f2482d98ba297427a8cc50ad72f4452c8a5b17ce15aa28dc87916ae1cbc28d482394b2297c3dcc34d14b519a66578bd114b231841718b610e5619a45a98ae08f5b2d4c1de45ab84da071450187fc86ab09b40e2835486b709b40e28149096e0f742d5865509b22d041768179113a012c0fa899a86ab05245cd835506b626823b4cbd114522962332cbfd17f62d4c3328c7a8ecf1afc4c889af15f91c3e3d08c7b159d1bc655c8af08d9318f46588dd716ea2d74600434d8f3e28e41a6873b0c8e1d6456d46c58eb2222415946138ff62c322ecca5b17ce2b4c39543d7996627f41eb45d58dfa2d5c309457b98ba1e8450a417d8af6378209bca5d038a1b12065c17d1472296453081370f06297c2ec80cb11a90c4651c894d12ee2c4418885d48d1f296c15c85b10d1e15ca349c943039519460c581408a37396c28d45ab87ba04f4599417d94c205f44214215828e10dc48e40379cae17143e18e67180a39ec6f6803682fb297c2808a5d038a0f043558a6114b615b44db8a590ab2267c0be8a610ff6267c52c8559026e245452d856d136e140452582150d9216dc2d586510e460a5c6178a6488a3117c22846539cae29946f686fd10ea282c6fb872f16e62d5c3d6464b843a23fa28bc3071cba145a306ce570b8a27020b6ca5f0f96269c4964137826e05b453085fb14bd17062e8879f0b8117562bb89048b8316c4326864a8ad72b4c1de45179cce229c7348e7d0c6a02ac28b843c8a8f2d5c63a85c510a114de72e882c8a3720b425cc5a91155114e52e87a1163d072e4cc86ab131105ee5308c1914b505b652f8a610c7205b4280817b04da199c52e416d826e297c5308a59134e05b434989530ff226dc51b8a2282db298c0b6882314b905b652f8a610ff6072c52f8a590ab2298409b89a709da12e44db8a3314562c3c3558c3f14ba071452d856d097e29943fb851b08a618b4617816d052e151a229ca61136e0b3c22988630a6e14a44fc89ee839704dc53081cb14bd12e66578cef1bb21abc19985030ee2263c63389450c7a284c6388c5d0b7232dc3d08a570af6378473384b914b9151e5a38aa8897313d42e28e170f4233bc6578cc510ee37646018653105e1e746f68799157e12e20e5c9b71286288a09bca61026e296452f85d903961cec57b88d4826f298452f86390a02072c0e98137078309b41e0413794ba32bc2818cb718e231742dc8cef0f42295c6ec86af06661dc44c78c67128a04da28dca610ff626dc52d856d125e146c06c87d10be905f638a817d0e1d14d60e2832916ba2da45c94483866e1ff2118c7991bb21f944528de1141631845ae8308839729740e5887d0a02298c52c8547041a071456b8a5b052e28e41a6420d8992071400a85988397376452e84f50d5e32bc1998503131e31c462e85b9196e1e8428a8cb310fa298452f86f11b2a35fc3a1885910de18f452c81cb14ca171452f87a109ea35fc72b8a6314c232bc4af88231c2e08343b48767198a21dc41084831cce08c2106ca61041a297a241c78314c217642ac82cf136e1fec4cf824b090617042b58ab4841b17644db8a390906175448241cb90fa14046ec8c7118ba16e46578503196e1e8428a8a5d09ea33bc5ea887d0d5e0ccc4c78cb314c2297c3788d951afe1d0c42c886f026f18f452c8dd90af637840e28cef0b8a0f6c50987a11cae298c5308caf1cce2c2c329882f0f3a299409b82970c3a1c8c0c6818b039614d410641379bb220bc3ce8e670b8a0f6c72b8a63026e208c10645358316063452f855909922bcc3fd899f08b203cc20a82c5067e18343dc420d9bda214a09bca5f0992298409b818d03162bcc22c8849041a0cfc306420d94be267c3558a610ff615642d28535058a10540a583830bf230bc49c41378d5629843fd89b70cee148452d8c2f0ada0834497813690fb2984421c63914bd08c66ec82308fcb37b43cc8df70f3a2292281c6af0eed12e65b984430b5231d434c8e7b1086140a030c845131d01260248a5d00c228820d6c1ad08de10ea25ace8307bf282c5b983de892708fc3ac838487bf399c72b85c510f90836530892f0fc9018656389c700c22544106849314ba299443f815b07b62b242468a0d0d6e109c1688b7118be297c44484b8841b298c03083e107be124c4e38951158e2a3c52e8a6514be267c25a880310120b242a48ba7041a2692547c06107b6271c4a88a5f133e17f226dc3bf09ee136a249ca6114be01244cf806112a2271c3fd8a8f0925299e32d8496896b2bfc25a49c78092297414885050c5d2716047804e9077250c41d49c19cb639ec1e3c3c70c6a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247200dca65014202e452f8a5b14b202bc70b80571bb22f443578caf051635fc677840306662b4c5f3898f18ce1e9431e8a630b8a365c72b8c5d07a2267c0d48b1d003602845308a5914c6015c2c089d1007a0034387403d94be267c531808d09920cfc1588a3f0e7a01fc56e806300d2052c162836912f22d1a00dc01b0a0213f47418e67155a3784171869b19861aac012401b9cae385c6ec8bd10d5e32bc1458d7f19de100c19980a114b2296c5698be7131e319c3d2863d00ae0ddc6cb83d1163a21e43978c5d035229842c08a6313a213246f68a0b16e6069400682ed03062db40ff861d007a0ee41df82910512010466180ad00361a6c052813105c63784062821b07b62c6a10dce83006d069652f899f14c60cfc1588a3f16120b2439e807f02d6018c0a582c5168e1ac465f4025838a0092062c08d046e0dd406240578142015c05cca2114b9015e5328d971afe2f4452c8a5b15a62f9c67783d11b12367c6ec86af195e0ccc4c78c67163a0a2c20187a50c7a297c2e28e57015e385c3348e83046237b43cc872f00ae13f473388a311ee1a646f080ab18c210f45b2875280af015c53184c90142298424681a5039e0ce40438a5d04360adc16582c3062a02e41b241a594c2028453189d10d91015e118866914be296c5308a59015e385c6cb8d7f17a22b4c5f38cef07a236246ec86af195e0ccc4c78c67163a0a2c20187a50c7a171472b8ded00ae13f473388d880af29640508a6114c616044e8805705621cf41a5856f0afe14fc2b98297034a18722bfca5f14c602842c08a6100ae29644e88a5b05620b242b782310cd2267c54885ef070a17f2118c0a10afe02845318a6113a214146ec8a5b14be29640578e170cd23a0c38781cf02d6021c6f68d971afe2f445698be719de0f446c48d9f0d5e32bc199898f18ce2c744cf828b08061e9431e8bed0b8a395c30e8187168e052c3d683dd1cce08c23d6c4c91606086c52e470f81421414364caff0c9d19a605085010ca70614327c61d0afd161e0a584e08acf29643c185668a2b1e8458543d1995e317430c8cb707a232bc22943b5876a296224dc5d3118508c624d8abd04610c1e6bf8a5f1b2e29847018e0506ee238438742bf9afe297c6cb8a61195e20cc7018e0506ee23843d08c7b16ee0c1a0e3ca5f1006071a013ca5914be24542ac85310b36168c2a482be804b009c012801f0992192c5c9814b168d0b8e6cb895b040e0b8a15fca5f133e148415f44238846107a212ccaf0a2a0f5a209c64f0e32161a050c0a114bd0a2e1998742850f0cf438641fb9cae1abc1998503131e319c3b88cb7199a2f54374863d1b2e2c743cc872f14162dcc60288a7051607ea0afc42715921092083c26d0292071426489d10a3600542ca8a930bc604fc10c8321009630042a182cb0586104c172846f06dd02860508a590196041c52d8a5d1d0632bc2818cb70d5e0ccc4c78c710f4218e41a68cef1cce1dc463387a502be194c532826d029233bc6cb84f709de13f40e284f514b214142e28e57015e1bf470b8cc5199a2f5464e86c9050e146c6eb8b1d094f21e439788a30d3202ac21e86971cf630145b98a10850f31046778d970b8a395c65784a70ed20a1c5858b5b1b162adc4c388c51bc635fc619465398ba29945e886af195e0ccc2818a59020e028452d834d19de1dc431c898f18ce1e9465b8a5d0f4231c42dc8b1f1b2e3274378815f0a0a399c27e84f515a63a0c2e28e57015e1bf470b8cc51616362c55b8987118a378c61b8be682bf041c0508a5914b61414733834d19de18e43d084fd1d06171472b8c7117ce1da46bf8cc514ca057c0578e168a3713244e88015150910ee6c48a0b1b3e2dcc6308c590a350b7621d89d485330b2c172415f995e1abc1998503131e32dc28a83d71b2e2fb46ec874308221e9431e8a570cd20d5414c41078a02028652f8107019612040af83db0f5a0bac4cf858d13a229642ac8a5b09921aac2788a5d038a19440ff86770a7e0ee41df8a65054203cc004871b05ba063422c8995067e149404389a1014231aa16ec0f3038a132452c847908ce11ac5d486531526024416e8b688f5b29643c6ca5b0c111a7e1628091113e0d9233bc1c5099219da2dec5b10b7919de33b8723132a021c39e81f70ca50b7616e888d0a61126e4c38799114a1f9424d8a0a8c1302bc532415f8196041c5318a5b0b1a057c52f8a5d05d6267c52c855903a212dc3288b33031a012c35586770c12148446080f30122168c34f415f94b2299452d815f0d9702bc52f415f94ba032c0838ded14c6299437e8dd7195e140c65b86af0666263c4f88743082213d46628ccd14b2296c2c6835b10421ba431e887518e231742dc8e670b8a1e8472b8e170e5e228c52f89151afe26b46c48a0b16e6301435587590c1a2d5c6fb8de1099e2c2c67787830ba223045c5880302bd19a66c48d971b3e19a2329c1eb0e5a0a0c07945d98bf21b2a2bdccaf18662dd45ae896d046a1eb2278c6ab0f1a1c5c1504355985626345ba8b5d046a2f52083ccaf0a0632dc6628ccd14ba13d4083882106a90d6e638857a86ab2f442ec8a58820f299452c81070497297c329410786aa29744118caf0a0632dc3578333131e27c43a184110dd2297c31c8d97193a1bc470b8a5d06aa1e845328e831cae31c437e84831bda) (ReplayFast.packedGroup 6 0x158412d864083d7297c5e88a59099e300c39586650c72259a0c2ce670b8a228c306416380d2297c53281631412141428089a50e6e07aa0b1ca5914be285c5328a5b02c6299452c8a5f14ba285c30189d1030a2a9454281f31281061652f8a5914ba285c136866682c729840c2816283e705242648695010e07ca0f3c53303ce31845ff8de1180602b46198b7300ea2cf20f5ca09134a1cd424a41e78a6613ec6308de1141637dc5b984430a8d071e5ab8b1300e9058e3fd8162818b297c4cf8a590f1e0c9406241bb82de1b0c52c84a514c604e42d389150aaa1584576853112821e2c14b8b39050d06e611d8cad09c904c62d3845f026106a610b81fd09c9031652f8a590ab21e3c2d280c4834b0ea413b82fc83472d942bc418791ca207c1594185847e29843fd87590ac61f5433e410381f6040a0b1ca5b14c224bc2b68ab501b2040e081868e8273298c48a87bc820f1af43364069820e01a452f81b882631f14592411d8c72365a083ca6307fe2972062c2b90b4214c2034c4fd00d102de3638809130501d64178074815b32443ce40a99bda1e62034ca59002a01a40568a5f015202441368a4e815b120c52e40a994c62fdc19140a58e2a1a2435388828143296452d8ad317ce2f4465b81b305a502365e88a5917e101fe194832d00fe2da41db407f865a2dd429a406994be29642ac801514ca01a452e84fd090501a6531806317ee1f2c48a8a0719321a0c3e485d880c7297c53189350f962454503850917d5015e2288a6280a3147c20684e4808313f4599403d995e1454267403789621b32013cb5d04662d6a00ac02714be005451c851114b2009c52d8a5f002a28e43cf831107cd009e52f80150a26005452f80270a220284329402794be005431c80a10a0a194a00dc46f082a106c05b844d056d005653280a114c2296c00a858d006e02e200ac0a114b6297c52c80af1c2e005437e8ad300822d743d08021003e35fc2e28d971cae2f443578caf05160ccc62e8619196e263c42c848717ce2fc42128bed1962006c0c3818503062a9c741834d19de00f401383d109fa36247338d9f18c2261c25340278142006c0c28e83154e060c0c38a59002a01045ae8021003e35fc5e886af195e0a2c1998c5d0c32263c42c84871b2e32dc3d08bf1084a2fb46588be714b62b4c72b8cef007a0f440138a5c8083299452f80a1003605bc4cf8a590ab2061c00a891514b601041da824704aa309c52e8091000a3022020c0a114be296452d80af1c2e005437e8d7f0d5e32bc1458333003605bc62e8619131e216465b81851d062a9c0c181870b8a365c72b8cef18ce1e945f6803d14ba331427a81c5199a2f546c486f11b3e009c27e82451cce37b443a872f11461a64055843d0d2e39ec6028b73141626344c38dd718c213242ca83b712d9009e0e28a5f14b202bc70b86fd0ab2267c0e38581122a35fc2e28d97166605ac3918ded168e148401385311012166c2d1811d070a14cc4d288a1008100f66cb8d7f0d5e32bc1998c5d0c32263c6778c6717da0a2c42c87a50142297c52c80af1c2e005437e8cb70ab2160448a8e570a0a37b452e8cc509ea07145998ccd17aa1c8c6c486f10a4214c46cf88750b461cbc2998c61130e0f7a00dc0a10036005452c8a5f14c204e43dc403794b200961a68a5e8037006c05080b8803729946cb8d7f19de2f443578caf0666263c6338bed0516100c3d28a590142297c2ac8015133e071c52d8ad300c624542e28e5710fe1bf424d8e1700ae13f42808e8317ce0f443788a5d0a76009c2988ded1012166c2d18549070a28142708533023a010445089ec802b0094050801b14b2297c5318a6113a212342c080150a3609541238aff0a0e021c1b040158ab21e0c4cf86b50376014426485ad039e0054043873d0a0e052c0f5816314b9009652c80a114c6006c52d80251c2e2b4c6ec8b5d1b2e2f443578caf051635fc677840310de18f42c08a6113a2297c00185c51cae0ccc4cf803d1bda01a40c3851b030a060c5538e83067e28fc4c78c6717da30ac3cc872f17ce0f446c48d9f18c237846fb879d16e6023403f8e05006d01fe52f8a590ab22c243918531034602a2034cd971bb233bc5e886af195e0ccc53184c90142298400d89d10b0216b400a898f18ce296452d8ad317ce0f4458e8b5d1afe36246cf8c611bc2003401e80251c2e0a2c201886f0c7a171472b807f1d0602340508a6114c6006c2c089d10b5a0034034408d89fa12ca03fc9d10a021c8452e406994c629844e880a10c4a297201eca5f014229844cf8a590ab2298c00d8a5b004a16044e88051000613242468505007a018c0c3851b03062a9c57f833f147e1c8c043873d1612268456e85310526068c36c834b074a052c05481eb00d22a4429f83bf0a3e0b4418a832f06561f9c5b480c70d3d01a652f899f0de61722031c50500af0284327403d8a0a297c4cf858113a20f6c17584890b1a1164147897d12f607fc23c846b0c3a0cfc51f83b905362c2456e8b67168e0b140a58c6c804b297c304401b8036297c53184c914b200f4012814904da079c52e4025933e1ad40128a5c807b298c530801b0142297c52d848d007a29741488bbb09b613bc083403d8a86296426485070ab2267c3c186b50296297436c803d16060f6c1a64041963a10ea01ec0290e3a)) (q (ReplayFast.packedGroup 6 0xd452f8a65007a296452f80350f0602945328a5b0ba21e7c2dd80630a020bac0ff857500da0ae201eca5b0d4e1e0c0528a610ada17041fa892f007a12443e887e302e21a0c373888280db28e43ac86470e7e14f440187cf118d018e531887f140e114201eca5b0ba215b43fb892f0ae216cc0c3403594ca031452e80630a0200d401e8679019500f601a8015007a299452e806d14b2018c52d892f14be1fdc0b68a630a02269c2ac89430ff61aac278800907ce13b461f8a2b13a219dc2958633021a1a0c4ac8955133a2864316813b095900f66f68d7f006a297427a8cef195e01b462e8619196e33146668bd51b12018c046803d012e31c4532806909ea31743d085011c2e296400a8a5f134e15643558c3f195e35fc2b58de31bee2f4430c8cb7199a2f546c486af0666263c6338973130e02b4145840312ca2bc40548b730886296452d8ad317ce365c00a8e6701420b3c03a8e671afe297c5e88a59122a1bf450387cb126a32645ab897b0a6631d428b40759bb201d44158c75057e229c72e8e691cfa0f1a04bc06314ba2fd2031ca5f0c7200d400a806912863a0c52e84f519de32bc0368c5d0c3232dc6628ccd17aa1abc199898f18ce35fc6c489730516100c4b28af11c2e297c4d38a590ab2018c2828e6714ca04c4034803500da29940318e6709de13dc2828a5d1c2e317467782911bda35fc52e84f5195e2f4430c8cb7198a33345ea8d891b2e298474186af0666263c63389730516100c4b28af1002a297c52c8a5b17ce2fc4569869b007a300c4c380a9012e250c74186fd10fe281c50589f516e6087410f8223020d025e6ec8de1015a37dc2e28b730886058c04b8b5682630d6c27886ab187e072c17189b5135e261c0548ded026214144a18a5f0ab2245443f8a070f9624646038c990fce2864294838910da0ae2098cdd91bc202b46fb85c516e604c4221843116ae058a098c91b05d1041e22188290ba9018e01a8a5d09ea33bc657806d18ba186465b8cc5199a35fc52c8069002a2994031835b05c61aac52f8559134e30fc3d08c711d06385c73380a197a2186465b8ccd17aa1abc199898f18ce35fc6c489730516100c4b28af1130e02a46cb8a5914b62f9c2b58ad31bc602b45b98443020e151c7018e0506ee1bf44708dd91bda111c05041079afe297c5e88a59105e20c46ec83b30a65025e7018e0506ee2b7c03a4063806a297427a8cef195e2f440368c5d0c3232dc6628ccd17aa1abc199898f18ce35fc6c489730516100c4b28af114b201a400a8a6500c6365c6cf8bf1007a261c0548a5b15a62f9c34d8a61091a0a4426d8e671bda3a0c70b8a5f134e15645e086ab02d61c8c0c1817f0a42099c1388b47067e1a0c4d08b09074a0fe42a78531087e166c2c98dd903cd018e4a18a5f134e15645318063122a21fc50387cb0f621a0c358871f012e0e0a05cca63140e1c2a050cde1015a37dc5b9844302c6151c183807480db041c01a8a5f002a01b4043c805146e16ba013cb75004d01b601a806d019602e2036c1070142298c01a826d02922ecc4e8851b152601b40438263013e297409f81f503f2178c14a804b0cce30042a184ef05860b2c213832108f60dbc17240a1806a005403489430292299437e8e831c2e09b46778d7f0d5e32bc145840306662f9c05086f518ce259405c8c710ed2114c6c4897315e2297427a8cc503d6261c43c816f0a0a13dc27787570262050c5cd864b1526274428d835906ba021c190813f00960adc2a1829882df297437e8e831cce385c6f68a0b16e6110c2a38df71bc2375c4e8820c82c731d44288505097104c637e8dd71bc22f7c6f68b731bee110c2ea41078a020f0201ac03514ca031652c824a80cf04c415c4035806a297c52c8a650926296a01aca5f018a00d42898a60806b03142808e8300d214140b18e1719de297c52c8a651cce00d40338a5a806b1af43c785130d561d3c28c89c9118225bc27087610e6e317c2bc80350de626946ec8ded198a1d3466d81fa80cf37b42e28e6700d20314282850114ca296452f8cc5020e37640b18e571d06385c6778d7f0d5e2f9c0dc8069018a14142808a6514b2297c3ac810714c629740b78291091a056c13181af050609a4033815b091a1d6411f84a50d761bfc37d86e30a7a2fac5e485fd0f2e286c50c8a47132207541058a6b15920d2c320842712460b2c29482290f5d019e3b087030e0e1c1403387971792224c29e8ba70951019e246816f0522056c0d789d118c613dc27781d50416019c1098ac90696109c2b982cb0a7e06ac15b878516fe089c18282fb06720e7c0df84e2837331c428182d300c226a46668c67089225946c489ad0c7a02a4556872f1bc2228c34c80ab087a1a5c73d8c0516e6282c7018e0506ee238463d8c611b3e144c6cb41078eb208fc2d38915141a21fc4d28bc9097a2e9c36287bf116a2c92062c0c514be29645328107018a0f0443e410794b629843fd823f0ac61f5408340c594be29640dd85590f1e299403484a509e21af4355899f139225bc38d8a5b047e1d645f5853d018a244429481b917922b942db8a330b4216c40f2888d0eb6172a0ddca5f00d2299452e81bb13a2250413681f30b3106ee52d8a590eb208fc53185a7122a283443f8841134a2be453489ef15da28cc07c88b3116e19f43de85b70376) (ReplayFast.packedGroup 6 0x1e9c1a18341132a2b340ec846708d626e43da8b2b05a20c2c2398889006104e652e81c514ca012452f899f151215e4017896105d62f5c70b8d9714ba041462e83bb0eee31c40308ded046a1aac3d080d314c6375c3de8139141a117c1d78913121e1e9c5e989ff15da14fc2dc853315ca296c5f3879b000a002417a84110f4a33bc4938a01046e32744c68a0b16e6110c1ed81591cce331452e8437086626e4091869104f21a742058c511cae09520acc7b50fde286460685c7006626bc37684a10e8a1b72069c2eb17ae04145a4800d066a26541ed82f108f2076453884d3020a26e41ed80d314ee054c0ac828f067d07661358b9481a729c4115837501a503661ff80bf94c6283414c409d933e299449486a9070a090c2d9820280232974532802f136e004404e8a5d00220774532802f01b202fa04ecc9314c621fc0f04011936e29940178961013a2acc0ed81d9002200bc4b081d3063a02fc0178a370092274452f8a41057a235452d899f136e1aac2b684bf0012090c30d8ae50fa22e0a05fca63141a0a6452f401185060bac5eb81050d56321c5cf8011051e0634187830d04be153452f83d9133e1b6438e83db05e21ed44dc811f0a8609ac112409d94ca00bc4b089b7050601244db802f05d6041453286ab075603645eb89a1173e003452d8335061a0c044ca856d04b61c3429c871d02ba0f6c17885c30f6a2a5405f809c8507298c0f0ca0d14be267c4ff8ae509221f4442e8a5a81b326dc51b89d114be288c4a689b7133e156c52d856d0d520e1454582c90b662d3c4ca825a805f298401780d90bb629940248a6114ba0ffc53186ab14b60784497856d141a26dc473887f194a297a12fc2830efa097a17ece671cae171417e40d994b603640178a5d14ca21fc17a826f0ccd08ee40a880f0475036606c85db14c10366532830301b2297a181ca5b14ca298c017804914c226dc355856d125e158c3f087d1057216c41378b990c46299c320402f805e21f217ecc0513750bee21e85c5008500be0178041831a062c0208a5c805f11945328a5f05f62994232818b031a2c64447802f14b50bee53087fb01b226dc53187bd141a21fc3d389ff0a7e1b4a17ac73314721f644488c7c84772e9c53e402f8092298440889b70d56002449e856d005e12fc18e861b14bd027650f809c83cf08ec23f87bc8347282c0d181e6850f2f9c52d8cc514ba31345a18a3c82230a1c3548a610ada249444787f915160acc2d9824306fe137c1c7828b05061eda017c73514c21cdc2b68111005e297a174ca01135a09a63978a0b16e6054673385c502a1088e615826881bb18ec06e81e70445054e53b87b502a6332a045c08b106e039c1418b2685c717cc295411182222982169ca650b62183c28f42cf8852121215fc719176d0a6e13780288533267c544823a846f331452e823715a908ee11d8a62852725fc281428b8d0e2eaa0efca6116a215b424781df0ed50a266eb89ad040e375c5318a0b0f260c0c1b542878aae1c644e1824484ef325c1194271829614aa134c0dd189a09a2136cb4d09cd09a6056822284cf048c1258bd484ab313412a424b8a0631c4303824a845f08bc538426388ee10aa12acdf7180a2d5c0c2424b8f423112123c6e70dbd09162ab8cd28477240c43d40698fe601a4576419b989a066c0dd42378d4a31c462e87a1192e3112013c22f004d08c64ca8666841b08c454c41eb8f2e2f220eacbd5193906fe45381bf03d60fc421e81d50419002e1e4800a846b21140054233962e28d2118cb7516ba08d20f3ca0b015a1bf40f3413b827602b46fb84408453154c20942279416088a0a6c14d07410876397821c84471cbc5b98150843f296c32685bc83771a8451e416d82da2ed40c341ab8a6e27340dd81aa82a330143e181af0086054210eca0b11462dcc0d78c0500862a720cdcb7516c2066a10dc7831715082e70b8b731bda082a10bc2970f3e2502109c8cd11922ce43ae41e79bb231320d9c1bf0357079c0d583f1036608362e28e788353298c46581a91079082e6028df700862d5c0d58a6d07e239e40d941fb835606cc1f840dd9bda061a06acb1707ad034e06e80d501a50416245829509b50036006810483e71a9446b8a2683d739f431a41e79cfa1f5a0eace7d0d45010e73d87d6807f010c01f41bf9cba39a20ddce5b106906e66c5897283673a0c2f641af9d061a620d5ce83079506966588798830f21c43cc417f8c7a1e620b8ccb110e905be438887482db21c443c416b98aa1bd20b1c8171315050e40b8de2827731846f1402980521852098c8070ad1035e06e80d6821b13bc0d2410783b2318a004c9330011040620889448197319c3b88944818b27e450c89f680c7018c5b940a9878a0ada052cb1d135a365c46d8d8081430be457440978e520c7a046c7170e361d8a03ac88b18bd01b60d9850280d30b146444067922a019a01ec5590f1e267c3558100806b28dc51d40158b12296400a80350efe296a00aca65002a01a401a803d1472250c52f8997016e16bc4018577134a29644fc894314721afc3b089b5135e265c05b85af100615dc52d85d10f3e2bbc17a85bb06ae11d449182d90e0224e44068a0f057219fc24a403d94ca296401a803d14be257c530858d0acd00f652c8a5b007a00543bf803480c70c24505403d94b2))) (q (q (ReplayFast.packedGroup 6 0x2dcc505863b02c62dd4091869c803f019c52d4001809231741dd87770022297c4548cef135231c40308c670f4200f45e985b90f461ba438a802f0aa22974355827b0cce27240328a650dfa21fc6f68a0d1cce331416b80011136048c00f818d03a6290453c86ed07de05740198a5a803f1fac14b8a5b17ce305c34e83f31b2e06e4628816f00ce385c0698dd7131a282c5b9844300be395c602801f0309019e43f8a0d100a240c51b892911fa2dc42f08a8b104a0e1444487bf0e8211f445a88ae8003004438a802f0aa227243c4879110fe2834530800117de08ec5d3867d063a28742318a1b116622d42df406594c6004438a86ab14be09ec550802e8003004401e86ab04f61c5401783ab04e602144548667133e29844db8639126e2aa4232818d031626540e98b190002156c0888a5a806b2d34574895105e500be4cf8a86803f2d5c6fb8d7f033500460088a5f1012200c402899f15120bbc52e8a65005e1aac4b08ba7003e13646498a630f7a283422f83af104e244c4878b5915da12641c28beb14b612a4340800902ba05dc36d855d14ee1e243a485c70872202a00fc01114be20143fd8139100620245d386ab14b6007c677877d185a24c40d88c0b09521a04123401f809231741dd877718e2018411a87a10022297c402802f17ce325c3cd84110ff61e9409c8a6512c2385c4cf8a890af2365c6f68237193a007c72b8d7f040e05bc39782fd16e6282c4c6863b1bb236b42998a0d103620744ab401f8022297c3fd880514ca399c09c85c51c2e267c544857901b10046532804914be267c544857914ba007c0088e6718ba0eec3bb8c7100c233146f6802f046a1e8431c8d9707fe17145558a631bae02fc61a8e1709ea16e43cd8c4508221e94500805f1cae1cbc45182031c2e2f5458e8a0b16e6301402181fb1cf20264536401f8022399c0248c5d07761ddc63880611bda299411a87a1006a385c52f899f151218e42bc8d970b8a083c008803514be173c4da89af091e29944cf8e17005e258452e86ab0756268419c801f12a20f8433a8983148a28e40ff8a5b17ce019429f8a651b5636b4299806710e616c43cb87b311ba059c0b281e50b8e076a033cdab014230d2032ca65133e2a242bc81591cae01244cf8a890c72365c62e83bb0eee31c40308cef18ce08dc64e89a90f4a29942bc8ded02e2053200fca5d038a00d40088a5f00ca296c04e8cef003d01960088a5f03c201946778a5b005e35fc024801114be18e46cb8c5d07761ddc638806118ce2fb411a88590f4a399c01a8e1714ca267c54485790b8a036407387970756268419c8a450b9e123c52e872512c204ec215814f086e0b545a98c3500ce2f9a107cdd70b721e6c20887a51402036472b872f05fa2dcc5058b1d0f46080e67781e1813a296a0edc5970f5505662e28e6701b1007e00f80490c72008462e83bb0eee26a42438c7100c2319c5ae8d9714ca267c54485791c2e37b45f38237193a05c40ac8a65133e2a242bc8e670b8a385c06c41599cae053639782fd16e6282c31d8aba8277395c53285791bda0b4417b84e51b56117c0b88dd90e5e30ac25a40e7806a00bc0088a5f0092173c247899f1512385c52d809d17ce33bc09d40d9809231741dd877718e2018411a8d7f10b218e46cb8ded14ca1aac3d08861058e017c6778bd31bb2319c2dc87a517da1e8c500898d040e282c5b98443114606bc1f8843d008631d45ab808b9bee0a1a032c011006a297c02486391b2e173c247899f1512385c532802f12c231741dd877718e2018452e82350f4207fc52d8be7192e1e6c20887a5013a33bc11b80e714ba004452f802f006a296c04e892703fe14fc5eb83ab0b9e123c4cf8a8914ca2584082868d1412250c032879701b20b4421584071372102c13c4065802200d452f85cf091e2974017826d133e0b5457281ff0a7e00bc52d83ab151229944b08a5d0d561a3441d82c71412250c3e3808b12ba0194038821112d62cd410787bb099616cc643815d13ae0af45d140e782761e5c0738e57193a14fc53285791bda0be43f78dab08be05c46ec814c81cf10ac21b80e70a8505363978b1d096904ee52e8b4d04da039e61a8c7705aa019a06cc4cb029a257204ec93114722922033ce5718ba0eec3bb8c7100c208d43d08c970f36104431c87a51b2e29942bc8cc514ba37b411b8c9d02e21cbc17e8b731416263431d8dd918a2019c3e9409996ae37dc6268aba806b2994017896100221aac51b8a5f133e238c2e785b5135e26d452d803194ca02fc1d5894f05be267c51b86ab0d5202bc545809d174e24841558a1914e6171c2cb84a101221b7436c874b07b21eac32e80e680232974017810514ca1aac1758481002200c452e8a65006a297c06c40358022365c017848114ca258452f83db0132267c3468a09006a2b2c4a1879714b61aa45d388c70f820e8a04cc02f14ca258404c879708fa027452d40999cae299452e83db005e226c024899f151215e451b89611cce31741dd877718e201846628ded046a1e845a68123186a35fc42c886f14b6185c0578cef17a6319c2dc8bed0f4605c4103863b03461bdc5f3869d1866050c09d8df7180a061420f882b1bb22dc4481844511121efc3e78ae5141a255a018cbd7027207741f68c9314c621fc5068a5f133e2a245ac809908fe) (ReplayFast.packedGroup 6 0x1e94049888f1c2e0272049c0010a02297c282899f0b6a02646778d7f0142267c00085010a1626bc04940a19c2e01246388c5d07761ddc11a88450f4205ac42c8a5f133e2a2400084fd0a0218e46cb850514ca01f472b8ded18ce1e9404ec7a3002102664cf8931185a1df40d8868109ae1b7c37380d080232fb46ec85c51cce2c740084093900a00044cf85010a0a17f44a78a65001216d43548a8b00620e145d382ab04f6167a03ec5af147620244018ba680c70004280887c80bf0384071835f06ba047c20b403597ce331452e80490f4231746388bd30d3a0a6c63b401f940230ac1344011840e05fc111872f16ba018c0a8400194ba000413a801100be0d041a18a8503ba099414a8a5b03b20cdc5318a65006a012401986bf003e136452f8ba5050a0f742f1813f17ae2a044dc856f14ee05743848ad1091e10ac18587a70df21c543de407b97d6113a02fc05f14b9019e125872b104226b45058b73180a010c0fd8e7914da2d5c6fb8c4d023a081a02fc7fd002100d6019879f14b500ce53280350066019c52e403394ca004400f800114c600cc52e403594ba299400f8011000209d404c81dd14a2327c130892714b60a540198a63141a297c0f38003006a017c4d040678022000413a8099003e07745288c9f006609844938a5b052a297c03380110d56283400f800104ea28dc4818035118600ec2f285e10cfa0e141ee80f911121d8457c82d1091e024c2f5842a80cf26841d3828500be18fc2f584af06761ca40e084c480bf0e9c14281dd09b20f742f589a30e5209b4217807d059a04fa01ac1dd0d56258451b8929187617942f0838509b218fc1ee8761091e09b403e85e3057604fa019c961192628dc52f880500cd004652d801f14ca000400880350b1a027452f4011809231c402f8a6510aa297400f89611bda000413a8cef0cce327c52886c302ea01ec52f87fb100a200c4048d971c2e321c33e8a631bae167437e8d7f0b8a399c201850300c2319c4b28bed0022200c4048ba712861a2c51d81b5033225c401940119cae00446158dad103a206c5e5407b8092017c5328a5d0002327c00f89611bda2ddc16b807b14c6375c37e8a5f0b8a021470b80a117a635fc06c8a5d017d036672b8e6719de2f9c63886a500c2319c46b89a912ca331400880d9135a2dd413340a194c627cc11f87590f7e19f2042ca63146e02145b8844480f701ec52f405f8142299402f803514b5017e52e8a65003e25840508a5f100a385c3fd8d97009233bc6f6800118e2327c5c68a5102ea321c5318dd7141a1bf44ff88551cce14cc2e2805f1cae35fc201886f002230ac5f68c6700c2140a01ac861003e258451c86bf0efe297452f88031012039c5808805003e041400081070b1a0bbc13a83ab13c62a44006833516320434542803900962a0454b83f716420c2c17f834f068e0d4c08f82e5082e0adc4a881eb0069039e0e18a6281a72c7400840a194ba299452f807b14c6007c000827512c2028451c8b7916e2039c52d40a18142385c52f807b003e25840248d7f0002327c05f8e571bda31c45318cef141a27fc37e8dd717ce1a9442a840300c2319c4b285330b8a034a073c94d14c6283439880e7089e117c3de83d915da0ebc04940e7929a1afc448854b08a9036663888550806140c0308c6712ca034e03285ce817f297c03d805f94c6017a050ca5f00f6298c00f8a3712c22dc4129808594c6240c5068889129a1efc23e88b5094501ee00f800104ea0eac042801f14ca25840008a370b1a019c3998767063a01ec52d408593420cd419c8a850cce16340f0407b8e661afc51b80090f3e08b42f3839112421e02033c9d1020e1634082810d14ca0eac13a8b8d14a21b0c542833f1482296c040807b010a09844f48bc5041207dc3ff804f040a038408f8197032629dc3ed8981056e123c49f4065936e365c7338bed00c9007e52e8001003e02fc1a08343150a0cdc5318a650092019c53082750142176a05fc01f1709028635f8a61136e07741328a5b052e15b4629892f0ac61cc4529817b026a1f5432b876f0eca06c40b48a0d0ea9019e0338a5c8133127c501406794c2007c00081dd0bb6012452d82170d56327c4db89df14aa298452d856d14ca24bc47385b10c1e14ba00fca5d038a007a032cc2b0021007e532801f14b500f653087fb136e062455a401f8d562974000821714be00f40248a61136e15b43558001042e062449785650b620b543fd8865003e09d464f8b8d14a2040c2e48b070c82162c32c87bd177a0eac1fb8409032e2f0a01eca61125e01244db803d14721ccc506887f134a2dc44488114807b298c2ed817b04822244582401f928626dc2fd8c9f0c550046500821c8003000452e801114be012438a802f07fe375c53185c50d5609ec4548a5b03ba098414b8c171b2e31741dd877719de26a4638806118ce2f9c11b86e90aa200f45e98667133e399c3d08a651bda35fc10386fd00be26b41438a011cae282c6fb86f71946228c6028041008607ec73c8a6d16ae385c51b891f0b6a216a000c0651cce012462e83bb0eee31c40308cc514ba004438a82d70f4229946f686fd14be22a401e89c9005e33bc5e985511352319c2dc87a30dd2000431c8d97193a007c70b8be700ce385c2e28a650dfa0362033ce571afe081c0b7872f05fa)) (q (ReplayFast.packedGroup 6 0x74452684d914b903e600a835081cf0a5c3cf84aa81cb1b0c353885681872454072408993c2279c2fe407994c631ec4b688cf02c21fcc2668ab080d31bf463883c918ba0eec3d086cf131e25fc6598bed1856282c733842114722e9470b8b7306b6110c41088a3040e31346fb8b5718ea010c0fd8e7914da395c3e58943140e13743ab8b971672233c465877909d500e62a18a7702ba01e4388848f09cd006e53280150002074413a8a6305de296c01c817902ea11cc2ed8a610036005401c817902ea11cc2ed8a610002074413a8a63140e297c40287cb08fe2b0c527401b896e2fe4527814909a20a14526809101122a1452f80c104fa20145eb847f072e14fc1df8a6f1276000c00d822f056d00e60e88a5b042e1aac53180e705de0054000885703a2296c532827514c601a40018039002a00040e88275149e297c1d683a714c6000453f82750122022425b80c30e8e281a061c0030292006c52e829503dd00e60618a5f002a215c0e88a5b042e1aac404880300721dbc3b98a82807300e44b885771505030e25b8bf9149e05241428a5f0112006c5d28bd707360efc5d48a5c80d30bbc00a800114fe074452d8a6514c6117c0348a5b14c6299422f84e5002a030c0fe800103a209d453189170fe6024452740c3802a00040e88275149e296c5318a6508be13940fe8005002a00040e8827505de02445ee87f3099a23ac1cc8a5d027a11cc025828c80d30ae4537853f11e22f5c1cd8917075a297c07c80910fe614743a8806908de030c31b8a5c81f300040e88275149d039e53088851291038e44d828c8133297427a8cc5195e235c199898f0131032e4c780ca81a7365c46b8333131e1dc463387a501a2034a06cc0010029035e51f881881ab28fc59882b081a30b8463887a104ed02ae5b98df708862d5c01740a19216039204ecbed003d026617089be805f31d445381af05f600ba049ca63058213e2042c1cd1829020665788d706661a944c78c7118ba1e8464b80d480fb28e445d407b8c3225fc0008cae80eb298c1d583b080e70e345624063937229da02fcc5100bd018658e86271855017e6bf816280932aec0b7403994b615840858474806f328c6484035838e2992018ca01044d00be1f885050155001e6bf81ba8003296c5f3803719de00d4532800109fa00c40248c710a0a297c0178bd30a06018463386af135214046f6800710fe021470b8a0d13fe375c37e807d1cae018c3d086390f46365c3d2860714022d4c3978c7b02a22dcc5058c2b1afe2fb201bc00109fa2994018887f05e900d60248c710002141427e850114be29946f68031005e001c281887f010a385c0308dd70d5e1bf403e8e571352319c3748a010e5e05445b98a0b163a0472017c87f16e2283411f875909261b141598bc903ae22d4512400780c6000428284fd0a02297c532807d13a20eac00382750062297427b84ef005e254402f803b007204fc040854301b100be532800109fa00c4282850114be21fc5b88072800f01246388a65000213f401888550a0a21fc5b886fd0a02297c03e8e571bda31743d086ab0c72267c17a83bb0d9e365c2da8cef00c21114633838b1c2e1e94039849300ea29740e2800109fa14040248a5f0c72365c532803118e231741dd87a10d9e018443f82f519de319c2dc87a3193a14145b8807312a221541c587a50d56267c2da84451c2e04cc0048a5d141a01f42e28e571bda018c73384f709de001c00084fd0a02012452f86391b2e29940188c7118ba0eec3d086cf00c221fc17a8cef18ce16e43d18c9d0a0a2dc4039895110aa0e2c3d286ab133e16d42228e170266002452e807d0b8a395c6f680631cce1cdc5d389db17d61b042a8848f135e00bc1458037006a139462882d101ba10ac21b8c34800f0c7453c8b4d000e0374628803514620a2a03ac5b91bae0342003c00712da10cc1ba80d680e701d43a7403194b61aac5f38099012600c46bf803900760f640318a630092000428284fd0a02297c4e88a5d027e0b2404e8cef00e625344a7807a80e7000427e80490a0a140452f806314c6024c1ec803104ea00ec6bf809914ca00e44e88a5d027e2904083833f013a33bc3bf8733055201ca04ec2c914ca02742498761133e1d3c3c780a0813b299403e8a5d14c602042a182c91c2e2f4c04e895101b102763528a65001201f472b8ded18e21d844db89af1b2e0274303874f19aa197c39a82ae81b306840cf85248133297c5328001015e024c0188393007200ec13a806314c6274452e813f14821324039c02900e500c652f804901260f6401787150e36026400085010a0a1aac4cf85b514ca0024402888f0062241a04cce170002140427e86ab0a0a267c2da809919de31c462e83bb0f421b3c11a884514ca1c642bc86391b2e376403e8e571bda16e40b58c6707161e94068ca010e5e05445b98a0b0f462c72049c6ab0126296a04ec2350806027205fc891055502760308c6712ca00443d087a281270004532809314c60eac282850114be267c2da809d047e1e3c2ac875909261d3c63480a18d02135c37386e0813b0dec531401197da1714733820700222d9406e409394b631740248c710b720124000850109fa297c282899f0b6a02646778c7118ba0eec3bb8235108a2a2431c8d970f4235fc532807d1cae37b40b5885918ce) (ReplayFast.packedGroup 6 0x3bc07384b707ba13642bb85850a4e1644027872d11722d5401c407189fa296c00a8001006e039c53280f5003a177c08a85b3003203dc0778a5d110e09bc0ae807107ba136453b85770b0a149c027854280e3297400a83dd09b2041453b81370bd5015e4a5844e808728e42da403789fa0054474401d94ca010c00a8001096e00dc00e81d109fa1aac2558297003209bc52f80a700e22fdc2ac8b01122a0bbc3558a5b14d202cc2fb86050b76015c5738b8101b6037c396814b0fd20e0c38a8b2280af2c0410f880d12760f0c5f5404394be297400e80150032299401b8a5b00821d6448a86ab010e13c44cf887f00862b9c04489cf0b0a23441c289830cea276404f81a90c1601ca021c01914ca13f400a808710fe01044cf80370ab2296c3ac8915003a1aac2558297008615842e78089139e015c33083c30c1617dc15689bc8087296c2b985b1008629a405a85f700e502d62dd84750bea18142d5852080e3005400084b703a213f4255885704de05e42688bf9140601c41f440b380e6138412687e906e5029e25b80910c16293c2c381e8813f267c2e789cf16722bb2043c015000212dc27e84ab10ae0744137817909a22fe450181f907d101ce2fc82a0808717c42ff8474807f2fdc05c4037807e171400a8001003a375c0398ded0032299437e8cef195e2f9c46b8333145a263c6338771068213f40e8834307a6317406886e914021e845e9804118e2297c6bf89ad0086282c01b8df7088601dc70b8b570b5218e46cb8e6718ea06cc419882b096e325c6578a5d198a2c2c44c857a80ef297c043404398e2317464b8caf01a21e8458581ba807f299402086ab0032296c021803f14bd010e70b8042807f28dc01f40759cae399c2e2820a8087395c00e8dd700e637b400c8a650dfa33bc00a8001195e2f9c46b8333145a263c6338771068213f40e8834307a6317406886e914021cbc25b8c71192e1e840208a5f1afe18e44d68d971416081c5b98043110e22644b68c4d1bee2d5c0d5883310562c2c61940439afe00540008a2d195e2f9c677834109fa07441a183d318ba03440208a5f0c72365c103801d1bae235c199898f18ce26b472b87710dd231c464b8cc30086313410681ba80e7297c6bf8073002a00040e884fd07ba29342558e5700ee1954060809f10ae12dc03a82850292033c020819d0c72105453080a701da0322021c01d1bae010427e80190b8a29946f686fd1402282c3978b730f8637dc5ab89b1008607ec73c8e6714d901de00a8001003233bc6578be711ae0ccc516898f18ce1dc44b2801d1bae01043558c7114b631744cf863901a2325c6cb8963135a081c0b68077146e241c2da894f0153111453240778082005400084fd003200746eb8cef195e385c3978e670b8a1ff44518cc314ca37b437e8a0b16e6301402181fb1cf229b45ab8df7189a083400340758002134454240738032297c3e58041002a00040e884fd0d5612ac1378bf7010e281c4a188db14c211fc561872d081e2934038c1f914b900fe48386a9112e230a00ec015000228b442b804104de2cb41d5808f00ee00fc00e8a5e807f0384027802d032e063c01f8190803b1e3400a83ab066e13f451686ab09560a5c52d8ba119260e741778a610a7e13cc4db856d1696239a00cc0150002074413784fd14c60cdc25d8b2d0756023c46f807502960d9c162806f016a0adc027801d0032299200ec0eb0076007452f850710ae1ab4270861116ce024c06a82ef100a003200cc0150002298c19b8075165a0ff400a800104de298c46f81d109760cdc1d5808f06ce01bc03a80b5056e049409381ed018e13f459d801914c6005400081d1066e296c1d5826f11be12ec047836700de01d405a82b7009e1b2a00ccc93073a03341e683cf00321fa426c823c8083005400081d104de03940208a63066e12ec1d581ed011e237c24b807500e228ba020c07314c2010452e8015000212dc0e8826f09fa0504071828f166501ce00a810306820d0c4ca885714b60d1407c856d00e603ec4db86bf031225244ee89d9187a297a039c01506a21aac52d8561000603ec0e881070e320afc389848f02ba0fb4039871901f6296c2b084570152039407e80ff057e041c310865b092e298c4ba85dc815303ec52d8109057e1c6408385610006190c0878015000209bc0e880fb091e0fb4389815d08ae1b6c0a580a880e7190452e84d9016601ca054ca5d1582136405980a882131634530871914b603ec60b4107820e296c532892f1545041e29f8a5b002a13f408480fb14b60afc083824f14ca13f41f6896914b6158407d8015125e24a453082eb19262a6c531897515d626ac3b2811708e9042642b818b031a11cc0858a64820f03ec00a81d114b613f42558a7f15ae062c0c686ad08e60afc37c815d14ca041c084853f0215042638c80fb0c8a04243b289690db1042e49789290fea0e5a083c34b14ba136412440fb802a296c27e80e681cb041c52d80e514c203ec07e82290922297a072c107002a296c27e80f901ce15842c68a650b761c642a980e50bee115c36c410789fa005400081d101ca040c1a18341132a041c17584ff10ae299419b8a63068a0f8c25b826f14b62a6c2c6829d14be187c2ac85230a4203cc5f1893a820f296c42b85d114ba04640a08b33057a086a081c4fd07c6)))) (q (q (q (ReplayFast.packedGroup 6 0x21458c40df9286266406f40db94c603144a1899901b6037e51b88f90bf9036e00a89a113c6298417785d6812b25344a78094816f250c4cb80b70eda0a9c2bb4095812a0282057c01514c6036a054c82114f5028600a826f14ba071452f80c1015e290c524894f133e1ad402180d90142297400a8a5b0152298c1d5808f09922e6c40c814b0a0e22e2060c80514bd028635a80a112a202bc4838a5e8143297c52e80a114c21c9424780af100a234a057ca5f015e299452188c314b502be52e801514c6023c1d58a650182296c13780af009d03060508a61038a226c1c68015011e132406040b19072055414640a194ca290c05084c901c5028652e8a4301be039406c8a43102200541378925111e23f452f801514c6023c3e6890b1212240445680a1009e039c161843506622b6405e80b106e2267c00a808f0d6a223c4088a4314b6029c0988aaf043207a40a586d70ef203b44c9890d0a5216cc29740ed85020f6c13140e7871a029a072ca4301ba038e53180df880a297a06ec01501b7132406c8be514b9006e00d836280ff071406c807e806700cc00a40d78032037206ac0d903e100060008014819f036406a40cd838a0762064c26f01d503161d58014810b036404240c181b20faa05dc1cf0fb902e606c84c2816b036444340b381b23102053ca5d10cd027e06c8caf06661aba045c98f0ee20c9a044c4c105190006000842a810f31740684075932a3382038cc4d00df29946f686fd189501a604d89e48037026c00d406397521cb201bc1b10bd20aca000c001110e150a011ca5d14ca008c52d85e5025e23ec01b88d514bd00de52d85e70046074c1378ce10316063400085d300ea365c0348c5d0046074c52d85e717ea31c42e98bd30b720eec3bb87a119de000465782331afe081c1378aa90a02249c670818d0316018c01b8dd71bda022c0388a5f0702008c0e98a5b0ba6179c1378aa90a02249c00c8ce1031a062c031803714c22fd40348be700022f4c67788f511de331403780910e5a07e40fb81f50fba0fbc053407594c60eac047833f009e13244a340718046074c52d85e717ea01a40008be718ba0eec3bb8c7119de32bc2e98bd30b721e84119826f15521404493801919c206340c58063006e375c53088f511de37b40388091198a2c2c0038df700de297a038c00104de074c027889b181101be37e80010102365c62e8c710b720eec3bb87a1195e08cc6eb8b1d1bda282c65188450ee21ba45bd8e570dee298427a8a691cce226c602841d030a30dc038403785020a5413780010756023c19f84c911721cb401b844b058607dc23484190fba0f92031c01911ea28dc5308a5f1206201400a87870f962d8c5038c1b0a5a17cc3cb81d300ea00541ec8ce1000209bc280846115522a343db872d124e07d414a80bb075a018a011ca5d00ea297c037879711f223cc0348c5d19de1e84000826f0a0213a44438a5b17ce32bc333862f18e2179435682970b7233141ed8b0b016a35fc034800109d20204657808712c61a840b18ded18ba0eec0448bd30c321fb43a1840312ca061c638801904de1e8404f84f514be23ec010802316ba048c1de8143016637b46fb879318ba1e841de8a650882110c73386fd02ae395c60288d5030a365c21140b38166298a05ac54302a60a7c0ef8a6105a215b442f82d3090a17e41ca842c81670eac4e240a78a0209bc118409f8bc2296a044c5d314b5021e0398cef00eb179c52d40738f4231741dd877718e208cc2dc407194c6375c37e8afa80df006447a88fb13d6253c4a68a8b14b501a6034801519ba2972034c58d14b601a403785b314c901be52d879f0bce2984037807100de296c07c8a610ada1e7c0c486b911da204c2878a6480e3204452d8a610ada24ac5a888010402069a037c9b714c101a60948aa280b705243f8405580aa016c075406784de298c04980d6808331a440485ce807f12343924039933e297a01bc2c306de0db200ec6ad0d4e097200dc367009e01bc571401994be007451c801b1286296c00e80410032299400d801509fa1aac5d2861314c2324c0e589af136a265c05b861314c20a9c5fb8a07084215dc57a80c5006e06c43ba82130d0a00fa01bca070d06046c38f83dd0872303200dc01d008200e451c801b0e72279c3a78a5e8037297c52d8041003a00e451c86b5133e16d402b894f1afe17147338e570032299400e804114b62e9470b86fd002a000427e8a5d0906375c6f684b71132221c4b6803707ba21fc4218d97195e2f9c46b8333131e1d0c42c886f14021cbc45184210d6a28e44cf85b50072019c26a8bd300121e846388b150ec2272c3a789fb135e19ec5f9801b18ba02041ea82070512313403a405797d6015a033ca3909aa2f4c00484831bae171473384f511ae0ccc352898f0d6a395c37e874313ba2864662897f196610443d28a0114be2e943b084211c2e26bc3978bf3114635fc033403989fa296c00a8001006e039c0208a6501ea00742ef81150b6603dc07784b714ba2264443896d09ea32bc5f388d706661a944c786b500321bf46f6874303a209bc662897f1966104403885451b2e1e9401c83ab14be35fc6eb8a010b8a1ff41bc85770a4e293c034403994b600dc00e86b509fa005400080e714ca03d42ef81150b6600644408a5d110e074413785df01ee) (ReplayFast.packedGroup 6 0x6c030801880b7005452e826f10cd013e00a805b14b900a65f986e48047018c52e401b9c2e005e51b801714ca24a452d4017802e297c0118a5b0bc2179405140178182005c531801a8047005400b8a6314b6299449480c10046006e5978a5e802f297c52e801501822994447801714c224941d58029011e071413786391552296c2b6846d009e005452e81c504de036405a872d0a860f6c0fa81f9059e10b200bc01514ba0eac532802914be223c06c808f0182071413784c9010a1cb400b84c914be299452d8a5d002a0b241d58029111e036404780c1038a09bc49485e1178a2cbc008801b066a01d200bca5b12521aa45e288b901462aa467081f7031a1cf419f801681470e1448f409d9cae027428280a281572fb400f4047802a09bc047804681532dcc0348443005d005e1f282b10f5209f2009c0150026005c0e6807481431fec5308ded14ca375c038801e8063131c13c4029802a02840118028803300640184079803201e2053c01901a500be00c802e80fb006403e401f8032007a052c01905d1019600c8064814700640a8409d80320bf204dc019037d025e00c89f4812b006445d4035986600d2049ca631bae26b4024406980d2298a015ccaf14ba331427a802a806b050c01a4027804e25b2024c04914c901ae537806b0e4d00b60e2802c804300840914031802229946f686fd006100a652f8a43005101ee00a80b514b9019e64e806680931bf450840438086189c024404394ca37b40214079802215dc03e40719b5a207403840778a0a0982038cdad103601e2035c7970abd01a66eb807080cf081c06b404b8d7e143201acdf7006900de01b8a5a808705c40d286fd0cc5010652e8cc5030100ce52e8cc50f4221dc27a8820805725fc054401180222984019851114bd00460088a5e8053201404a8a48802300540088033100a267c2fe826f0d562614247895114c60364264808f0756296c52e81c50e4a22e430440118032004401580af002a297c4cf80330d5616d403b8a630992023c1d580d904de019c5188a3f019e052c079801b059202ec36d80df0c0a01041a586eb0dde1922008c0150056297c70b8a63011e13241d589a106ce35fc27c82c305da29946f68be701b200441378183009616240344011815e31741dd82e10fda32bc359898f10b200cc0148e57002a31c404087a10c72325c4b28d97002208cc677826f04b2095c02580688057298c19b802b09920054047826f14be02bc62e83bb01b232bc19986b319de37b45328a5d131e1aac0e28c6703d210440a58d7f12ca02bc4cf8a63002a28c436d8029016a03640e2866b12da385c0198e571bb218e412287151b2e15e404e402b94be298c00a808f005609bc042402b94c6005406c826f14b601ec00a8a63011e02bc06c826f014e28c4532899f0d6a010c03b833905620af42bb8a4509920eac019814b03c6051c28386d702e6125c02780e10eca1d7c03580a300560adc00282c305962b640638b45017a024c1c384ef012d024e5c080930d6a0bcc05f866f0bf1024e288831880f7162440c4077802a298c19a80928067006452f8a390a0a00cc0578c5d077632bc1998a370f42385c6778dd900ee28e4016858880ef31c431c898f1b2e022c6338ded17ce034464b8b1d0052395c6ec817f0e5e32bc17e8b73015a01565858006808b150439c873b17d500b600a850514e900a64a180af1332005453186ab014a01dc02280290da226dc33985d701b61414177826f001a278c19a8a6514ba00b431788bd052e296c36a84f316de181430085b302ee15f2014c01504de297c05780d914ba13d462e83bb195e0ccc4c78cc50d6602ac65984110f4a2984532802919de28e405780190d56250c4cc82f314c6005452e81c501b2023c06280b7134a1334423809b0296141c02787df081e1c92014c0af198a297405584f51b2e07546bf8cc514ba02bc62e801500f600545318019015e01dc7338a611bda29943558999146230fc0e284f51b2e385c6ec835517aa05fc10381a316e6110c017802900a902ae62e801500f5015661a84fb189d01165318999128601dc29f80db14c2005404780c5008a1414055839d05da09bc023c085067d011600a807701b229745318999128614fc06d8a61011e1aac06282f30eae07141cd826f09ee13bc02280e30e5901161378055062e011c02280c881c729841c68321036d036e35586730bae0bbc055c50503fd02964a1899901b614142fe88f9015e2664531801501b2297405280df0296023c05540a58032036c2828a63015e005453280d914ba13d462e83bb195e0ccc4c78cc50d66023c6f68e17018a376403d8cb308221e94052814b015709bc0e28bb2814b005427a8943133202943b789a501c5029662e801500f6036465786ab12862664733869319de09bc5ea87b7014a30fc36d817f0e321bcc2bc835b0155037e2fb82e281b7036c52e40ab9806282c00380aa81b702bc4cc801514c6036c06c808f01be0ce40728a6314ca02bc00c8015011e03144a1899901ce28e43b789a50472038e13787b701c5039e17780df015e00544cc8a5b005a17dc2f985cd0a561a0c5f58a5e81cb15042eb8a6104de071407285f70be614ac1b040e5802a09bc531808f005a021452240e3838a1d941388846805b0054137866714c6023c06280e1005a)) (q (ReplayFast.packedGroup 6 0xf244c786bf133e16d400d8c71195e002c42c8a6500221bf46f6804b1b2e21bc00280f101de0c4c03a8e570155001600d8c71195e002c42c886f14ca004437e887f1bda01e472b801f17da018a001ca5b0036005452e80010042000c52f86391b2e0bb417381c91afe31c462e83bb0eee211453280110dfa399c06c8caf131e00142828a3919de2f9c137808b18ce021c03b892717da081c021800714ba005c00a82ed05ce07240478c15190d001e0498b73088600bc034832916ea2d74014828c800b29740108c5d07761ddc638884500020364657898f0006297c31c8d971afe1aac6f68a650802001472b8cef020a022c633807300fd000e00d8a5d002a00846388c5d07761ddc42280010d561e8453280110dfa37b473380030a0a002467780d9038a02d4657898f0ee2319c0068e571286266433980411b2e1e9464e804317ce325c585805f18a201245b98443005e01bc0038dd70cd625b4011400d94ba0024677802118ba0eec3bb8c71108a0364657898f18ce1dc408280030a0a00046f68a6514be18e46cb87a500e635fc03f40098006141452f80058042000452d80d917ce0d34006801b000200846388c5d07761ddc11a884514ca03644c78be70102104431c87a51b2e004443f80451cae37b42e28e6716ea0014004400d801a00541d5808f099200d2006cdd70039001662e802118e2325c1dd87770055000e00d802118e231741dd8777046a2114532800101b2263c0028be70102104452f86390f4a365c008887f008a395c64b8a3900062dd46f685c51cce00ac004cd7f00cd0016001802118ba0eec3bb8c71108a0364657898f19de1dc46338be7192e021c3748a5f003633bc0008039000a299406c8caf0d561e8400886fd1cce18e46cb8c9d008600cc00b801514ba296c0e2826f011e278c02388191462016c151845b044209342fc4003802e297400a802114ca000406c8caf0d56004443f8e670006008462e83bb0eee31c44228a65000203644c78235002221fc5f38c97010210440048a5d002a07141378a5b0756023c26488b9004900266eb802b001a0062001ccef04de071452d8be704c22f5c493800914be18e44cf8029051a000c01b83ab011e206451888b900b603cc22d891509e208843ca860b0e2a0cf412682b905b21f142e389fb115d00de00d808718ba0eec3bb8c71108a263c63387710dd2299400886fd1b2e32740218c970f4200ce6eb8b1d00922dcc221802f00de0152014ca5d002a006c532800101b232bc010808718ba0eec3bb8c71108a263c63387710dd2004437e86391b2e32740218009020a1e8443f8ded0b8a399c26684c9098e13046eb89b905b6029c58e8e5700920fec3e58b73005229740fa81f914ed00a6221805b005e02445ee8ac300de0c8c4668913000e2f4c014401d98e231741dd8777046a2114657898f010210443d08c97162e2994008887f008a00cc00cc5c5003100360228a5e800300745318015002e0bac280800d000100d606c801514ba09bc0e288b8803b007453240239afe00d200ec01714ba005443f828111360bac06c826f038a1634280810517ae0074000800d01061cb40118c0906420b6c52d8a5f0b8600244cf805900a61c7406180e909e20e0c15087950d9a052c594860b0ef5000600b801514ba000416682eb0a022f5c0828651038a09bc06c83db11360ac44ca828f08f203340444001802e005452e81c50a0209bc010801d05d62f5c082828109020f6c2158001022610cc4dc811f14b62ea431b8927056a1e7c02e871d009a305c3184021802a29742748a5d00fa056c35a8a5f133e28e42da80110842296c532887f038a0a4401088bf0ff6163c4c9884f109626cc42688b1129e014466780368043297403e810500da31741dd80d9195e0ccc3a18d7f17ce263c42c8a5b14be365c03d8951129e00fc04c87a514ca004443f80451cae28e46f680d9012a297400a8291038a09bc17086b5133e28e42da80d909ea32bc662897f10420d3402b8bd30e761a6c01080b0812b026403f407b94ba006c00a8d97038a09bc1dd80d9195e0ccc3a1898f10b22994008887f008a395c35a8a3900f6267c37e8761130602643d28bed014228c440c86f308b501f652e8015003601b46bf8a6500221bf443f8ded01b232bc62e83bb066633bc13781c5052202d456e8a7509de13dc733815b091a01f46cb809518ba186204ac98f0116025452e80151286395c06c806d14ca07141378add00fa365c53a84f719de35fc6f68caf18ba0eec199898f0116319c020807e812b319c5f68041040e010c03f8e57140e025c35b8027069218ec40c80490151021652e8b5d042a25b203fc015003629742e28e6704de004437e80a51bae023c05c84c900fe019a03eca5d002a297c0e2826f15ba1442022c011008a01f2036ca5d0036036451080f9147201ec06e8dd714c632bc5328ded0dfa2f9c46b83330e86021472b8843028a365c4b68d7f131e025452e801501f203645108a5b14be0d345e98145195e2f9c46b833309ea33144c78cb3177625fc08280b309de01b40968123035a04aa04ac8590f4a02aa042ca5d144203745318a6510fe03e451c8095008a297a021cded008501d652e84f5195e018e662829319650066532801b1bda004437e8e571cce28e43748019014a2c746c0889480c3) (ReplayFast.packedGroup 4 0x134402d84c7004e002428285af17ce395c0f9898f198a21644bf8cb312ca02945ea800519dd002652e801501b2000c00385e30106016c10c81c509a2131c2c1814904fe0024000800714be0bbc24785ce8013003400a8a5d0596071406c8003000e178c041805b0e4a2544004894114721272006c38d0076003400a8a5d0036071400080210d56041405a80d90006001c2f184d1098e020c02d80271afe297c177804f1bae31c4657800b0792299400886fd09ea37b42e28a3917ce1004662898f03e6395c4bf88591966259403285ce801b250406a837d01d60164090800c801329740fa81f902bd001e00b8a5d002a000c0e2800917ae006452f801d0006002400c8d7f002a29740008a390042000c06c804f1bae041405a80b309ea001a00ecb8d124e06540064019802a0eb42388030801b005452e8105016a02cc0e280d9029209fc39482a5137211bc31482dc8013005452e800301b2013c6eb8105016a02cc00084f5004214142778a5f001233bc6bf8007800e0012004ca5d0036005406c8caf004231c41e48be703e6263c63385050006013c6eb80b5038a37b40008a6500221bf413f887f0b8a399c31c8d97011628043558041193a2c7403080491cae2dcc41d844300e200bc0348aba800f2dd44b68085037a2d6a002ccaf18e2))) (q (q (ReplayFast.packedGroup 3 0x28045b9844318ba31c464b8a5b125e15b41378aa9052e33843568e6710fe1e845b7818902ba2c2c0be806f18ea118422e809b00d620cc01e853316fa20aa006cc67020201fa005c94313322622004c007000a000400d801514ba000c7338a6314ca1bf443f8ded1bae071404f86b304de33bc31c86ab136e3604103898f18ce04040498a0116e6110c04e802f0d2619c40348077145628cc6d58dad16c221a449b886b107e296c38b808d04a1001e06c8cae800b00046ca400394c2000600a8a5d003637b40008a6500221bf400184f5004231c406c81c5016a0414657804f0792002c6eb800705de178c52f8d7f0106) (ReplayFast.packedGroup 2 0x140e280130a0233840c6846516310016003801514ba000c0008005038a027c3598cef14ca37b40048bf5005a29d427b86ab001626dc001400b863636040058e57131e0032004c003136e036400a8a5d0006001c00d8001000a298c6eb800919ba2f9c0408b1d0092299437e8ded19de071404f85010196)) (q (ReplayFast.packedGroup 1 0x4002800314720f9c52f4001800200144a78a5b11223232002c01514ba001c6778005001213a466e80728013000c42140058006210c00b8a5d002a) (ReplayFast.packedGroup 0 0xca650006210c00a8a5d09d2))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 7, ReplayFast.get4 done.1 0] = [0x40000000000000040000000000000000000a0080000000020000000000000, 0x80840000000000040a00000000000000000a0084010000820000044000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x40000000000000040000000000000000000a0080000000020000000000000, 0x80840000000000040a00000000000000000a0084010000820000044000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 7
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40000000000000040000000000000000000a0080000000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x40000000000000040000000000000000000a0080000000020000000000000 (by simp)
  refine peel_all [53, 91, 101, 103, 182, 242] 0x40000000000000040000000000000000000a0080000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j14.mp hpred)

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80840000000000040a00000000000000000a0084010000820000044000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80840000000000040a00000000000000000a0084010000820000044000000 (by simp)
  refine peel_all [26, 30, 53, 59, 76, 86, 91, 101, 103, 173, 175, 182, 230, 235, 243] 0x80840000000000040a00000000000000000a0084010000820000044000000 hsat ?_ (by rfl)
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
    exact (j6.mp hpred)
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
    exact (j13.mp hpred)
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ false
    have hv : Q7.OrbitH7.ext p d 86 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 121 ≠ false
    have hv : Q7.OrbitH7.ext p d 121 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j14.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 (by simp only [e0, iff_true, iff_false])

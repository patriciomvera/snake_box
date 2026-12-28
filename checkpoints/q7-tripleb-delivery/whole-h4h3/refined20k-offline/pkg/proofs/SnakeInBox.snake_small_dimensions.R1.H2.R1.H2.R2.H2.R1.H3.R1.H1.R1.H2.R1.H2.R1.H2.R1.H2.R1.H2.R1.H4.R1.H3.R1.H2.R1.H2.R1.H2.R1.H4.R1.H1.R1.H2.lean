import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4e821) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x20220430841) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xce595242)) (leaf 0x2023045f8b9)))) (.fork (.fork (.fork (.fork (leaf 0x2282501a01c03005409004) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1e61d439833) (leaf 0x1378be))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x1ee3cc6b8d3)) (leaf 0x3b05e0b015a2a85208c))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1111f7)) (.fork (leaf 0x1ae27c4c897) (leaf 0x14685c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xe6dc638a)) (leaf 0x1a23344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x10de14266))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ca2d452825) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1ee3cc69873)) (.fork (leaf 0x19e27c4788b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xdc5b1360)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xfe1dc2b837) (leaf 0x12964b276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbf57723a)) (leaf 0x3703e0600b916c2a04c038))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x610a212422843084)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xf55e3258)) (leaf 0x3b86f0d019e3286304e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 26, 74] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(bitC h 58 1 2 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 19 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1b23544c859)) (.fork (leaf 0x1d61bc3686b) (leaf 0x132834))) (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0xbe15c27847)) (.fork (leaf 0x14e29451883) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da3945686d)) (.fork (leaf 0x15623c45883) (leaf 0x1418d2))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xd5da4246)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e63ac718c3)) (.fork (leaf 0xfa1d439865) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xb6565234)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023fc70881)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xeddd4254)) (leaf 0x1de37c688cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21bc3582f) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a228448889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12789e)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1e23a473869)) (.fork (leaf 0xf61cc2d83b) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc6d8623e)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14d86a))) (.fork (.fork (leaf 0x2c4388390660c818c21022) (leaf 0xfc5f13e0)) (leaf 0x1e6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 1 6 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(prev h 21 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1d21e434865) (leaf 0x131832))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x1822844e891) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1da3ac728ad)) (.fork (leaf 0x15224444809) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd1d9c336)) (leaf 0x1c634c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1e6394718c3)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x11de34270))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xb255d2b8)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1722644a889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xe9dcc252)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1c23746a89d)) (.fork (leaf 0xfa1b43582d) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14227c4e89b)) (.fork (leaf 0x1622a452889) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x12223c46889) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xdf5b736c)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f23c)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14c868))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xf95eb25a)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1d61ec3786b) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x20238440861)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1de3ac6786f)) (.fork (leaf 0x15a2744888d) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xd95ab248)) (leaf 0x1ae33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239462865)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x125643484))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xba56d236)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5602c)) (.fork (leaf 0x17627c4d893) (leaf 0x14a864))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xf15db256)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1be35c6789f)) (.fork (leaf 0x108a0f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1a233c668cb)) (leaf 0x15a2944682d))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10e1f5)) (.fork (leaf 0x1aa2744a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xe45c124e)) (leaf 0x1da3346588d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x1da3ac5586b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0xca58d240)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xee15c1b817)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xea1b432825) (leaf 0xff5f725e)) (leaf 0x1e636c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 18 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(conC h 3 (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 18] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be35c69857)) (.fork (leaf 0xe21a432849) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x620bc1682b)) (.fork (leaf 0x1c22844f891) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1e23b4758cd)) (.fork (leaf 0x14624c41803) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x122894)) (leaf 0x1a631461883)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ce394718a3)) (.fork (leaf 0xe618c29833) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ee3cc738e3)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x2023e47b8b9)) (.fork (leaf 0x1422644b889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xe7dc838e)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfa1b435865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x17a2d44e895)) (.fork (leaf 0x15229c52889) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x11018f) (leaf 0x144e82286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdd5b3364)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1021e43a839) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xc157b2f4)) (leaf 0x17a2ec5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e88d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0xf75e725a)) (leaf 0x1e2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 107 [105, 111, 43] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 61] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 12 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 4 7 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1be36c6985b)) (.fork (leaf 0x1d61ec3686b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c62ac51883) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1e23bc738cf)) (.fork (leaf 0x15a2444688b) (leaf 0x13e675282))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x124898)) (leaf 0x1ca33462845)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1ea1d439855) (leaf 0x13a844))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xb8569236)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x85)) (.fork (leaf 0x1762744d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12b826)) (leaf 0x1a233c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xde1ac2782f) (leaf 0x114e22442))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1ea3946a8c5)) (leaf 0x1d62ec558a3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16626c49883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xe35bf24e)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1d239c64869)) (.fork (leaf 0x1021f43a83d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2943283504e09812c2100a) (leaf 0xc8589310)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x13a2540e815)) (.fork (leaf 0x17e27c4781f) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xca18c22825) (leaf 0x12f8ae)) (leaf 0x1b635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 109 [111, 105, 45] (by decide))⟩,⟨(up h 53 [54, 61, 117] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 2 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 53, 5, 101] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1f23646b8d5)) (.fork (leaf 0x107169) (leaf 0x105e04406))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1c22844e821) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1922a444809) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xae15429843) (leaf 0x123896)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1d639c718a3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb4561234)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b22e44c889) (leaf 0x148860))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x12a824)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfa1b43282d) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x820f41681d) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d22c454889) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x14224446889) (leaf 0x144858))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xe05b9370)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1d239c728c9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xc4d82302)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe619431843) (leaf 0xfb5ef25c)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 3 (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(bitC h 51 0 3 (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 21 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0xd618c2582b) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x2023c440871)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x19a2744680d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xdb5af24a)) (leaf 0x1ce33c63847)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0xf21dc39837) (leaf 0x13b846))) (.fork (.fork (leaf 0x109147) (leaf 0xbd5732e4)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x6a054)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x116a2b)) (.fork (leaf 0x1e61dc3a873) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0ad1542904602c))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xe5dc4250)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e815) (leaf 0x1d632c5586b)) (.fork (leaf 0x2022043f879) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x121812)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x14227c4e899) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x1005f93f0)) (leaf 0x3d06e0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 12 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 46] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(prev h 22 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b235c69857)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x15a29416825)) (.fork (leaf 0x1c22844f899) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x14622c41803) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x19e1bc27847) (leaf 0xcf597242)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0x108115) (leaf 0x1e639c728e3)) (.fork (leaf 0x1e61dc39863) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac728e3)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023e47b8f5)) (.fork (leaf 0x32c3585b09e13025c43016) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xe75c738c)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xe21b43584d) (leaf 0x10e615428))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1da3345688d)) (.fork (leaf 0x10f1a5) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xdcdb2362)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x106a0b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xb214424809) (leaf 0xc05792f0)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x640a813024043084)) (.fork (leaf 0x17a2744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x12d82a)) (leaf 0x1a233c668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 103] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 3 (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 75 [76, 79, 67, 91, 107, 11] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(bitC h 17 1 1 (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba36c6985b)) (.fork (leaf 0xda1ac3184b) (leaf 0x10960b264))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb215c2a853)) (.fork (leaf 0x15629c51883) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e23bc758e7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13de74282))) (.fork (.fork (leaf 0xe615429843) (leaf 0xd65a5348)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea394718c5)) (.fork (leaf 0xea1cc32855) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0x11b806)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x2023f460881)) (.fork (leaf 0x1762744d893) (leaf 0x149862))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xee5d53a8)) (leaf 0x1be3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382701e02003c05006) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfe1bc3584f) (leaf 0x114621440))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x1ba354668c5)) (leaf 0x1d62ec568ab))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xe2dbe24e)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1f23a4738a9)) (.fork (leaf 0x102a03) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc758730c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xde13c1780f)) (.fork (leaf 0x17e27c4b81f) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda19431845) (leaf 0xfcdf23e2)) (leaf 0x1b635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 53 [54, 49, 37] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 15, 39, 71] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1d21a432829) (leaf 0x105603262))) (.fork (.fork (leaf 0x1721041c837) (leaf 0xee1cc1b833)) (.fork (leaf 0x14227448821) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15226444809) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc214426811) (leaf 0xd2d9e33a)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1e63ac738e3)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb355f2bc)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023fc7b8df)) (.fork (leaf 0x1722844c889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xeadce252)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ba3546689d)) (.fork (leaf 0xe21b43282d) (leaf 0x11161b268))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1d22a452889) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x16224447889) (leaf 0x146685286))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0xdfdb836e)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1e23a4738e5)) (.fork (leaf 0xfe1ec3983b) (leaf 0x13d84a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc3d802fe)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1322240c809)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xd619431843) (leaf 0x12e8ac)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 127 [128, 123, 111] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 54 [56, 50, 22] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1d61bc3582b) (leaf 0x1338b6))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xea1cc32863)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1de39c6786f)) (.fork (leaf 0x19a2b44888d) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x12581a)) (leaf 0x1ce35c638c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10c175) (leaf 0x126645274))) (.fork (.fork (leaf 0x104147) (leaf 0xbc5712e0)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x5a034)) (.fork (leaf 0x17627c4d88b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xf25dd256)) (leaf 0x1be33c4784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1fe37c6789f)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11762726c))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0x1da3ac668cb)) (leaf 0x1da2b44682d))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x128820)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x1d638c6586b)) (.fork (leaf 0x1021fc3783f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xcb58f240)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xffdf825e)) (leaf 0x1ea35469855))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 57 0 5 (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(bitC h 34 0 1 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 18 7 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 22 6 (by decide))⟩,(up h 106 [105, 122, 42] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1ee35c69857)) (.fork (leaf 0xf21a432849) (leaf 0x103e00260))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde1ac1782b)) (.fork (leaf 0x1c22844e899) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x18628c41803) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd159b244)) (leaf 0x1a631c61883)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1d6394718c3)) (.fork (leaf 0x1e61cc31833) (leaf 0x138840))) (.fork (.fork (leaf 0xa612c21803) (leaf 0xb155b2b4)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1b22644b889) (leaf 0x14785e))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0x1298a2)) (leaf 0x1da3746684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1fa3746d89d)) (.fork (leaf 0xda1ac3282d) (leaf 0x110619268))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a453889) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x11318f) (leaf 0x145683286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdedb624c)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfa1ec3986b) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11e88c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x12620c09803)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xf85e925a)) (leaf 0x1a233c66851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1b634c4d85b)) (.fork (leaf 0xde1ac3184b) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2a4528a3) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2744688b) (leaf 0x13f677282))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xd85a9248)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3a4728a5)) (.fork (leaf 0xfa1d432855) (leaf 0x124e42274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb956b236)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x87)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf05d9256)) (leaf 0x1be33c6584f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x115623444))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1de39c678c7)) (leaf 0x15a2ac5282d))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2644a893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xe3dc024e)) (leaf 0x1ba334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x10114b) (leaf 0x120890)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xbe15c0f817)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219422825) (leaf 0xfedf625e)) (leaf 0x1e635c69893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 37] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1b235c6a859)) (.fork (leaf 0xf61bc3686b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1721e41c837) (leaf 0xba15426845)) (.fork (leaf 0x10e1a1) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x13623445883) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae15429813) (leaf 0xd4da2246)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1e639c718c3)) (.fork (leaf 0xf21d439865) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb5563234)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2023fc7e881)) (.fork (leaf 0x13e2744d88b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xecdd2254)) (leaf 0x1a233c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ba3344e85d)) (.fork (leaf 0xfa1b42682d) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x1ea3945a8a5)) (leaf 0x3a05c0b015229852028))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1a224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe0dba372)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1d239c72869)) (.fork (leaf 0xf61cc3585b) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x11f88e)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1be2844f897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xfbdf025c)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 1 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 17 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 13 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 21 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1d61ac3182b) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x2023f44087d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1ea3cc71873)) (.fork (leaf 0x19e2444788b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xdbdb035e)) (leaf 0x1a232462889)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0xfe1dc39857) (leaf 0x128649276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x11d80a)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x79072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xf45e1258)) (leaf 0x3b8680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x2023846e8d1)) (.fork (leaf 0xea1cc31833) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3cc6a8d3)) (leaf 0x3b05e0b015a2a85202c))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x3ec3f87c0f71e43585b076)) (.fork (leaf 0x16a2744a815) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0xe65c5388)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x2022043c871) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19e13c25847) (leaf 0xcd593242)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0xf616c1d81b)) (.fork (leaf 0x1822844f89d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1308b0)) (leaf 0x3d06e0d81aa3484a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 19 4 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 123 [124, 121, 127, 107, 91, 59] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 103] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x390360680ca18822024) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xda19416825)) (.fork (leaf 0x1822844f899) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x12622c41803) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xced96242)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1d639c728e3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1d239c728e3)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x112a23)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xe75c7250)) (leaf 0x1ba3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3746d8d5)) (.fork (leaf 0xe21b435865) (leaf 0x10de14426))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1ba3344e88d)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1e638c69873)) (.fork (leaf 0x19e27c4780f) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xea15422815) (leaf 0xdcdb224a)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xd212423809) (leaf 0xbfd782ee)) (leaf 0x10e1b9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x2402803004003004)) (.fork (leaf 0x1422744d895) (leaf 0x14b866))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xf5de4258)) (leaf 0x3b86f0d019e3286308e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 4 4 (by decide))⟩,(bitC h 27 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 19 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1be3746d8d3)) (.fork (leaf 0xf61b435863) (leaf 0x108e0a264))) (.fork (.fork (leaf 0xf60f41d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x15629451883) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x15626c45883) (leaf 0x13d673282))) (.fork (.fork (leaf 0xb615429813) (leaf 0xd5da4346)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e63ac718a3)) (.fork (leaf 0xfa1d439855) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb6d66234)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023fc60881)) (.fork (leaf 0x13e2744d81b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xee5d5254)) (leaf 0x1be3446788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1c237c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x11462126a))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1a2334648c5)) (leaf 0x1762b45588b))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xe25bd24e)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0xf61ac2d83b) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc758723e)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xbe13c0f80f)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x103163) (leaf 0xfcdf225c)) (leaf 0x1e635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 109 [110, 111, 105] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 61] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 17 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 111 [112, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(bitC h 48 0 1 (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee35c4b857)) (.fork (leaf 0x1d21a432849) (leaf 0x1318b2))) (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1c22844e891) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x19224444809) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd259d338)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1e6394718a3)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xb2d5e2ba)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b22644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xea5cd252)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xda1ac2682d) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1722a452889) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f23d4798b5)) (.fork (leaf 0x14224447889) (leaf 0x145e84506))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xdfdb824c)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x12de54278))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc357f2fc)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x12222408809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x12e82c)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 107 [123, 75, 43] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 9 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1d61bc3584b) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac32863)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2744888d) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xd9dac248)) (leaf 0x1ce33c638c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da39452865)) (.fork (leaf 0x2e83d03e0780ea1c832034) (leaf 0x125e44274))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xbbd702de)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x5702e)) (.fork (leaf 0x1b627c4d893) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xf1ddc256)) (leaf 0x1de37c6784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x1021c437869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba36c668cb)) (leaf 0x1da2b45282d))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xe45c1380)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1021fc3785f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xcad8e240)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xff5f73ec)) (leaf 0x1e636c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 114 [118, 82, 50] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 26, 122] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 18 6 (by decide))⟩,(up h 103 [111, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 14 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 7 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ae34c63857)) (.fork (leaf 0x1d21c434865) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1822844e899) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18624c41803) (leaf 0x140850))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xd0d9a244)) (leaf 0x1c631461883)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1e61cc31853) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xc611c21803) (leaf 0xb0d5a2b2)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023e4748b9)) (.fork (leaf 0x1722644b889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x129822)) (leaf 0x1da3746688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1ba36c6685d)) (.fork (leaf 0xda1ac3284d) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a453889) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x11218f) (leaf 0x144e82502))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12681c)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e80c)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11620c05803)) (.fork (leaf 0x13a2544681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xf7de825a)) (leaf 0x1a233c66891))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(prev h 0 2 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1d61b43582b) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xee1cc2b853)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2744688b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xd7da8248)) (leaf 0x1ce324638c3)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ca38c52865)) (.fork (leaf 0xf21d432855) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8d6a236)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7)) (.fork (leaf 0x1b62744d88b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12b8a6)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1be36c6789f)) (.fork (leaf 0x1de1bc3582f) (leaf 0x11562326a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x1be35c678c7)) (leaf 0x1d62ec5588b))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ea3945a875)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xc21642b855) (leaf 0xe35bf37c)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1d239c54869)) (.fork (leaf 0x1021f42e83d) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120810)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xfe5f525e)) (leaf 0x1e635c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 114 [113, 82, 50] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [53, 23, 119] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1b235c6a899)) (.fork (leaf 0xde1b435863) (leaf 0x106605262))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x20230440841)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e23b4728cd)) (.fork (leaf 0x11e23445883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xd45a1246)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1d639c71863)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x139842))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb4d62234)) (leaf 0x17a2d4598a5))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13e2744d893) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x12a8a4)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3746689d)) (.fork (leaf 0xda1942682d) (leaf 0x1358ba))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x1da394568a5)) (leaf 0x1d22e454889))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x16224446889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xe0dba24c)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1d239c728a9)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x11f80e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x7a0b40e80d)) (.fork (leaf 0x14227c4d897) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xe619431823) (leaf 0xfb5ef3dc)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 1 3 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1d61ac3184b) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x2023e440879)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3d479873)) (.fork (leaf 0x19a2b44680d) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdbdb024a)) (leaf 0x1d232463889)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0xf21dc2b837) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x10c147) (leaf 0xbdd742e6)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xde0c417827) (leaf 0x72064)) (.fork (leaf 0x17627c4d81b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3284704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x2023846f8a1)) (.fork (leaf 0xf61d439833) (leaf 0x11862926c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x1ba36c6a8d3)) (leaf 0x3b05e0b015a2a84602c))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xe65c5250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x121892)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xee0e41b833) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4e891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x130830)) (leaf 0x3d06c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 53 [49, 37, 117] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 5 (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 55] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 59] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1b235c63857)) (.fork (leaf 0x3903a06c0d019431044) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0dc17827)) (.fork (leaf 0x1822844f891) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1e23b4758e5)) (.fork (leaf 0x18622c41803) (leaf 0x13866927e))) (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x122814)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x10b115) (leaf 0x1ce394718c3)) (.fork (leaf 0x1e61ec39853) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1de3ac738e3)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x2023e47b8e9)) (.fork (leaf 0x114197) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xe7dc8250)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xe21b43582d) (leaf 0x134838))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x10d18f) (leaf 0x144681286))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdd5b324a)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1021e43a869) (leaf 0x13c848))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc0d7a2f2)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x17a2844e895) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x12d8aa)) (leaf 0x1c2344678cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 107 [108, 99, 43] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 103] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 5 (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1be36c6989b)) (.fork (leaf 0x1d61b435863) (leaf 0x10960b414))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1662ac51883) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e23bc758cf)) (.fork (leaf 0x13a2444688b) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xe615429813) (leaf 0x124818)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea39471865)) (.fork (leaf 0x1ea1d439865) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb7d68236)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x5)) (.fork (leaf 0x1b62744d893) (leaf 0x1498e2))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xeedd63aa)) (leaf 0x1de3446784f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10f) (leaf 0x1be36c6b89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x114e2226a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1da394668c5)) (leaf 0x1d62b45588b))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a625449883) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xe2dbe37a)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1f23a473869)) (.fork (leaf 0x104a07) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xba1540e815)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x168eca592))) (.fork (.fork (leaf 0xea19431825) (leaf 0x12f82e)) (leaf 0x1e636c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 2 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 5 (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x105e04262))) (.fork (.fork (leaf 0xf20e41b829) (leaf 0xf61cc1d833)) (.fork (leaf 0x1822844e821) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19226444809) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x123816)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1d639c718c3)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x11f637270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x11a804)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b22844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xeb5cf252)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ba3546685d)) (.fork (leaf 0xfa1b43284d) (leaf 0x11161b434))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1722c454889) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1a224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe05b924c)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1f23a4738e5)) (.fork (leaf 0xfe1ec3585b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4581300)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x15222414809)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xd619431823) (leaf 0xfadee25c)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 21 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1d61ec35863) (leaf 0x10c611266))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xf61cc35863)) (.fork (leaf 0x16a2b4548a5) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x114a27)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xba1642a845) (leaf 0x12589a)) (leaf 0x1ce35c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0xf21dc39857) (leaf 0x126e46274))) (.fork (.fork (leaf 0x105147) (leaf 0xbcd722e2)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x5b036)) (.fork (leaf 0x1b627c4d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x12c828)) (leaf 0x3b86f0cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1be33c4f85f)) (.fork (leaf 0xee1d439833) (leaf 0x11762744c))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1be36c678cb)) (leaf 0x3b05e0b015a2904602c))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1aa2744c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1288a0)) (leaf 0x1da344668c5)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1d638c5586b)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13f84e))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0xcbd9031e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0xffdf83ee)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 53 [49, 61, 117] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 34] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 2 (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(prev h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1be35c63857)) (.fork (leaf 0xf21a432829) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1422744c821) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1da3ac728cd)) (.fork (leaf 0x13224444809) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd1d9c244)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1d6394718a3)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xb1d5c2b6)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x10ea1b)) (.fork (leaf 0x1422644a889) (leaf 0x1478de))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xe95cb252)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10210d) (leaf 0x1c23746a8cd)) (.fork (leaf 0xfa1b43584d) (leaf 0x110619430))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1d22a453889) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x11518f) (leaf 0x145683504))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdf5b724c)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x14620c11803)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf8dea25a)) (leaf 0x1e2344668c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 0 (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1d61bc35863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x1b23542c855)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x142854))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xd8daa248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3a472865)) (.fork (leaf 0x1ea1d432855) (leaf 0x125643274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb9d6c236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d81b) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf0dda256)) (leaf 0x1be33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1be36c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13683c))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1ee39c6b8c7)) (leaf 0x15a2ac4682d))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x3e83f07c0f51e43906a074)) (.fork (leaf 0x16a2744a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xe3dc037e)) (leaf 0x19a32c6288d)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1021fc3d86f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x10614b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x13e25c0f817)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1b432845) (leaf 0xfedf63ea)) (leaf 0x1e636c698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [42, 44, 106, 108] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 18 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 111 [109, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(bitC h 36 0 2 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1b235464859)) (.fork (leaf 0xde1b43584b) (leaf 0x107607262))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0xea1942a845)) (.fork (leaf 0x1141a1) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1da394668ad)) (.fork (leaf 0x15623445883) (leaf 0x141852))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xd55a3246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1e639c718a3)) (.fork (leaf 0xf21d439855) (leaf 0x12163b272))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb5d64234)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc78881)) (.fork (leaf 0x17627c4e89b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xed5d3254)) (leaf 0x1a233c6384f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1c237c6d8cf)) (.fork (leaf 0xe21bc3584f) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x10613d) (leaf 0x1da3ac568ab)) (leaf 0x1762b4558a3))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16228448889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x12781e)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0xf61cc3583b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc658523e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xda1341680d)) (.fork (leaf 0x17e2844f88f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xfbdf03de)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 53 [54, 55, 37] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(bitC h 15 1 3 (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 1 5 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 17 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 21 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1c23746d89d)) (.fork (leaf 0x1d61ec3584b) (leaf 0x10d613424))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x2023fc4087f)) (.fork (leaf 0x16a2b452825) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1ea3cc69873)) (.fork (leaf 0x19e27c4888f) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xdc5b124a)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0xee1cc2b837) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa212423809) (leaf 0x11d88a)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x2102202402803004)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xf4de2258)) (leaf 0x378680cf1943184704e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x2023846c8a1)) (.fork (leaf 0x1e61d439863) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1be36c6b8d3)) (leaf 0x2f0580ad1542904602c))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10d1f7)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xe6dc6250)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043c841) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xcdd94242)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1c22844f89d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x101dfc260)) (leaf 0x3706c0d51a43104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 53 [61, 37, 117] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 19 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(bitC h 58 1 0 (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x392472c43ef87de329a277c3ef194913ae1f78ca289d30fbc65044e587de327a197c32f178513561978bc089930cbc5df44c7865e2ef2262c32f17750d661ac8bb4895f0d645d944a786b22ec2250c359175d12761ac8bac86bb0d745cb448786ba2e52241c35d172511ce1ae8b9088e30d745c7446d80162e1a232c3a91661118e1d48b2e88bf0ea4596445b87522caa22cc35b161d0de61bc8afe88ab0de457e439187222bc21e3c39115dd0d5657083c706aa2b4a224c3c7159d110e4d68544856726ac1594155934e0552032c9ab00c910ae4188a771069108e4ad857b0d5d10664bc84178e6e232a208c9af013610361e4810e8817219441744098b721b62203c32d05e1101630386091391100e38f88d90e91100618185730fba15aa1ffc113135d0ff665c873919750fbe64d800119390fb60df89b282cb26ac0b1816487d726bc087802902290fa618187db0fe626e41f2c07b00ed0f8e45088a305e90eee18c836d05560d9a1cccb0716120dd62be89b4813b02744db435d97160c145c6435997522eac0b1c9b302c626da1a9cb99140a2e6a1a0cbc5178e0cee0cc89b2865f2edc1858bb882172ddc5ba89ff1695041e5af810716c1002e0058b7116be2d840a1800b073e0ea45b8810b16422cc45a1800b07520d6c5b8810b16e62d5c5ac8b4b167e2cbc1f18b1e82872cd44fd8b3682172d845af8b1713de2c62005c3e502160ea4599839f164a0e6458a8379160a050c19d834106a60d64197800b1cae395454a400b80162a8a197c32f15610d661ae8aba86a70d64564434186a62b6219dc33b15d1050e1ba8af682170ea41cf835b06f20e445a38b49166a2cdc5988b2116462c5c58c8b1115fe2bc4085835506822b445698acd1582050c55f410b95c22b6c56e810b07750f961d4839f06b62d6c5ae8b4b07c22d0c5988b2307c72c3c58389e916110f865a58b3513ee2cda1e3c3c7157a0c0455f43c786822b021ddc5e3135d0ea6593830716510e7e1ad839916250d6e1cf83a906b60d541a08ae315ca2b745688ad3159a2b040a08abe87530e44579439f86f22c021ccc39907220dd457a439986f22c0a1c8caeb00062bb21bccaf906062bea1bac33b06b62b9a19dc35306762b5a1a9c35906a62b1a1acc35d06b22ae21aec35d06ea39547298a9286eb002c550435d865e2aba1adc33b06aa2b5219dc35306762b121a9c35906a62ada1acc35906b6394c7288a9086b7002c54f4359865e2ab21aac33b06822b0a19dc35306762ad21a9c35306aa39447278a8e86ab002c54e4353865e2aaa1a0c33b15660d041a98e4d1c962a2a1a9c00b15310d061978aa686770cec1a08e4f1c9a2a321a0c00b15350cee554832f93562a92005c9a7152d00260048a3f00150c8e0048a3d00150c4e0048a3b00150c3e0048a3900150c360048a310015001e0048a1b0015001600289d9000d0c2e00289d7000d0c1e00289d5000d000e00289d3000d000600089d100050c1600089cf00050c0e00089cd00050c0600089cb00050bf64d689a913890bee4d589a713850bd64d489ad13810bc64d389ab137d0bbe00589a500110bb600589a300110bae00589a100110ba6005899f00110b6e005899d00110b1e4cc800a858b265c00542c3932a002a160c98d00150afe4c4800a857b261c00542b790fe002a15ac87d00150ac643d800a854f1d1c00342918e86001a147c741000d0a3639f800685171cf400342898e76001a143c70f00050a16385800285031c24001427f8e0e002a13ac705001509be380800a84d31bfc00542678cb6001a12fc659000d097632b800684af195400342518ca6001a119c651000d08c632780068457193400342238c96001a110c649000d087e31380028427189400141fd8c46000a0fdc621000507e62cc800683cb165c00341e38b2a001a0ecc593000d075e2c880068397163c00341bd8b1a001a0d4c58b000d069e2c48006834715a4001417b8aca000a0bcc563000d05de2b0800682eb157c00341738aba001a0b8c55b000d05be2ac800682db155c003416b8aaa001a0b4c553000d054e2a88006828f148c00141458a42000a0a1c51d0005050628d8002827f001c28c8004827b001c28b80048277001c28a8004826f001c2898004824f001c2888004823f001c2878004821b000c28680008213000c285800081f3000c284800081ef000c283800081eb000c282800081e7000c281800081e313d400440ef89e60022075c4f10011037e275800881bb13a400440b389920022058c2c3000902be1608004815b0afc00240ab857a0012054c2910001029e1478000814b0a2c00040a3850a0002050c2810011027e13f8008811705dc002408582ea0012041c16f000902060b6800480eb05ac0024073828e0002038c145000101be0a1800080db04fc000406b827a0002034c13b0001014e059800480a302c4002404f815e0012026c0ad000900ee0558004807302a40024037814e001201ac0a5000900c60518004805f01cc002402d80de0012015c06d000900a60358004804f01a40024025805a0002011c029000100860028025000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x21be4178a731069218e4d9815f039a0722429c9af04f2016c087484f87ae0bc2421c00909b213da08ac115135d208e4808a7511f51fde3fb8ade88bf117c5b447a58f4a387240ec7a51c35204622f8b6a87330e6458547858f0a2c6a407c9b7013609e4102480b9bee24bc6fc43119a160c4468645eb84e20f342f581109003212434488310eb20bd23ffc3eb05f51fe600282fa8f2332041388c7e8ee7315c61a8c3c8bb7342c3e68d0c8a87000418c877480c7018c2a189ae8b8714143b982fc8a4b0354270824c838f071c4d9446d92aa254c4e4446388d2060c22044598cc2199c17a427184e226da1ffc253048507ce0fa81f305e10f860b781770f210ea6334866b05e90e7e180852486bb1d3c487879a86b726d43568a5d0d510d664da895906a718d435240a780e6029c178432f8fba1f6417a4119935e0ffc4f68118820f0dbc1b589c6820720cc53d882e80170d4c3fc832f06b20de45d3835d08c61164005835b073e0ea45c38b7517122cd41f08103166e2ddc2e18b0882072c3c5918107166e2cd45bb8b75162e2c6408185db135d041e5988b1f165e2d145ab810716d9116622c8b3f08da042c5a9446388da042c2318b5716de002c5c447f986822f421a9cbe517c61fe45e9835317a91fe61bc8ba3095e1354243c341179d0de624387f908be2dbc1bc846316b11fe65c2845f16d22d7c5b08b8316ee28045ba445f86f22d545a983e107230d5459d437986aa11645a0435588be1fe43ff837907221fdc1aa47ff87322c323fcc78516391fde3fb89af15b6150c56e47f795b6018c56e47f5991a001c64747f3998e001466447eb99aa1dac66b47b18f6226bc6c783cd1b191ec66c688771b1d1e9e6f689191bdd1e9670c870b1c2d1e7e71c83231c75119672080091c85118e22c8b4508ca1e141cf8b2088b3118c3cf839908b11e7e3c28b1e840b08144db478d936a25643c5c63d0d491e1e4d981d100aa14523c2cb17013a2c623c1cb7516ee185430782fc8ef71e9c3cf88d283871d64424852d0f2506fe4d981bf0102070a3bbc30705f51dd615782dd05251dce38e879a8ebf214c42789c885a30004168875e85131f043dd82890a7e0bf23afc29d05251d262ba86ae8d571aac4da47478c7a1aaa2cec59d0a5614923a2c7e30ae215aa3a1c59b0b3a0bd23a0c8bb14d222f239fc73b0d66157a39ec7f713711a8e35189b48e771adc35d85048e43024c17d4407937a251453e894c86530ca4203420f841e26da24ac49513791c564de8979112a2512388c35f015e0d92387c9b1031a114c0d7470d911a223c17a467b8cf626c2385c96b1369069e4d785f1034e1c262fd82fc889f111422789c68e0f1d7c3b282f480c7018c4d9470581820314178470387be0f741784447888e11444e3470193721ff453487fe834f26bc2f881a70bd91bfe3fc89b88deb12941e9849a8de7184430989c88daf236c46b88d511b20bf4305860d13911b366e888dd1ba51b0e44d88fa8a3709cc0bf851a89270c6c24946c190be21a44e446bf8fe216fc417421d988e087462445498fe2152235ac75305e91a263f786888d33387c2618e2085030a04344c75310611a162d0883a8cff169c3f8883088d726cc28b846b0ce7281c0e2466d9132225c17a465b8eaa1e4a32ccc01182d195e2fe85ff0bc51956435883a8ca7291c2fb4117822e26ba328c80113710a0614082870f25193e0f181d70b99186642486188b6f16dc4d8464d8cbe192e319862a8c9338041878e028c3b212430e42a79426090a0dec1bd054d191613585688c871d3441b463f9ab20dcc6ad46379ba2374c47488eb05f918b618d8494822726bc4f581128c5334b46a046279b320c346cd46099c461822312ca27092d188e1e98490850b1ccc14288ce8c43166411188ce8c3b1d342b246198b5a1d344194313862638b2304c3131c5516562ca89b88c0f235c46a89c88bc725dc4b989c88b8f1b9c2cf85d0846726c433d82330cf116662cc89b08b8b233454488ce8b6f097412886768447088c4d845a58b3615aa249c4a50925166612f82570ced165e31c82fc8b2b0d3450f834e8b270bf4282874b0e2a1e5a2c8c9b308d21452189ce27062638a2111c221044619da2c7c8490ac9163627188490e9a15922c5c6990d2e0bd22b3c7ed0acd16262d385ce8afb1d342a8456983d609022b3c7eb05e907260e489b28acb16842b1c86b106515860f1825105f9157e3e387c9139115762e78a510b990a9e15382fc8ab7311c10a8c488ab31ee453887b68aaf1b9c2914555936219dc3ca825d0a09154e3928957116d140e28189b88833141c20c45518fce219441c45498fde0bd2265c313099514864d886e70cca14822a3c4931379151638b87928a4721242d685ce8a4326c429b89170cf10b3e16782c905e113fe16c84fe8a3f26f4349851d92b6251a28dc24b142e091228cc37106da0bea28bc9350a2b070c4d9451392aa248c4c94511801224cc4bb899a8a1f26f44a989730a11143635885048a171eec53687be8a1325344de4507913a227c17a45058f961f1417e4501902e1402281c28d0ffa140640d82fc89ff0b4c17844fd936e12fc04c820489f725b44ad849689f312fc24744f5891e13ce199833105e10a364dc87f9051a1ff2254c4a90d490c96193832505e1102e3e8840a89e3)) (q (ReplayFast.packedGroup 6 0x255c44585f2807f00fc0cd8474876b0ed442b89b890f30b9417382f08fef224444982f48e631cc447246ed9ace35a431f8d4d1a5e34e2289c9b910821bfa191c84706461bb428944e99b52361427447f59abe35c23f9cd351a911fae6888d2487fb0ff467d47a799ce33ea3c8c7910fd51e966268c5e8f3f313463243e587ca30e2326cc2518710d061a08c168a9f2f645f940c181822fb2272cbd917d9131626289531ae51316262894f1ac11316262894d1a951316262894b1a6d131625089491a4d128622a87f51a2511561fe87f319f90ff61fe84550942139465843fd87fa33a222ac4c508aa251c63b44c5893a2514630449d893a24cc627449d87ca24c461d43e587ca24bc61343e586821fdc60c4341864a13146014325818212745f742cf8606004c19283e4818311c41a08bda8067003c006830100ba0b3c01940778606030403d81e900ed153618288930d2e1932273c8790a9d0f3e49b854c84fb260c4c0415b84fa056a043c27d010d019e13e806685730f3c15c416789ce059a1aac35512cd0f1e1aa8b65078e1e9c5be447186aa11c43cf8b668c9319243d2495f8c92257a4aec95d12bd266e6e68dde9333373c6ee49979b9a37724cacdaf1b81264e6d78dbe932335f4277498f9aaa35b24c6cd551ad5262e6968d429313341c68d49879a12346a4c2cd091a3925fe2648cf287df31ac1f7497198da0fba4b7cc4518b125b660f8c308017002c607496b801630324b3cb6508e10d564b383551679259e59c8b5088cb38c423244d59c5e1192257ce311c69121e7178e34817f02fc5fb4449817e2fd2005c0bf00162fe21bcc44917b902fe4b3848709aa12bc05f83791749259e2248be092c711245ef44659c661192189ce2506251e9670a87a492bf384c3d2481d9c1e2072324cdeb0c9125766f486488f0b379c3c247b19bca1e12277cd8b09dd13ae6c484ea8c4f361c31387b11b25189e3138d9e92a735744a7cd47129b34cc4a5cd231293343c3faccf90fe70ff467244c9996e1322263ccb5098d129e65984a68fd732bc25043fd89ca1fac3f98cad07fa32f23f9c7f319951fae3f58cd887df31f41f7447398f611ca22dcc7908b51e4663a845489cb251c27287f518e61e4464147f58fea32424a3cc5d128b312c499cc371263308c497cc150fef2ffc262cbeb093b0d045eb447196f60f1a1a0c7a70682131424e8b9d16f211c21a0c34117911e9e5b1879f96722d321cccacd073113c6565839888cb13c4232879f1c7d11962328e4689e313c43d3879f1c791e9e2328e448c9319246ff87a71be919263248e088f0b1e146fe87a71be51e163248e0689df13bc3d88d9689df189c6d144eb89d61ec46ca44eb8c4e3682274c4e90f623642274c6271b39132626484e907fa3312274c7f319a513263f58ce0898f131c26483fd198513263f98cd0898f1fac66f44a7894e131c1fe8cc0898f1fcc66744a78fd63372250c4a1094e0ff465f44a78fe63332250c7eb19b50fbe1f784a10f22322a250c7f5193111ce27784730f223222239c7f5192d116e275845b0f22321a22dc7f51929115627484550f22321222ac7f51925112622484c9017e2e84253444986822f321e3c3c7098e12842398b9e878f0d045e5439988b61e141cc8455078e11243fb46418c8226d243bc8930c6a1a4c14143cd90ee0f344d7459d88b21c1c17a85410b3913d64de84bf09e90526182819302c20522389c0010eba1ccc38943ff831a0ffa491c32313251dd60008774816f0c0c05b809500ed1d1618187448927124c4de464b860a192a379c303013201da36bc8d511ae1bcc36b4915860601ec18e80768b4b0c0c2d246fb84e21bea19ac9bd066a13e2201c0050805242e2df868d080123b61b489ed06c523ae2e88a4b0bad23a64188a571071044e0898116816b0c1c05a4497892e26f2247c48f1379126624c89bc8d531aa44da46a78d4e26d2356c6ad13690d261a489b891cb000438944ed864613b23fdc7fb137114464348510852700041494585813a26b42c247fd8ffa26e2440c30d1101238e1828148868f0d1c4dc434b869626e21a6c34d13710d461a889b887a30c341e8434f869e26e232ec30b0cb918ae181807688eb0c0401941c5838a26ca187c30f08e907060e089b2836b06d44d841af835e26c20d5c1ab136106c60d889b0836706cc4d84283860a18aa104c209136d082e10589b6840f081c4db4007800e0a0a106c20d136d19de33b89b08cfb19f44d846798cf226c246fc323132523764a489bc919325344de48b38012266a43fc9451379204635289b48bef253c4de45f5929626f22f9c9471379044608889ae821f043c4d74491892226f22f8c5f3135d15ae181856a8bdf17dc4d745ed8bda26ba29dc5f5135d13de2f789ae890717c44d7445f801213da1c8c91f0e1622da024c0490a7626c205fc483017e2dfc0858b7516ee2e0430089af16c22d945a78391166a035c59b4143966a16f459b40bf9022117c5b08b5f0286117c5af8811017e0e445a88b3908b61e141cc8455078e1fdc2248acb13ba2b320a1cb4b169e050c1c840bf966a02fc59b41df84da09320eec3650a320dbc1b581dd03be271a0d6c1ad13610b8e42285ad08550b7616e82e305e121f606980cf05e121ee370857b0ba521d64d9819302c20fb22e3c5370b8d) (q (ReplayFast.packedGroup 6 0x2412556c2f50fee2ab22abc5370aad2c164428b0392f22542580c64103611b9636f86e5035d2bfe04d811095f32be41f5871105f52bf64bc856712a12bee2ed8d1485231e6c500829105f9160e2d9858283db07b44db4af9935e0474048811495ef26f40f584f895eb0f2404d835e8e1317e43844af38e9a048e42488328243048409189c6924326c431e89210cf12bc64d8863d122219e248ac0991229188e4de84a50c452afe2d185d2957b062c0d643918e320e421a3c9b9068e28941a44a4b90960f341c0883890171fdc4d647fb9372292c3fd47b190161ec24c8cabd132113a655f8abd09d1189e55e862692c713c44b1479194b21e42253ca59094d12762788399093a3192263ca59098d25fe52c897e889313c4224437989e20de205fc4f1017d11562788a59073211521fec39909e229641fe43e589e20e641f244a1873213c452c84a11a4903061cc84f101812bbe1cc84f1093a317a1a0c4f107320d02192c4f107320c92238c4f1073211c2085c4f10732042a4b6c00b12d91926405864892bf202c4af478590161e124cacabf1329264e55f899289d72af427544ef957a35fc2774aed957e36aa42dcabf1b59065642d88de832306440ca82f095d7036406d884e95d309244fe824a834326e417a8adf0e2e1bfa0cfc19f03420bc2573c68f136e09ac56289fd04912b963b98c2118512b8e483890d13911ae635e86b905f92b8617e89a50e5e233a535c9b104a606340d64a658e6629aa3fec7fb14ca1ff256fc7e10fc60bd246ec95711b928360e08a0d03912b764dc83170a321652552c84515492b6e5bb860116e90f1e4dc8d310c7e0f1a56cc885134a22f256bc19715ab09ac1244ad38e460bf2568c6eb0cf12b3e1cc84f117d20d02566c8450b5620c2565c86510752b263ac8ac7908220c2562c68f136e07b4561c26b04952aee189881d0c122aea3a8c74b0ea20bd2514c917145111be234846f0eae2ae6487890292d71b7c4da400b89e225ac5618be715822ae40054ac38892002a560ca7d17a52afe6d2889b1b4d13c65cc864117350e661cc853909e12af66c1885d1b012aee71b846495730de405f4941928625044654ab783162aaa55ac3b707352ace42583a511d1146e05d851a95632a2c4e782fa955f016c43589ae955b1c6445b40cb819603244184aab807a11d2554c3750af60d3a553c5fb0a6627fc484ca490ba11f3e3e789090f351c9e4dc8727154b15ec37f4a4b94961942551c3750af616524dfc9b5024e04ec31d89bf04ce1aaa550c6eb0a6e157254fc6e90dde157a491c91312450a2e3ca828b0f252a7629c853708ea062c4d84a9b8de21bac122817f1361094640882510d512a6602084748c0b181430189c8952f09cc4d74a2f8a0a28bc17e4a958a0a0bf438f879a91bb221446e4a3984d628e20f0cbfb03c22ff2256cbe909c9115e22b84ac899712ac26544ad895a13b21e3cd3906ab35346b1410b86aa042c1e34a9380fa2522548c0030a31295e1298a5713692a3e5fd868317f92a3647b85f2951726e403e83710b2929f65fd81d517f929ee4d882fb1292010c4e84a799b6e371a539c9af14e3026c08748a1914229aa0ecc65103b21bfa535c71711c929a60f381e905e122a6454881094c708ac13385c494b332a43948caa94af18f44d84a4d8e66233a522c2570d5528fe4d78273021d28f66a88d66947709cc51cc197048128ce02f806c946309b42b4472d8e5a1f02517c71f0f2d28b631a82f482e319e40b8867c9453116447e4a279b9237624aec737125a1f023d8c95d0f620c4c40e84870c12135228dc2530a35287e13689ae943730a461e4a198f2a29943cb4a178a0a0bf438f835c93c714cc3ca89e302ee29242ea4a0b8ade15aa503c8b704ae22fa502c2411416091a33dc5350f2a05e433d4a03921e1c94500c79302e61e6a4ffc5330bf617524fdc90f110627624fbc44d08c527be4dc872512d21bfa4f6c537123e1e4a2c1c5830ad527ae42a85370af61bac2e749e9901e058c46549e382ee05cc2e841d79022075c35549dd8bf215d42e949d9934a26fa4ebc5ed06bd031e24784bf136d030e06180c705e1213641f884d0c0d24d649a84690f6d05d645e89a502de05d433b42098412281c10549d583e207bc43c49d383d626aa493c9271212240a4d0c4a5134127464d881af140606d24e7c9b905460db41a849cd8a5a0e7a0c4c18905e117b604e809b0bd9272e1e180bd0735198e331865f05e915ce4dc857312d2144a4a2c5b90dc217e42ba88490ba521f643e8944938b25a439288b88c97197c325451393721c9428949c38aee17e42e949c185fa141439787c0937f22fc45e871f108f18ec17e428f917a0a3c45b483d907a211c30349bb910e222417a49ad8e3223922bcc9b90af21aa40fc87fc933b221c4ce49ab819224c24d4c1e70291269646c88db05f9268e4ac85f2841f26dc10689f1041d19ce4d986730a29268638585f2933f19944888904933b1c6c389484f87aa213a4c1c4bf136d260614d829280db00f4063818108e901ae036806b091d259e4de84bf091e254e0f881ef05e1253e14f8292929b07340e885189297058447141ab835628240d64949839a074417d494781aa25161e1839a926f0f6c499c4a5093524c6135825302fe0932497c9b1008a07440d84857937a) (ReplayFast.packedGroup 6 0x2f1422a43fd978a0ff2250cbc50941305e53085f696b316845ac4c1593720bec28c82a1069d303e2d08849107504564d780bb024a0452606c6b9041d302e18c8c0985560a4a601c895180324b44814bff909e112c2204bf986ca0d8c1e687390f811eee031805f155e1eea5fbc08100ea06ca5fac9b50af62e325f9c26b0481034e069805b08e92a4e1a8834d05422a4a5f7c49f09462ee25e6c8490cfe2f3441844ed894613b25f6c4df0d0d2d5e4d7809b16ad2fae18f87df13712f9e5dd828f04ce0bf25f2c3a1062e0e6a5f1c1ed0d1e28e44db4be190aa14dc2e74bdf8c622c025eec317063e10aa28ec9bd0fb614725edc9af00c228fa5ecc9bd0fce21fa5ebc9b1008e29aa541c59f0dc21b624fac6b913691a1e56b89f5147119f65fd868717f9097e6298c210c9905c60b8825f0cf923364658a8311992cae420874d10712ca64ab8b048d2f2cac34b8b26902f205c4dc4083936e09b410580830409205e59485028ff726e440b87fa97a309b4102464390ca190a5e7c6930d2a0bd25e6c5ab07c52f2e3ab8ac69793287c502440b8ec2102a5e3c70b094a2322308c09b07860d7a305c60b0c2218da5e2cc710de231ba05fc0bf17d22fc25e1cd211a3e0c7c3ef89b8978326d44ac8810939b16a44e64bbf936a1a3c4ad857b0c821b8440844018b4e10025dec63d0e4a087e45a8a83116d068e0d1821f05e911e63858479119102ae05580af069d2eee45c8a67117916d64d9818307d916c62d885b505e92ee60e981cf138d297e4818a5f11f52ede4d783c307d52e364da895b0dd61a4c5c64bb58192094c153c2a704892cfe1978b3e97670c6c5b48b3f13712ec60008a69136d2ebe2de8549105d2eb618f87db13711fee39187fa970b1c644f64b1f93262e12569c957134a2b6458f863915a52eae3f38867105d27e612189f9049125be4b78c3518812ea626f8703091d2c462d782409587256445b486f863e0c5c4374a5990821f6c41d49d78ed223f24cac9b512b2075a4c9c5d10396173a42dc011002e0ca415783bf06bd1ffe0cb8ac28c4f119c58844f1935e0ca41e187110ffd13be25f89d689d313bc27444a789de264a22dc45b094d11262248c08817f02fc60544e990b62652264c85b1b7913163138d5f1aed0e662748a59073213c426244c7898e29642648cf4974f131c6784aed898e33ba313c62715d913ae6bd84ea970f03645c345a381ae168c4d745bd81ae16f44d746f18de226d22ddc0d70b7626ba578c12715e1239608488e4901704244054b4985ba0bc44278b488af315e44da4b7d877e0f341e48ba5135d2a6e3ed8b1894cb036c2d7492188a624823a5c74b14c9274e3708a9a91431d54450469189c2274a063c68f137a1a440634ab78d1e26d201fc2d9007d0b3e00682ce89631c2c25844b38e1612ca506c05b16f9160e3f4858291231fbc448477587aa0c6414f87748ffb1ff44dc49a7941a26ca062c0c5156d0cb60f480d9065a1bca22bc3af08ad197e34586310cbe0a0a4cec7d9133901fe1ba89a700fd153e4b1854e974b21142d088349747181c36b86e90ba52e8613689b6973f1da43b382f4973b25e42fb4117935e045c4fc811096cb26bc1398b6497371c944878792973319fc1f14b9792b617d25cac68f0be52e4e4de870309212e462998798971f1c944b48802971b18c440848dd937a1f544bc88dc914735e4275451f937a228c28f4b8b80be11d25c4c1530ba92e1e06d82f0970b0a2c17e4af1934a18ec45c452b936214ac5784b838c6a0a0a49bc9bd09c212522d2c5710b490f661ec83db05e124ce499893707b20bc25c0c3c507352dfe06680d105e127864d7811513c2045a4c8c99113252df605c818115552dee422883496f3220c496899e96e7358c5b8caed1aea189a095c12b0c0226ba104c209136d29062e98a410ba9097e12f82fc96df2ddc5ba812b15b626ba5b6c76110d620ba3accb69085621043ac4b6b8ec2294a472c70d0e362392511cd0b144634323fac7f509d12da63ef831b13712d9e3b383a88eb30c6c4dc46b58eb21ad25b2c06102212d8e03089b296bb26f42488a2b092d2cb64d9819716591cb6432872c96b719a444c88fa96b321ac422883a93bf26c40da89df03652d5e4d7826d0229105e4968416830f061c0c582f096ab18f448888b695a326c429b8ad096a7036443c4b0d90d626ba2d7c5af1619294e41c8a53105d2a964ad8aa4843b08742ad89c696a31f943f482f4969f0c6c25f86f4969b26944684b49855e0c644a74b478dd62d0a563c7db158d2d161e6886b07d52d0e42485370ba12d063ed8b3f908a20c259ec0cd16652cee62386b918912ce64d88253035d2c0e2838b029667025c3154b3190b636ea597c09b14412cb623483ec91bf1b8c48e88de96571a2441887590b15287650e834c965315dc17e4b278b8216fc17a42a393720a8c4f349f3821e27cc08848ed8e7223b2510c36514420d8a4f3c9b906a2279c1a54b2582c20812591c9af1643026c1b24b1f92ae221452d4b1d813626ba58dc6e10af6173a58ac9b108a62c5258cc68f12b6254252dc8b914b622fa58bc821134a000c1bd82fa962b011c0d64b138e6a2392588c461020d2c264ac89509123224458441c5936607144f081c6961f16b4586c84910612c2e37281d696131d4c4d64b07922e)))) (q (q (ReplayFast.packedGroup 6 0x243c3a7890491671f54594487390e622ca50ac7d1191927fe07181ac93070c1c4a448e78e4a1bfa3fdc127027618ec56c47cf8e4631aa158c2b10fb6035447089ae8bdf1fec40b42b183da10bc21882b10e162d72158c9b50af621141584587949e17ba158c04b01aa26bc06485a31106243c39289ff116e276434d89dc809710c402582b10b0e239c3e788450fb6260c15887cf0fb6239c2c385a3168223d43b38769179e26d24c1c51f11ea2e642f9451f8fb607b450289b50a3e1a545cf89b711d2287a491c3c314e11f3e2c382b111ce1f3c3ed892291eb23d42f9492383da22542f948e792b626d2470c76116b11f3e3e7804b136610c451c89b68f9f0ac43ed87ce903b2e342ce47cf8562161c4da895b112a03544d785f30a3e1a543838b588e8b29042ea85390359161e0258587086a10c44db86451365161e15885870b4621143ed842a8b0f012c2c389b7086210d432289b28e3b285417e46098d261a540d0458781aa26bc15887db0ec22d62130c24f04c209221ccc3fd0fd50ac64de804b086a10c44db8609136e10bc1588757073226f442a8587029e26a44d946098c8a26ca2c3c7df0b4620dc435833116fe26ba2c2c8e111ce27221ccc399136d15862d5852d0b9d0e66217843115ed0ac615889bd03d626da161c1eb136d0b063de8a470f810ac62188c73136d0a2e29c8b0084c7093c1318244822b207430440fd8fa2219c5d2404b8b5a03f44da895b10aa1b844918bcb0af61a3c21984310fb61d5c41d835b10220f3402581a90db208a412982c704de31d42b08c8905621c7463282c113922f943e7404b81fa1f6c42a875710762efc4da86e10d1e15ec4ad8421086a2b3c08a80fd177e26d44ad868f0dc215ec3ab8acf10aa108421a892d0096245c44a8904822b0a2c36c8271079a215429c8c990bb217844d78115013626da145c1ad122e14dc1458a1915fa176215fc57b13d632640d641a98fb621543ab883b079a256c3708923179615ec347892d11ee19ac5468399153626cc15f8983058611a41958b590e9614344db89af075209ac308809b0e8a1ce40d485850f7a161c03183cf13e60444221861518e92bf60bb8c40959f2154210843511e219940d6804b0a720a2c50c85d90f9631021ccc8f70cd619a457e404b835a2c5402540d79786035c60883988f63304406b8ace8d331a643d847eb97861faa24ec0d7182212724c5cbc3131518a65e1862887fb035c60883fc87cb035c60883e48183035c0604aef81ae3044577434181ae30441a0410b81ae042a32ccc110cb125b6608896c801730440058c1f18650c4e34c83128c131a643044ca1978634a260ecc111839306e6088c1a993f2f0c6954c9d96b226ba64dc3a91209326642a85390b9d27be42a89ee991b1d8464640fd936e03f43ef842f08622bda50ac72f1382291c3de46538ca617c21bec871036f15043db40fd936e26f42178421086610d421884bf136a1b842bd8a1505c60cac62280c709221c2c12888110c8221543fe8579051a0bf40018533192e26bc1e1809b0e220d94291837d13960bec07f80fd136607340db4a158ec2323239fc73711a5143639f850d0abd12464de8499142a124264bc59f0e12176264ac28d188115861468560992721142d68830806701040194c91811e0442471c14f11c5323e02080d289431284351825704420c520aec15d11c5323642285ad1595322e2d686d899131b8442285ad0ac112861158267119d11566088bc301ae11543f58a2309412aee34c895f1575321e48c81ae990b14644dc4c838c6a2b0a640c86b18ff1d84419479f8f3e116a595c86b165531f648c88fc972b26f44ac8b9498872fac3ed834e87ef243c44588fc87e70fcc1fb8348972f26f43ed8b969447288c67b46998d3226da3b9cc430ee531ee4da87c50f96141463cc57518ef310463ac5d31486175a522c267148929d610d89b687c30f840bb8a750f31158634f887b0b9e05bc2b04185830a26ca620c8110ac21aa2609c14f1295304660881ed18252b9661a8c4115c931ce4de832b097e28d2311c9bd09ba0c8431145c9890617241cf4a35937a28d42474c7182620442637c75d0ec60bd2249c9bd07a626f425f849298db14641a54c6b91b222fa0c4c18f03113196422880298c31e943c8407781320c7403b445784aa115a62fc26d16fe2812025c04b0b9d31763f987f494b7236452d4c598e5e1ef24f8c36713e20da2238c4e308e1315e623821918913156064817f04a62b12627c26d01aa2812626c26d031a094c05d84df04992cde0a881b0966b12fc407447181aa28e2192c0d7135e2d7c56d8324828711c406bcb35166e050c06b89ae84bf30ac61e825e8c5b12fc3164bd181362f42625caed1a05311625283d30c46285424c4c3f8eaa1d6c17a4c3b85e202641af4c39921e22fa51aca35092930de345868d05e929be38283fe88e311c40858adb16c123463b3899e8edb1db43b785ce850719a41414315919e29bc468412f825e0c541e84b99959a2e6255ec9b1007a2af2618c5bd109216bc41d80d51619309e22d8c5118c5309618c82f09847022c17d4a2580de08121b0c35f144a0d8260bcc1710fd30661e38b70978b19040d64aa5954a26e222dcbc508b50e665e283988f232f143c84473978a11ca4b8cbc512e10fbe5e283ee88ab) (ReplayFast.packedGroup 6 0x2fc60e447398d211ca603cc071835302e26189b68c1329843044bf98e9a30c25d4ca2117f12996180854914c92cd65d489bc91cf239c4dc40cf819e26ba470c7db11c1287e3478a1e8c5f24b431744218fa6108247ac5bd11e92bc659a89b695cf07ac62648e5988a26f2316c62d1379228609d8af0901703dc47243e181ee202a1edc1ed15cd01c61ed807085630ac44dc416f82de0f820d1c2971815062e3f088a080cb018c03241558c8205520a3c147034500ce0c580328f2332c43c84c8f90822b2a2c2c3a9187e23fa16bc63519750aa62c28dd285270aa4149418185ae0602577caef0f2106060c08c8e992326bc0958c90997b1d8447d420d840a00dc1064c5198a21e7a12fcc3504bd12762c588b288b7127422d4cbb921e1c9445b495d90ca25721bec73706f932e62d385ab05e932de0a282f4996b12945ae4b6b90ca2daa2c3c86708a9069e4d787090b0e069a34ccdc31b621b3434c4cb384da07ac5024cb198422bba342c75710ce1a12627c4e103d6313a1aac35509d5319e6338a8493b706cc4ed81b0995f1bc44e84c67921e19a43358c3f18cd147e4da828d0c12094428f4087810e12d2656c9130dde0652655c7090e861752654cb7702622dd2653c757183f222c55c4c13876e271a5e8c0f917a100ce0688032957f24b43ab8a2682fb0d7c57c8739061614143de413582fa304a099cb75026604d23bbc66d1045105660f89ae882737446e98637082a104c3bb49ff93a206d432088b693e727cc4d747eb8fd626ba161ca050de22afa10ccc4718920864161412191b21cbc469407182fa0482035c0c300e201ac4ff4847908e1d02652c3c31641328e13c810e814f26f41958c7312ce07c40534ca1937a07ac2708a3493e7026c13c89f2993b04fc09b813d15c11e963c887a50437311c6248b3b043608643fc4c998ec22a12646c4c91b91110e03184429913093c12641a98352173a57dcafb194131ae67f8c3298cf1c344814c6590821d5c4184c63862e041c1b44c3b98ce11ca602cc0518352a1647f8a8511f50ca61948c3a986734546504c1f84f21042608c5bd1795101620289a497c70124023879297a3169c59f4bc38e9e1cea5d9c161101d196632c8c2a97431c441af82b38e720aca5ccc6590c992e3618b87218a321c82594cced19fd216e42d8b8691cf255c4734b198e4a30e2583c9a5119d1c861b48365055a1c8257ecc6308b52b6604d808287cb2d2c4d78b5f15b60f92567c9bd179e147209ac135138d214e04d8852811b023431542bf8dc20afa513c8831571033e0678097021d1a664cb8b31144e1a624cfc5330f291cee441892d1571191e445899e817302444f0403f80b602e401f45b18b620bd42a0839e8c5f225433289ee8a1b18bc3238282824307bc60941138e761432078c96913f503be4d7809b01e20464077812081e326bc08980f113e51fae04d89f281e303c4090445590821d5c41d43fd8e4a243c4b488b686230ff422a87eb0622338a55dc89512f22c623d3c7a70fd52a3638b8b1294e3032405d85bd16da26ba383c9f3135d10d63ab890486fb1c1c1be404b809616b421a4a4f937a0c84622478b936a25a43c54579988e29d462444358096168c21884350af226f44d98645136d15e602585ad0af1287e0f68ba1048115e64da804b0b4610d42188579112a26dc518826d0a3a07b41204579809616844d7451f8af20bf21bbc7611209012e422804b1362147c37589b4825304a41bb80b4903b2f444db47e38a6217ec475451f8a3e012c4d889b50af61f8c0f6878c8fc7147c4d98a1f0862225402589b1125a20744da857b009626c428f8bf50fc6238240ec9af11a219944f747e38fc61f8456f83011039287e3ed842a8b3b167417a49ef8e9e2c1a2cec3010b3908ce4d88537122e08ca468c0d5147513e619584f8918f1c9439e485792ea27223b2c32b17651cc606a8a308a3f10c421789b7137a147c0f583350ec2211441889b308e2327228fc04b13621b9c332892d136a15ec4b4863d0a56204461b888d11a1012e02587310fb6211421a8431136e1d942d185ad11ea147c42b476580961cc43ed884508551cc62178431136e1cc43ef8af68e6310c421a804b137a1d944db88f5108a0b8c39888c691eb16b42d088c7946226ba3b2c42f086226dc3b287df15ed1d964db89bd085e10c43b280d103d612fc5e884f502c226ca3b2c04b108a168c4d787318ec210ce4358836835305bc2e9404b88661f6c02589b703521cc4218843511c226bc51888568e6310c40258433136a2f8c4d941a98b5a1cc44da857b0dc20d6c4da8433111624b40d48a188e6310cc34789b4886726f4195843286a715ec4b48352886710bc2188af7136d108638d8730880f1e1455d42b18af627ba025c2b10096101c5d6832b10ad101e025832b1379012e203804b1365101e06a89ae858729d417d404b936e10c402582b1058610bc2198421143e1bc44da86e90dde293c06d846903d629a414987391116101c4458969125a25dc4b9855f058223e4477876511ea2b7c31a8877118e1d02527cad7136d287e064804b136a25a42bd85a318ea17ec2fc89fa8843108421a80c9058626d42bd82b10b4608a43708bc10c820afa161c9bd0586287a4ffc0e713fd287e2178431137a123c25f89b686f735641bd8d5a9433)) (q (ReplayFast.packedGroup 6 0x35ee19e83649af3157c360850a9aef27744fd4bb7935e026c5db43c79aa230cc1e34cd791162e5264ac1a9192906ae0d589b0944b22144ac89d885370a6c4dc43c79b620f1a039c07314491bb64da8c3719822042253c9b50c7a2f3c3758bc0878f351437683c7094d308e0e3802b18452c964db826b1649165e4888596988b31144de4295852a302264fc0d919ad101e6ea8e0b080d1a762718c9e8d371a7434d8c748c6326c422c89170c6132de1098cb69aeb00ec01882069ae71ca41a44d71935e1c2417e85810a752d4e347895911911b9e4d886e70a6e19e214dc29b0691285e4d982730f0d253e5a980d901b62e1c427894e8c6318c456849cd8a0a1d3c4cf8a168f2f290c3cb475b8eb60ea44e6437d925a0df2668c9b3032e11a413580588e831f4466840598ce6071c02c87409adb24b44418a5e9a9f22546a7402b838e00ac1f64a878b7221ac08148ff950e23fa0e0ca09038135ae37085d10ba614cc2ba89a49acf0dc41a64d6582c60fb26b0c63d12b20a3a5edc95717b5357e4da868f136a18f436f8994816f01ec05b4d5d8c7a256445e4ca1937a0cac6504d578ed610ca6aac9b906320a6c1a74d4f925a1d8452f4d4b802e004427984bf06bd3306385895909212fd647585d70ba20dd442e83488c230f341e18832834326d44dc895b13d615ec5fa85ab0b4e0682057c9af01aa0f0c19589b704da1844660809b07d602bc041c08305f52c4e38c8b129a9321245534d478e721cdc1b14d4399462bf26a0c3cd10ca0d92658ccb1136d2dc66b28b709a7f057c0e3808b041d2c264db809b041125ae1ba896b102100b63478b08804f00b401381109a5334a44da4d3d80c61eda69dc63d158534de5fb85189a6b141c17a85490e2534ce3ed82e29a3f00ec68f4d2b839a34aa696c1c3158618d42a44aa593721f6c5524d2b82be071a694c68f0dbe1e32693c6410c7a06ca68dc959160b1f9c5824d0b9366060c2348d0a95f326bc4db809b04f2346c57c4cf98e9a2962522c1d7148a0bf25c5c9b308d2018467c4a87950e23f2026c04d00620d92028c051006a0d9250ec19117150d2e4dc8a1d0695347e4dc8053143a347a091c7570245349600f8019012214641b24d238af621142e94d2190ca1d8439b87b69a3f014c01d834a823b0dc4048811d0169328e0a1896317e2301412f4bdb937a1f6c2f940bd874a02f21e2c9af078a03545ed45c386ea01ec3fe4257916e22fc12b85c297231f2c5c840b9935e047405c4aef986a2bba154c2a91ba120564388581102902564d780951945276e4ed89b081a70bc443c80d288cb338c232457393721f742b94d1d86c61ce449688ce935b1ccc4d641e1937a15242f941db97f62ff44d981e103b5179604e85e5021d346e4db815f101d345660589b701361c42689cbeb062e23a2688c9bd0fce1c5243ec31710f91a1642487e70d092f664de897917b1343e22c89049a1b0d941e687b697572eac4d74d0b83a201643394d09970e29a45f94b37936214644a68b369a0f1d3c48c844d1805341661f880b05e9340642a85370b992f862b88be099eb09c467a46399222220c31c4cfd8c52263267dc7db06691d060af82fa8c7318e446d874099f309e443a4cdf92d22952648c57b0f15165e4d288bd0f9e165a0b8c17111792ef64de868f0a39295648f8bbc912726f4347895b188918ce4d78c9119bd13de29d8a5509ed154e48f86331126154a674c19709c611020edc1db05f5066e0cd8ce899eb058c1f64cef935e018413c8cee99e718e446d88ba93db1ad44f64b798ec22de225ec4bd138d101646a88d7080933c64b48c6888c7114c23144ad8a9e12b46034cef935e0f243f54ce983260bc2673c3bf073533963a78c9b921e220c64d4ce18b72320244ec89d0e9531162fa8a890be51dde1d4877695db2464441890295ab2bb456a45a98b52311266fc13105f532661d48c988f4f21543d34cdd8a66174266dc01b0032007453d498b9a2e262a60fc74f183d336626f87db1379335e11b80db1669335645688ce99a71bc4129857b0ac11e9e2b0832e88cb33dc2ed87a686270c4c2324c8b8dc2322a668c5b90b0d333e25f84f3093533364d783bd1641332e385895b092115de2bb89a499830cac660413382662dda664cc3508b5331e370835a998b1ce439b86109987141438e48078e72201c1b44cc187862c82328c1d90522194232ac5b90ca932fe28289c10a7e142a65dcb870c8932c61e68b2097031c2463a491b9236235445f46dd8dba174a05ec0bd1701327e0c68bb496670f3452c4803974e340a1f0c84107c102de0f880b684b7096c27644eb89e62cca253c4a709d515de2bb881b10052c8625f8b2098d30bd44dd8c4d8c6a22da219c5a108652ece385895716b92c362de8b7f161a20da39fc9b703df12fc0f78bb289ab25e439f4487890e135234ccb01102113ae275869883bf2dfc0ef4c4590aa14b458d4c3185962e021a9c9b50d161b841a94bd18216139256acd030e6b345c60d469782fe2b521f0c8b30d2e1d4c39a83e095270c6c0838364902f04ec08f88168cbb18ec32e497193720ec4549489981e62f42286c8990d161432263c971098d0fbe1f784c692ff25c44bf44af87de25fa189c313095d121e18984869317327c4c54c1d993e34fa60dcc9f1a7911262248c1c817f) (q (ReplayFast.packedGroup 6 0x6ac3208243136a047453a86e10b961ab2121cce1135d076625b84bc833f1c2c25281e0817302e417d41518cca26c40c289b304a6336a03dc9b102a207344ed401f8ada15fc2b54019803e00645d687db190a2882024c3d303b20f7c24683dd09be29bc0248c1112ae1f6c4db848d091601ec48a819f0de501ee03d80490fb621041ef83dd05e206243a68aab10722abc4d941d99362337c4da419f86ea144a03dc04910821f6c1f0848d090a122c3b58ac711d220e42de83cd15f226ca024c3d30e4a226c4ab891b07be12341ee848b09be030c3ed807b00921dac43c830308da0bd42a989b107fe162c0cf40498fb61d34024419f92ae067c4a882cf0c5625dc4b98375136a0d6447386db0ebd034e46288c10ab101ee03d83010e060f7c1ee80c3091a122c37989b680f70c0438187db12ae0dd403d8512809301241ef83dd01860f4c246848b09be034c4d883ff04ae0ed41d288e706ea18ac0cfc099136d034e66f89b480930f7c1ee80c307a61c944ab848d0916226c26f87db033e0e9c1da872504860e941da83d30e4a255c0ec80d307a60ed41d2872512ae07641ef83dd113626c402489b28487243c3c9419f84ae0ffc0cf89b10486245c52b88b684af0e6c2f285b9078626ba069c91f0a6a2b4a024c18905e2030c555806300920e9c1da872501a60b844d7886b04ae1df428545e5958e2ccc1cd45c389be1bd2224c3c317c90de62248bfb017e0de45ea8bd314222ff22e0cc0b12f9095e500825680b301644d945878c0218ca1f0c7db07c1116e22d83418682328a2abc0111439034e0cd80d28aab0d046a1452f8cf626c227bc84119a513c63e88586821b0434318437d81e60df2277c0f30eb5130e4bc8d14891f34ac4d9446d910e26b2231c887162510e61668462885b114c576425b8766096a212c13d102d0fa63e98a8c872f1f5455d4395937a18942474327937a232454085f2816f0c9c05b411d80fa04721c7c2710bc90d1627b89ae85c30b8451943298fc22272173c955195909860f582608577304c631428b973a26f20d6c01d0032076a0c9c271040905f604c8d7b0c55006e00d876b0e75053e4da80a78b7225146a489fa80cf17f436e406581f606b2026c5d30de21d12014c853135d006e4d98395072e0b94173826905be0b9c17289b307160e541c783970ed600a44de8967014e12fc4ea889b087210942168703092a0264315870b1afa0dd402680190036052c4da817d122a26e4289884114aa1c943e889b10e7a0d940e88043162e064a026c9bd097e12544da80990c560dd418184bf029e0dd438589b310822954392834513621cf42898805009a1c445d082fb12920aec0af81c50ce6019c032414f9372245442486e10ac20bd461b814e84d329a451c419396022eea0bec0030aae251442486e1136226942ae81d105162eea0a7c6350951052e4d78279176d00a617382e514d200a204ac92d143100a601489b50d1e346a014c029060a26cc16f82d50ed605f44dc8395136a1a3c4ac80951abe1b7c31e891f0d5609a44d9802905be26d4347809504d6256431e876b072e0e3c1c582e702fa26e44b5891f032605840098383110a052c21683df109e00ac6958b95116e14640a7426984d220942a4852f0aa909a644286df0d1e256431e86ab1366247c6af81610ed62e545a78af1137e2f9c4d785050a7e21ac285414f8e52310a04ac9b512b21a3c3b58397071e0e2c4d982df005205f44dc819302c20e0c4d88329110a052c21683df005634ac43a8b9511921464031882912ee130c4b983690a1602541b2820f101e1f143e487cb0126308c4d78c0d01561bdc1ba8d790dc60d6a04ac329136226d44ac868f00520c144d982df012a2c9c3b58397071e0e2c0be89b9032605840a78149113610b41ef802b1a5621d4464851900c6130c2f68364829726cc44289590d1e0c140a481350c82052c5dd88d511b2235c13488290a92053c1f486f90a821bdc2858d790f961b8c52243e9935e2edc04d851916420d9460588c884d326cc442813512b205243208bbb11b61a3c0168269136605845788b9484d325dc46089af10d632fc32a814f03ae09a441e414f92b20c1404a8b270c82052c0a78885177623641f4888512b21a3c39c88c513e200b428485190a9213bc2a08bb687d324b432089590d1e1f043e586e114890ca613589b2861724b4672417d8fb6210432a89af013609e44da81610d1e360410240958e662242014c2e705ca0b7c4d9838b07060e3c1cb876b10f20c0c04c862b06ea11b44d789e1012a09e401c8063005224541f489b9136a1a3c4ad85c31b0205f42e0882b16060ca427883650e720c2c41087be82fb26cc4d7827914b2323c6a08821125a05f2014c0990c560dd423689b3013218ac1ba85ad1092278404a802900c626bc1818ab7136a1b842b08d8310ca21a4414861706b20bd4399892d0f79360e4248561107615241ac47bf8a0a1efa6c0cc0b097e2e5a541c4c109762ee2236c30310d616e452c89b9122a2adc4da8849181e352437087ef18ea158417a85ff0bfa2a0c37c85df0a161f143e4846d18812a0e4da8669150535fe28c89f08c2f1f2c3e487c50f8e026c4da868f0c2e0dd42ba857b0a0a26e4185851906ca2c841a68c0b0e1617d230bc9b518ea31dc30b846c9afb26b44ce87e51372) (ReplayFast.packedGroup 6 0x26d43fd815d01aa26bc06485bb136a20e438484ad10922a9c4da44ad8e7a12b227ac237047e102c4ac89b4895b220c4d282fd0e3e30e224ec2af1301125e60584bf119110260af81cd0c610ad64db8093040a26d460584bf16a5071e3b086bf0b7620bc3f783a9106608dc4da8761125a1f0415a868f11161d844968905120e24343e087b702da071c4458c0b16a612fc4db41c7838e256434788d911ae22b452286c50db6144457141c78b8a234c0b185e3103a1b6c20489ae834b05844a581a5038d102e27c89bc87ff28942fc873c861f14fc18741b3808a07440d7408b810a022c0d94137846e08fc2928137136e0ffc4de84bf07290ffe11b823f0a4a0ffc4418979005a26d21ffc9b70fce0cd20d3c3ff137904de4dc88450fa2069c2f78137137216ec20580c901aa12b44598842881726e44db85710a4a08fc11b80fd192626bc3b38769173e034424e830509e9069e2f789b90b76102c09b84970b76032406a81a9135e1b142fd8b89034d210e4db80c901aa17bc09b8525137216ec25688dd047e08dc27c45ef9372125c3e888450bde25a44da473d8dc21cf2321c8490c850afe15f89b087c32d8c1f0483d82da1f0241cc13d026e27ea26ac9b10a6e19da24bc52502ba08fc46d88830e6e24b426a88cf11a6088424b870b177520ae4da868f0d550a4e14b8292904b2e2c5bf468383aa1a0c4d846cf80c6058c59646c9929226c2363c89b084e31f2256c9af0bf6049c36786c7095a069a2e4c6c9104514964da85c91136149436983d8904322fc52e88ba902f20cc53f88308b93149434789bd0d1a1a2c36986cf0b760f7c1ee8b8716fe26bc4338817173e20bc5a885410b911a0631e8680902f2e7c41947e18eae243c47f45258a4a1f84334866b102d1f863f089af113615ac06880cd0e060f6240bcb5116d520166108cc88fc314942dd88670245149644d80d5135e219c2928bd90fc219a43358b6716a2303a3f0c0d901b61c0c44d83d88fa7018c24147bf92f61be449588728f2f218c17d45939aca2e0a2b5c56b13790f664968cbc82bb164c06d815d01b20f644de87970cd619a42a48bf88f3f0efc5c64479981611e23cbc59301b6057406c83d9137a213c3cd420f9846083a2c9c797135e03440ae80cd07b226f43cf86690cd615242c9479f8f2e26bc068815d019a0f644de884f0f371d8424947978b7621246404793936a26e43ed895b04ad1d7e62b87f916751d164dc85190695151642a85448e7b15d463a46798aea0bf2331c9b10cc6188648f863d15a101564d7805518e1178665a89bc8b5f152458745938eae16ba0aec15d137a2fe43f787f1061505760ae89b9047e08dc2c989b68bbb1c2c25283268b27129418d85928897112c23484408b2712fc24d45838e6618842c945638a0e0ffa292c56f0b050a8e3a6856282bb08f411b822f0b7608a43a282a3135e149463285bb047e1d1411b823d045e08a415189af0a4a2f2c3ef815d1469116e225804b08810afe29b867885471cf411e85bb04520a8c22d89b5177e341c15f445b847e26dc22d823718e512b60a988ea88b726dc39e823f108a08dc2dd8cfb174a23a43b4876708b608dc11f8cfb174a21142dd85e110f626d222dc9b50dc2348c61b86d90bba242c5b342a38e7a0a8a12fc7b1184219340a184ad04be26d43cf845b0af22cec00281da854726c415189b48eb714b45cd429985323022145c9bd112a0a2a3a2c9bd0e8a26bc06a8d328e8b26f43ed88450ec21952204c6f708111cf606480bb135e1cee3b08a8682bb12fc4db414d829a0572115c22104551bd64dc84a515611b7e4dc807d1acd010e17d894900862ce236eca670f2908ae11586aa87ef1d5c1fb46d5936e058457846338e520a944d2888511710b662bc8632831f063c16c8a988cf727ac375857b14a23402336c9bd110a2e52319cb3b136e000c62b82fa87d3225c1f44497937a302c24b81eb136d18c64d981c713ca0722027c63108b2013c3b488fe8c63225c3b38902809f11643368900806b00d402782068c4b1fbc3f8854908b2275a30bc7670ed22b3a2fec66506762fcc4d9456b911615aa2f6c92d024105c64d8863d12220a3c22c81708bcb21ac3a68c0e8b9726e41d28adc8b732294454458b863617ca2b6c9b506b6044c4b2891d032915ae4ac8326811301e4044862a8aa72ee40d94535923e34ea294c3cb1085144e53387988987118423389c6861f1f2c28540ad815a0c3a041cc0b0986349404144d785e2213c47144bd86421374660428f8c7a244414744b78a520e7e29e839e8927225449688fa87ff25e41458a6110fd0f860b18b2c878316f436a824a876b2cf459a4051935e12fc04d82790e22044402882fa8763182c15443a7825602d218fc353065d0b8660588cc859f16b44348af28547167c4f54257937216b442286e10af6325443d424390d633e20cfc4d701c906162b78c7482a31e5c3cd40ff8e721cdc4f840e58782117a05cc9b9017207b44da868f092626da05cc8f9137202e418f8317161d02e633289b313620614226807b1372054428c88f711e223e43358669033e19944d989b1030a113403d89b902a223dc47c866b0cd202e42a489bd094a03fc55840b9937214644d08ab105462acc0728a4b0171067e0cf8ab10546279c42583a5076229ec394879317c6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b2a1f7c7570b5d09964b7826507dd19f648b875711f915e62bc81ad0cfa1d7a3b3c4f31669127618c849c8e97221424b4747925a289a387c8490b5a205a044c08905f51c1e2af89c912521f0237fc50d05e91afe4878ac28a272dbc65487f90f05135e28285130d7d117e233845e8313062426b45fb874a17ea20ac9af00c2105219ac7db06691b763b582d5106d071e0e386068db725a446346d7936a2c04585442192b2221451282fd14ce2282143c88708420a1c3a546d3907a1eda0b7c53302de17321f1c9bd07c61472363c5371325196e53e89b28ca3137c5a744f9940e194224cc9bd0656137424c446d8e9a1fbc23641c593662ee40c181c4802f2da45d689bc802716f42d68240801f005c0078013137a1c0c27c45bb923e28ba2abc71905e9153616a84dd0881149e0308590873f149c1cf4547937a2ef45448b968a8724242ea453b8c6a271205bc0b70e0514466058979072913d609f89f489db26cc0308b2c891326d437587468697122423e834a899f21741d08c80838307041f644838ec23002171c9b905c6012a204c70505e20b7401e855685c71ca437f420f97d61f6c10789f084cb2b9461d423f89c63364171423d936605fc204422f921e1c6432d419183222fca0ebc81b102906ce0eb89a48357125451b8546834b099464440e985aa355a071c8490cfd032e1e6886b0e0d007e3f8801e804726d406589b3110608fc11b802309ea053c3d987ad10d60f645ad89af0da619ac0d981e0819708fc11b802309ea26cc065843916f226c2065c023047e05744878237099e120c011823f046e057448784cf09da1ca42a1871f13661d5c42484690b76038c011823f046e057411e890f099e13b4394871913661d5c4248469045e032407080e9019619fc621866306e225341b68059136d038e4f18a250d1e1b844d9823d046e08a411785bb023e357c2ba81d7136231dc32089b701c61c140d281aa890726f418d848289eb1c2c4ac8b5c89db008c11f8757046e057426788490dc216ec0e1821f140218d4276868f144a20e42ba8549019631da276c023046e08fc28844cf93720ac45d987250fb2070c29d40239366008c4de81b3135e21ac0a7420f86da26e201bc9b7012600dc10541b3936e04dc27284f4815310244d940a5855e02a44f84023804624b42178ca680df06cc4d84023829e008c066886b135d00964d98d3f136d008e26780a50e7213b401184cf055a08f411b822f00de226c1074023913608f4114822f170e0bc4011802511221d5c42483ed0cfe29940b183a90a9a0a0c3638bc48dab264c4d244ed8d1e26d215acc0b1039083e15a820e899f133c605889b090a2d4c4da44cf826e08dc26789b7103a2bd403780a916fd133e0a7886b135d00b6442802c88bb0954267845d09d91b164c289871446340a361c31b16d20ac2272c3c901360abc6a543ad828613921bfc9b900fa0dfc1d6834e8d7f14144cf8a948d6f1c7c46c88208d632e443e585330db9195636b8d6a8c8f2fc4602463183d626da301cad9136d17ee00d89ca8be3256444284968bdf07ac34b45c992f21f544a845b5831a035450f89b48b0b226c4428af686ef24b41bb457f8e9a195227cc9bd09ba254c27c40538eae26c448b80528ae330d43c8452f8c76099c35b86b115c622f225ac757102d08ce67b85db18d5056e0ad84b480a7212429b82330a5e2c7a01bc03700a60d9229dc57318d1149607989b50dc230dc2b7863b1021144625689b689fb18ec5704405862e35fa0a7c14f01aa16ec579404593620744022870e829f26bc0a7873314da10143a685e50fe2326a205c57b0bb110162dd8af3081610144de8c9f097e26da241caf7136d102e4de85bb06560c6c4dc8beb108a20d2202c92d0eae289a1f0c9b50d1e331a1e3cd311a8a338c2ed8ceb1a2e33fc60d83c6863f1c2439e401981260062097c3bd025d0bbe3ed8b7a829f16ec0a789af01aa048a0bdc9b7097e20720a7c40b02f6053c49689bd040a08f411b822f085e0fb401284fd0e05053e0a78163125a2332110c093136d053e0bd8237137a08841958c0b126e1c2c064815d029d08862dd8122840b1d5c513417b8ec205ea0e3c2ef0c0610120c9c2b5129105ee110817b1182302c46c88db081608f411785bb038e16ec0c980d50245064e46c88db113608dc11785bb135e1c240c9806f040a04dc2dd86d10cd20f82102c90f1209064e1028193013a018c2f88b2d063d071e3db87c100c605b44d281c701aa26bc384848300de01cc1f6809d085e0c7c2f8448381aa26bc44d85bb170e000464d80950afe1b442f843e18cd617c45d7809d10b50c7e3688a848443102c0bd892d119a058c3b086471362236446d822f0b7608843b0840b125a08bc2dd80d5105e1afc3f783a9038e0f843614221935e1c2444d890f144e241421785b50da21f4a0fdc757193505ee0bd892d0b8905ee205815d047a08dc11785bb063e24b4241812301aa05ec4ac89b482f726bc4878163113622f445f822103f61c7c38c87090326018c1f6842f0b0a208c48185c90da21db40bd85f0890716ec0648122886b243c21a4193890614ec04e8192863f102c44d8c0b090a2d4c4da4257937226d418f825689eb08dc36a8b7e8817102c2dd8122895b26f457b8a2b0729102e0ae823f046e243c4db840b09ea) (ReplayFast.packedGroup 6 0x26da003c145030609c4031851508c2119c2d686e103ee133408380a1136e060c43182150a32001c09c852283ef060c1388063125a269c0b185ad0dc207dc22988ad11ee32720fbc8111782258447b8145030609c4031851508c2119c49689a702c6114c2d686e104b6051413880630b5a1b8405089b7134e060c431862d03ee146400381390a45096e083825b0bae05a42ef81e308862d342a582c504fa17021cfc6e104bd0b8649684a9115a220c64e40a184de028412c85cf0bae20fc0b485df03c6186c22183cf0c3d07ce0c1827100c624b44d3816308a626e42d686e109be07cc1ba82e1095222b44db858519390b861ba84df1372060c1388063125a269c0b18453136e16140f5862d193a22ca0f9c27100c6269c0b181830fc2137c4dc83af0a2a1184233892d0a2e01cc2d686e1024207cc38582e10aea15bc34f8c6f10560e7c083824f04e21b840318c9d101e1ebc0a7863104990e7e554872911422b841cf853f05ea26bc658888685c326e4385845309520944320863d13b631d40b481e311062b820f9c34d08a6060c4dc83af04e2018c28a846108ce041c1278d2709be24b44d3816300e616b41a4829b0c5616c435585750ade1a840f98c6f096d07ce0f982f50e660b844db81eb07d122ce5e088ad8c8218f452e89db18ea22a60b48c40913b01bc69b482b8b0a26da407c271119e26dc522886315211f864448b82896f1ca431984b71a691aae69489b70c9707ac31641f389be0c042a081f3135e2cf45c945b19112192a28bc1830b210f2e40688cc86af16541ab87570e1e138409b839b003626da039c6d100e5097e42485ad04e2018c1ba85230bb2038407685df0231023e2a48652811b0f2c1de8bee80e7023c28b8073137a20aa039c89b07b226f444d86e1124219b43b48c0b04e205fc03189b710c625644dc86e106b6097c24483750c8218d44978549182a146418080931aaa29a403985b10119145e047889b0a2e023c44d87e107b1145e1ec817f0dc20d6c2ba83751092226c4dc827100c61d3426b81270c761aac3858349069a1ca44a68799134e145c3ce8163160d1f86370806307be0f741ad83750b62063c0f982f10de626da2d8c14f16fe16c2046c18f011a0bc2315c17f13720d341b7836b129a269c28a84c3049e01145fb87448b63179c4d7408f811e1f82090c9b9054a12941a4408f80c609c444e808f09be18ac3b085ad0aba1b84496888504be18ec370825f07c218d42ba856f05ea16c41cf89af05fa2b840908163181626dc0f5880e8c572bdc4db408f937a20ac4de817f0cda26dc43186e104be18d43f88c6f0fe21fbc37089211372097c1f086410c6a0dd449789a90b62152428c8c15135e0c046aa808f16fe0bc4534862a905721243a689590dc20f8441585750c76135a452c127027604fc210489d914a137c45486e1113922a657b89b6914b18bc4de489d8c7a097e415895884372d840858c21185230f44da89af04be3144654821a912f212448789cc8aff21242a4857e91231f9c2d7461386420e84618460b89ba293a154c60b0c6e184c15447eb935e0f0c3f548878e661b4a440c92d1a4121fe1e6886b10ca2c7438841db96de076a417c66911f90616370818487171dac1e6838b105d102e370840a88970f4c22545c38636170a439c4e11035173630785750b99216e49189ae815f26dc0f589af015e09b41e180368b5f21242d7485398c215e43c8455d8e6622420f7c1ef10f90c764da8959132a1aac53182fc81030c746124075810201d40d8451f934626f2123c24b141e091a13bc4c104ed06760ce89b289972f445cc43eb935e026c1f542178976085a208c9af00ba1042207c9b5137215ec4ad85330a5a147a10bc217081e132a298c5310ab9210e16f846919d1151635a854505e920f64de84bf194120e62d08849106520de0f58650904b209420a482383da07ac28e89b4857f26c448f82be903b09640da41438286301c5f483ac903703541398240838307044d9481598421f6461a8b988dcb1b9434c44958e16256424a48058e3e296a3fdc9b300c209cc0df401d877e007415684048ff32e64560864c8fd326bc13c8afe8d8307440e6879e8cb726e418b8ab089db26cc13984ec836f03cc63781b6881b0eb45cc42ed80c21032175c8650fd220ba174c53710921e5216dc2eb05d20b6c17685e30059042e0858c0717d22f422a7c54f0cb2196c5e9426592da09922c9c8890b25020e4bc808283f31acc0f181f90d76272436088808fcb346460e46c5974e1b12239cc5308e51f666298afc86f30de4617400b86f2002a05fc0bf18591f4e05f8c2e8f6302fc005464d8f6219322a7c7b11855050e0a1854e8f67050c4b1410b8216153a021c17f00850d061a088048ac7158c4de444b859a112a3d6c34119911b6e5c38b0c8b6b32444da45278db626e2292c5271365083e3f3820e8213042429245b389c616d200fc5b3003d17ee18b85fa8edb2f6c4de40198fce00623b4cb53137914a62d6812284ef09dc294475f92ca237a04ac88301290f060f683c08eab302c584465399ae26f2277c653135d117660b89bc835726f425f81f1066606aa1f4c1ab13790ebe1d7845c86fb1d541f4410d81ea0df207bc0f709dd03e607c810c89eb049c27a475390ce2d4441d44638ea61f9423145af8e9a)) (q (ReplayFast.packedGroup 6 0x25340e681d10006054c37080470e1601a44a48c15000a0dd445484a904a21aa4320867105fa09bc4db86bb00ea026c4d786f9001101d64db84bf1106351c4968cd50905002644183750b5a1d844968483085a2b8c004883f009901a60318a0919ea25344db830702a612fc04989a5110634744968314808f26e4003894d069a0d4415089491a3e00c44db84bf03d60822016c9b9000e09c401689bd00d20a844a48047037626dc25f81eb0419011e01680470e1626dc4de84bf03d60fa2023c007137201a41508949060e000c0a9894d005a26f40238a09134a018c67a8729028201e41a180750ade26ec45088b905fa18d417a872b125a233a03ac27100c6070422986e10d5229d403a4079805a26dc4de84bf03d60fa203ac9b7097e0584049820908f607c41a5807389fe1102034c9b9000e253401689bd1412000c0a985ad04e21b841a8834f15521c2c25486410ce2028403481bb00e6001463b407380e62522034ca090dc212a43388641014216b4138806300d20702039c9b7097e35d2034c70b0d52114c50489b702c201a44db84bf012629d403c820909fe11ec23e844080d3252400288a918e9011e4dc82a5094a0d42016c9b9000e2534001815302821b844ac802d188a152431a80470542260c319404795520d62016c6e1000605044dc8007129a011c4ac8153111600b40dd80690e520a844a48307134a1e3c45f4069937225341388351155212041f08c0d000a064a016c0031372001c4a686e102822824445895900c62c140e681d102a616b467a80690542252418389a50c6618d42a4802d181626dc0498d1c80d3256458284df08a60d44554847f06b211042a6854907162db402889b6808f25644dc82a515460d4440884a506b222ac2a4851e800f001c4968204800f000c0a98539028226e413880630306114c4d38163000e26f43368959110a152418286350cbe01d437286d706ea18cc1a78047068d001e003806906ea060c001853913721b8426f80730e16192c4db40fb885e10c466040dd914e22bc30588cf0f5e2bca039c4530dca18f4408400780d20dd41388063030624b44d3816308a6000c29c81410b5a1b842ae80070cde1a6449f893b127a232c3d587af109220ea003c45303062564003406984e2018c49689a702c6000c0a9814100e6037403485750ade26944dd88cf0e660ea2034c27100c6269c0c18453000614e40a081530a2e24b403980dd0cde06c40348075024205540ab816702ca12fc0ac82b91602058c4dc85ad0dc20b84356834d053606ac1f4826f06da0acc178820102520d7c0c783cd071a2bca06ec163030614e437087e101ba1c2c07d85750ade269417a89bb149903ee090845313721a6433a863d043e12a46b940dd89be26e432589b680e709c40318183134e058c22980030a7205042ae8959000e19bc372856f0751001e37087e105ea15bc34c863d0d49000e37080071092000c03981250aea24b44de874d01ba1e643ca8a6681bb14143ce8a6281230dd413880630121001e370825f000626f403989b901ba07440e6894d000e30546aa80fb028a023a07dc9bd01f629d44de827100c6221423c89b70126082c5348237031d03ee44583d881bb000c4de895901ba31143f787f10751037600189bd0f36000c4de827100c605fc4968959188a07240b18073137222143f08c9d0ed215244db83010a7a150435c89af0eaa026c53482370472043c1698449079a1862047c669011d01964de87690bea1fc43fb404786de146444e892f01ba0fe40aa815b0965000e001892d040900260238064800701cc370800301f626e4039826f000604a4003894d039a07442d686e1026e04741ba869f155230543948008823b1c2c229827100c604e40b485df18820464002812b129103ee07d825f06ae1c2c08e41298b5a09c403189a702c624b44328737119a26dc406897b1026282c094814513760c544268b67107504a63f084df0b0a2e7c18a884d1075000e03989b9000603ec38584a50239049642485ad04e2018c29185d90bbe26bc09280bb02310476370825f109216b43a6811d0aea15bc34f84d7024e04fc1338421136e2eec25f89bb060215040f583b5135d047612885d903c6135a07dc6e104be21244dc85ad04e2018c1a68349129a1ca44d38163125a1d343cc879d0f4626dc579883b09ba250432540a181f62c52046c1cd03a226bc0468050800726e400180070e16114c2d682710dc2018c0508375012204e2050c9b90006001c4a681cd03a2114c03985ad0dc230541a78a750e52028409c869f001102460b485df188226bc0028949006200e42f5814f02310026252870b129a29d405084df04de002445c8585136d002618389a50a7e26bc048811d025217445f78009109904e625485d70c8218f45eb40a18bbe0e9c04889ae800f26e44a685ad04e21b84031834d06a225c41ba82a10bae25242ef812b006226bc2f5814f0231000e1cf81f3028a060c1388063125a269c0b1845300e626e42d686e10242000c38582e10aea15bc34f89bb000e24b40b18145137632744dc870b03061b84031880f0e660ea2003caa90e522284570816d0a7e26bc4db84bf01361d845d44003824207cc0a2818304e2018c49689a702c601cc4dc8349069a1ca400385750ade1a844dd8c9d11420bf4001874510c6) (q (ReplayFast.packedGroup 6 0x14e423a808d11061d4c417890e80172fa40058a7d1372000c01883a516961ecc5f88c0506f225bc37085ad10ba0e8467183a3070e0e141ce8383070200b44a68a09039e074c0e681d10c7e34c40318d45011e018c032894d141207340e885ad0dc2018c2ef85e7181e06142e889b70fde050429c840515060bd423a8365060a024c04c80691291023e4de8e0d03b20d941b4808f0bd22b6c2ef85c716be03042e889b7186a2b941108bd50cb214e43cf809912fe25242ed83e5068230f423a8cf713120aac23982f10c52312c038800f131a37841e3408f87020e1c1388a73136d02364de845f17de023424c407584e229cc4db406985560bc2032c27114e626da018c757005a07340e8800310ba16b40318031137a048c40b83cd0bce01444db4031800621744dc802d129a26dc2d685f1102e20cc1e685e7164500b6016892d040900b61388063030614542188003137200b437085ad10ba0e941c383830702018c1388183125a269c0b18031136e1b842d6885d074a01e41c3838104e2018c49689a702c629cc032844d112a0e1c1d2838100c609c428b874d030624b44d3816310ba16b4370886300ea16b44488387074a0e043a6816310ba1b8439c80ff080a0cdc19c814b00d22fd42a0857f0a722f7c14140758b8a232c15e82c514e61bdc2ef85e7181e0b042e889390abe1df40ca40658bbe150463a895900e900c604789b6805b000c4dc85ad00c609c44d38163125a019442e86e115e61ebc4668c0b006226f44db827115e60f3442e82a3135e1d340c1851508c2119c431809b0fd201444f9802d10fe161c013845101be2d0c0d7408f937a01e4138806311ca29cc2ef85410ba231d403a85390e1612f423a808d83561c0a03cc16919b900c657983cd0546018c442803113e626da032c7370796190a018c2cf15e61d7c3d78655119d00b613888630aca20cc4d7809b0bd6350428c812d020d002631d8bba800f054c2eb40038006050401689bd000e023c1fb4007800605040a9802d000e1c2c4de86e1188a152444f80311372018c00181410a72054c29b802d000e00244a6870b02fe21242d686e1089a165455188110c8229ac048804c806318d45dd88d91489002638589bd02fe212413886e1039224b40b18c450a921fbc3f8889f0eee2324162875f0c6a00c41ba807507e60fe40d84007805a26f40038849137216b4370800900ca25344a48351139e1ca44878653111634b2032c92d040a09c4031817f0392058c496802d137a000c29b884902a614e40a086e10ebe2564442866d00ca1524162863500620dd403a834707e60fec0d84039937a22143b440318dca1abc48c844d02262f9c45e88d503f100b6050870b0dc216b40038039006224b4424800302a605041388063136e03744db89b90e16073401681bb125a2124138806308d2119c3a6808d0e9a26dc25f81bb04e20d0c6ba894900f221fc1ee8c0905ca20ca046c0ab0aea01d411582fd0a0a1c74396808c815726dc25f89b9093e128c254835b0c6a26dc4dc894d039e074c05a8949015621fc419883b16a20aea06ec75718ce2ae42b781090b720d742b68c7b059e1be43f540b5936e024c53a80350169028637085ad007200c40dd89b9129a24b4424800302a600241a6835112920a5c1028079936e12fc002837504e2018c3a6887f1066137400d81ef135e177c63a806d06b6254c6064039806224b40bf8003000e14dc42481530a7205044dc85ad04e2018c0e4816300721c2c25282050e9a01d44db8461093e128c38586e109521b9412886411232107420f81b5152a04f463b825901ce130c0778ab50ac901d62ba856f134a26ec27e8bba807324b401c820480d3018c2ef89af0c2204c43f4403984e2018c0bf81c902c600c400180070a6e054c29c814102fe16b44db803901f6119c0bf89b90b5a1b8403487290e321c7c1a8834906de0dac1ba86e50836107422386ed18ee190440e4069925a01a43a6817f0dc21b9448c841b083a054424888950ada34b416d40698aea15bc4dd88a115c100e649689b90dc2113458081b107f60d241ba86e517820372004c9b906e200241a64031978626dc138806302fe14540348949000a26e401c870b000e212437085ad037e00b43af894d0382000c0a9816100ea1ca414b803080eb0d3c5548c7701da038408c82a3097e1374072801b156a2fba034c9b904e2018c0bf851500d2000a023cd4115e500e637085ad000e09c4031817f0a2a06fc01689b9129a21241a6835106ea1ca40048949052e26dc424875f04e2018c0e085ad0dc212fc0b0887f15e6137400d887d135e177c018849518ea01b44a94031897e21fc2d68af309ba006c43e89af0dee1be43a6884906ba243c44187a90f3a1f1c45f88d70e0d00261ba827100c61b7c018803918ea177c004402d937225340e8884904e2018c2ca8aa3094a1bd44e78c751292177c0958031001326bc088874d0c21001e016892d00f2001c03a81bb005a26e450481cd03a2000c0a982710dc2011c3858009037609c44db84bf03d60832004c949182a00141ba88a90952094435486410ce20bf41378c0d0d7226dc35d8477040e026c4d786f9001101e64de86530fde1fc464c4075800e2824001814100c633d403a89bd0ca61fbc3f88549075221da03ac063000e282467a802d1372) (ReplayFast.packedGroup 6 0x212430886b100ca005c1b2837302da10842ba8c76830b032c3b089bd136e061457b40659372019469140fb80b6063a065cbc309be26f433687ef0fe202da05cc0b9137215cc4ce80b681732f0c4db8837137a1a3c2a3888501722f0c07d89b7019626dc5e18837137a19b43f787f1125a1d8464d40cb937208fc69987610196061457b419d993a291207dc9b7107a06744db8bc3106e20f40018653012a03dc36880fa833b26e415885a906a62b7a0b5c86b19f226e40b5886f151506563ed8b588327119c13b4097812e0bb20c2c5ad0ec9060613d819e817324b405c843482db1cbc3e2840282d7212c1d282a282d3338c67b85db15a904be083812e82cf0cac3ef8b2a82cb33ac119415d8ae626e439289691082243c386808d09f1056e18b83bf1a1602a4390415992d21f3c4d2884680cb26e42bd884900ca149c0f289a4827711a44d78061079209e40df85910fd200bc390406593720ac42bd80650f4d04ae2cf813b0255040e1e683bf0205055e1df82cb17c902165bb861516e901be4d8894d00de22744ef8519010a08420aacc471892048435e8cc282a7141462c82fc81e333dc40180f082a3024c1b88a20829715d463a41459a8e343209cc6150a85005e00b858a826f321c4ff413199da33fc57d412d8bb60e6205ec0bd0406288207dc0fb0a91048662484f5188d03c62ed873481df26f4347856a819726f4347888b0ed9030e4dc8d310c7e317205ec1ff04020702011c023126102de49681fa8143053c49840798972126a03ac5bf05d501ae44d888b0729014616f80bc801726c45e98a8f0995000e2d689b700a22f0c11f80510af6000c370800b137a1a3c4ad806b0a821b6405081fd102101ae02889bd1a66018c4d780d502410196444853a80172f0c02888550016000c03181eb00ca01ac4d589b116f101ae37081eb10aa2c6c03589c301e2194463987db081d01ae4d780d50241019642a857b0dc21cec63f8c6501f60f344f987a680a316b402889bd0d1e000c37080630e9e1b640a2866900ca15fc4de89af01aa09cc2a4807480cb03ec1f740518b5a014202ac3a501860b7c6734051936e019425f80550d1e26e45e1805109ba0c6c346814b0a8226ec0f683e9026230dc38c8733018e0f743458751092a291c09b80631092006c05b89ed014e109c036806b01dd01565e1805109ba26e418d858500a22124032853f148e2f0c26e8137029612fc4dc831b00aa1d3426e86e103d61a4424a8945025a299c49688a1197d01564dc831b00a901960288063135e035409040519092320402840558a7e1b840a080631362019429b891f08d61adc09c82230b3233cc2db828506b615bc33140518dc22f0c0a5814113720c6c4d78279013621240318055018214a41e680cb00a201e209bc15113722f0c26e813682a31ed4294414b978626e40f58650824326bc1e18120828306740c1802c81131fec044413f8c6a06cc5dd40658dc226c429b891f0c7a1354055868302721c7c46c86b700ca22d209cc6e10cf2325a09bc4bf032e0c6c0f58837004609ac126841500aa125412980a6826326c4331863d072104b635b8c770aea2762095c13d063d04a649684690f81049e03181d50ce50496093813b13b104864d7827914e5047639b892d11a608c420b41198dfe0bf2088c8830b2d043e1e6886b14e500662f8801882131a3c68d40fb8d1619a4645400380061b2c04a40ef922a1c0a076c2c510ad039e4de85630832084c2b340b791361b8416a892d0da61f043e2877f0f021de441088db134a15d44c98c9700da02dc4d740e598661f92070c5ad1121037e3928cf081bb1c2c4ec40799106243c35b86e100f2174439e81851ad6050417e88210a1a155a067c8490eae1d4a060c7570e1d02d646982311195023e61a808f136d001e0b48006815705ac0a9867680ab26c431e852080a326bc04d886300aa0142047cc211436023a050c9bd15be224a048c1e50521023e40a8579184d01d64d7806914e626da034c3cd0786294a001c00313622de2016c02d1361019644d8cc080970b541d0894680632d442d7402d8c7a0afa001c757000621142bd85ad00c601a4016801700621d9441883cd0bce0e4c4d7838f08020f8a016c0030b5a211402585df0bce21ec4db8a59005a26f2025c0030a8e018c37085ad000621144d78611001615ec034844309ce1bf40258075058e019203ac8450b5a20ec197892d16b5012e00185ad0af601a4025808f00ea000c42285ad135e1844031800b0af601a422184e70dfa1b8404882c700c902462d68a59107a26da047c725121e054404687a308a902364b487dd065e1c346264075800616b4422800b0af601a422184e70dfa26bc30886e100c620cc163806480d31b84296812480cb26dc37d89f304ea348a025c003108a16b44d7861102fe09c4031845300ca060406784dd05aa1c0c220804b05e6251a032c8450b5a26bc308857b04e21b840318c651132049466c8141167e0c1403289690e1a0b5a032c9af07a605740c7810f012e0bc427f829d08b500c600b883a805b21142d686911065002e0b481530815000e4dc8003002e0c5c3ab8b0e80071d5c37085ad000621744dc8031074a0e8c1c38385073a0e0c1c0802d1412073c0e9827100c6002c03285ad112101964de81d900ea177c2e889b70282)))) (q (q (ReplayFast.packedGroup 6 0x5b4129817f0fce06141934087819e26f44db805102da1a743a7890f180501ee0b6825302fe033c4de889500f61f6c0c2851c80f701ec06789bd010e02ec2de816b135d021e0a289b700a224b43b0816d04a605fc1538087144e10fc506861d135d021e02889b702da094c0bf826b0496079c15380cf137a2b144dc813b00f60dc4049892d112a1d845348081053e2a2c1bf89e7076612ac23c8365010e03ac0318bb90a2a10c4513418594e22b1203dc14500f602ec30e89ae80f7033c4de814500a226dc4dc807702da341c496876104d6094c0bf82a70496079c0c2807b14f6063c513843f141a18744d7418f937224b43b082f10102289c21f8437053102ce6ec8db71b8e02ca0c2c16d02fe094c06789bd158a24b444a89ef0cc2199c0f08958828b06140c789b9074a05120c2c16d019e26f462a88950a3a06120c7c16d019e26f462a88950a3906160b680cf137a341c496889500a226dc135825302fe2ba45da84db09a61a7462a89b9074a1d3c6018a5f19b601ec02185cb0cb60dd438584ab0bba2f1c4938913030a29a4155818f080a0f9c1db8552831f0aac0d1838908090616129817f019e26f401e8abd13a219045dc88110d4e0c3413f85e2816702cc2034181937201f41b8834e82fb10dc343417196aa1c6c0b8417988b227ba0b6c0cf137a22544d8892d02da1fc43f7845913dd05b606789bd112a26c449689ef0cce147c2368bce82cf21ac2a0850a82cb1e1404c8312829f1984312414593720c5c545413b937a1f9c44a81a6819f1d8409d84e10b1e033a09dc051027626c412985ef136d04ee488888300a226dc0f58bed0905032e0658142827337643c24125979e346a091c5a1024504565cc81db0ff104264ad8895179e1722067c051135e09cc05d80cf032e137c2b489b681df23dc47988ca809305cc02440cf80a226bc28d89b10ec235b2065cac10c8d00c62d68030816336dc05840c799ee176c4c440b99ac6131205bc4c9133102ce598899881632cc46e540af9aa635a2056cd51131d029e3d8896e8143382c4af40999c160452008ce0d02290036008800d033624b43dd847481130334044408f827626ca045c68b0b25021e5108144810b1684067407f9486103a021c043136101d626081808043023c4da401d80420072037c0f5036d007e34a801e80cb0b2424e40518eae01444968a2680ab338c0b2405180ca014401184dd01dd0146011805500a21d044d740098f96002202ac02300fe01bc1ee806507be26e4190805500e901fe08489bc80eb000c440802280df01444d780230e82008c08480230e6e01944dc89bd0642031c0288065137226f403789b7149e243c44186b7097a04940018023135e1efc441874f135e21c449687c30f921f2c3e385050b020d140e58c410dc6071c30289750ef501be0288003135e008c39b892d10e21562028c02301de008c032800300a201bc143892d0ae607ea037c9b700ca17ec4dc4051864201443a688650e6e24b43db406580461d3403a8463061501260bc8676808b0ec430682a8807714cc09c4023807601144dc868f00462f0c2a3804900462f0c01d868f008a26e42a383d31136256c3ed8a9b12ee16b43708aa50af62114691872303521c040f282b705fa18ec2978422808b00ec317803b008a19b43f787f1016d011e042821a808b008c5e1803b091a0f741ef84df136201143828931136d01160118bc300760f4c0228959014d01164db826b00462f0c24683dd07be122c24285ad135e02bc5bf809b0c06011201dc03b00462f0c4de89b703d628dc1ee83df0e0a24c45bc89b080772de44d889bd136e12fc0f5826b00462f0c1e983dd07be28dc0cb804710d6053c12682550076011c0118bc3137a28dc1e989b703d612fc18d8495014d00ee4dc899d00ca0c041788099041213cc01d4065937225a4032403b937a12fc1f486f3007602cc0374065986e095a023cbc3136216b44de89b7097e07ac1358197004628dc1e983dd07be26bc5bf81df0136069412a820900ca03ec17884f309d606ac01d80b3008e01ba032c9bd136e07ac25f89af0c06026c37088490e9a1b0c35880af008a0192037c4b1010e01fa023c9b7135e026c10480b300762f0c2298603032609ac0cb817d067a0ef41b18bb9138e130c023878705f5011e05880ac808b1d344248833008e2d1428c4009934a0024282402380462de201fc7b914ee1ef201cc9b90fb60ac2011c03f007226c4011866d0fe21fbc1854023936e032c3b080b9000607ac011886b0a160c3c05087c502561082011c9b70b5a032c05c8023121e35241ff403f937a00e406589b715ee0c6c0b389b88073032c5e189b1135e06144db816d007202ec4988ae7007e29a433680010fe20c2a01ccbc3019626c40c289b702da26bc34785f10b5a00e45e18197019626c40c289b702da10e4229892d135e026c34785f10ec216b400181eb0eca0514022809b04e603541148b4100de26e2022c8490d1e17c42d687610eca26bc04d861106be1ce40f5892d110a09cc1f58793010627a201cc0390cda151c5d689b9009601141e68af2808b26c422989af013609cc0cb83650116011411483ea8117026c13985190106057c112808b040d05b64d78bc30ec216b40b68ae70cda11b43f880b682db26bc04d868f0be222144ac80b90dc2) (q (ReplayFast.packedGroup 6 0x26e42bd88550fb601fc2e740858de21d3c487892d0d6e1c2463a857510d632fa035c26b137215ec42a87db12b619ec14689b10e120b0c34b4031936203e42ce400f80d6003c04a866b0cd200c2035c00f136a008c4d9400f80d6003c4da808b07a6137c2f080851371022e03589b10a6e26d4375884902fa0512042c9b10dd614dc424817d0af61584045406b801e00dc26f874f024a26da007c9b5109201ac00784df006d01ae4d886eb0a6e05f40c0400f801e1d344248565135e26dc65985a301a203343ac84bf166a00da02bcb7f04e62812007c4e1136a003c4d981770676206c4d789b5109205b2016cd450c7e0d52007c02d13720c844db8037031a138457b800f07ba32ec4d940378e9e1d1a016c9b7136a25a4270832b15ee226c58c80dd1365009e01389b5006e00b41cb8023136500de4da802700ae00dc4db84e118e5015e0608023136500de01689b5004e16a437080370e4a25a442a857b121e0df40b788831042037c3eb8576806f008c4d94027805a21544da857b004e26c437580c50ac2022a013c02d136a009c3ed803700ae034c1be810880af00dc01389b7189e1a144d74037804e26d401689b70fb612fc42a857b11ce00dc2e18abe806f1f6c5be88550af6239c18d8b8f06e612fc510809d165e26bc40388a5110a1c9442a857b121e062c35f8c830d6e1d0c65587090a5a1a6c2d280de804f26dc0168027006e1f446328141136500de01389b7005a313c09689ae804f26dc4da802d097e01ac26f84e10eae2264042808d13d61d940818027005a26dc03584e1011a21541514027935e09b404d8603006e1c4417d83eb00ae009c11d8227022e00bc4e8408d828226ca042c7570e4a243c0b381c3010a240a035c9b7097e00b442a89b50af61d5c09289690e4a243c50181c302ba0234035831b0c5a0cfc5be8b8f07fa2c645038b2f100e02440de8635135e34142d0869b080105062d185a10829049625f8a3506660cc43b2818711e903763928c4f135e138442a89b50af605fc34b86450de2168c4e1816f1349022e4d880f90a6e245c2a240858eae243c392808d01be2084461880a805b05ac04589b7005a26e404289b4811f212400f85f90d6a150c31a87710ede2b0a042c4df136602142d185ad147102164d9895909be2124344808f010a26ca047cad7032e1bc404787e701a60492047c31b0ca212fc04781511a9227744428421000a20143648cd0811726dc016816b136603743ab808a81bb26cc4db884902d626e44da80230636194425f83e909be065c3858ad711ea023c3788d4913ba27ea045c8490e1e205c2d184df1471014e4d8845900a502160608022805b05ac26e89b5136602140458085136626dc4dc832102d626d43428023097e00b4135819702b5022e4d788d101c2008a03cc49f00f102160b589b3136e13744da8085135e234400189b3135e09e4370814100c211a407b80dd0cd2022a06ec9b30062008a042c16b09ba26dc4d9818f1372188c19089b51106243c35b88491a920374095802300060bf407b850d0109063e2d1859f1471037651c8ad701b2036c3788b9313ba03720b6c9b102da05da0c2c9b108b205da016c4e11362245c29b86eb01f200b431e888b12b226cc19d85fd0cce21cc2d180d901b626bc4998d5d155a35842cc856f170106064d885370dd600b4117845882fb15bc2c440358eae00d20bbc621136105b629b8aa1045e15bc22c416b921e220c3ab892d12050486090878282cf2154446888f05ea30fc3ad416596fe28c203ac46700e901b61de8a9280172f4c5a5800b00d9053e3f885e4819f0ee40674145925a013e48b804e826f1d5c48b82e880bf05fc165805f01b62a62098c917029e19f2096c5a109e1042e0858c29169630f461387d9024201b2080c2ad041d03d642486890eae038c5144097935e09cc066809681e7034420840eb817e029a069c0f501e616ac40040c98b560322067c39d073503262d38506818b169c5f040bd81aa184a05dcb7f07d502a60988d388147168c4fe82ef14ee2d0203ecca915dd012e18b84e3009501ee0bb85d680ef33dc096406d8f061932028c5f918e9010e0508dd502c900f63f38b6a806b250c5e640098012033c4de87db028900264db8009007a00d430e8cee807b010c4db826b001205b40bf80a91a160bec01e8009055a26e402889b704d605b40bf80a91a1614642348077019e26f40a28bad041e0bfc18483ed10ea102414980bd02f9010e06789bd125a307a01ec0cf137a222c4ac89b704d605b4129817f064e1a543498c55158a0f045cf80bb175500264dc80cf137a01ec4458959136e010c183809306e224b400480cf137a05143f78bad01d61d844458959136e05b4129817f1752125c5628bcf0176059c4d74035937201f406789bd00f6222c4ac8051136e09ac0b6825302fe03245da8c5515d20e94193851f11922eb4605809306e206041b183650e52028c1c48b5514d200f40368101026e06e401a40879222343a021c9b9010e010c05d861d135d010e06789bd00f6222c0a287f10fde24b40bc890f09062eb402889b700ee2564135816d04a605fc56282a7049617c42848437085210c421f81e7091e010c43f81a305e22af4062864100c6034c5dd4145819e26f4445816d04a605fc0c2851e81d7033c4de888b12b2) (ReplayFast.packedGroup 6 0x7b437585370c7a247c4ac878d170a1ac44ca84890ade16ec12e84590d0100ee05b8042805703cc4d7401d936e003c0f589bd003a26d40f688950a390076007801d03d626da00ec9bd005624b46534019803a26f444589b308de17c400c86c100b1009601287a4805700ac00781eb136d00ae02889b9005626dc1e487751092003c50981e703d229a45bf82dd00760112015c02b0c3a26ba01dc5a1007501464de89b512b200ac42489b9001e07b44d98885136e14240f381e9181625e416e814100a20f2404d8361055e29a45bf803a80a326d44de8885135e243c00f40479a8a18fc51e404588222d2201dc00f142610444da809b00ba046c54e86010a8500ae4da89b9001e07b44db8a13137a2564442850912f2302c4db88490be61fc40c0818d02b5009e53e840c802f3514061400f801e005c4da8027004626ca013c0e11379006e5b08c3516960eb46108b99136e011c3d64017936a005c007813a802f005c42489b10dd614dc0be800f137a353c4db801b135e26cc238802b002e006c00789bd136e168c2d580c9109226c4375853702fa26bc3a680f9125a05e409b89170a921f2c2c18069004d00ae3448052804f17345ab402596c226bc0d6807c802f00dc0c689b7003626bc04d826d16c200ac3a68d451092009400789bd13662fa42388d6f01c6009c31f8dc3002e18445638689106621a401d80cd01a2213c09a8b7f077601bc67b85db18b6338c5a587b301961f4c05384af131234c4314898d14fa063442489bd05ce2254496817917aa0eb432c8773187605a451e88a309d201144cb855500aa30646468dd901420c4c04c87851baa371c6dc87f501161fca01dc00f00561d3401b818d136626dc00d89af08e2009c4de801710922f74308809b04da28141238a3f16ae0fac37880630076020c0358895125a10c4028848f0a3203fc05a406f96ea2dbc65481050f2d011602285430a66034a035c5750c1e174a00bc9b7003626bc01b800f0e9a06344d98471004e26f4071826d0b46021412386f1137a26bc0c6826d0862123c3c38519125a03242d5874d1092256423686b1012a051c17a85f1002e084c0fe88ed033a1712027c9bd06522b3a013c9bd004e032405d4027937a26e404687db0a3a2b3427b83da8037003c4de85e50fde053c01880250056003c4de8d070b42090c4dc85e50fde2eb44db861d003621ac3a689b304d605fc57486f104aa093c01380370b1a01d4502892d01b603641c38cbf109e33a409a8461170e253c083829f0e722a8c1a8806f14c61c2c5e786a88057003c01289b700d626c4015804f013626f44d98141078a02ec04787750121013e42489b10dd614dc0be85a10cf62d1c4dc860101360f24027877504da26cc5c5806116fe046a015c00f00d621244d886eb0a6e05f44de8025136e26bc2d08b47009e2a841ba802b0d12014a015c9b30cf626e43ba832d09c6064406d802a809f26f44d88323009e03e444a8917124a18940494091904a26ca046c091137901ae00789bd136e0274062809b079209b404688490eae2254071806b136e05044d9406b8d1202ec4188bad136608f40308b650202161c2a1852d00d5034e2a185390c6e104c2ba81d1195e174a00cc9bd12b2006462240c5811a187204ec08d013902ee42489bd137215ec3ed895b15921824622409d8c3a26ba046c9b7004a26cc04680368127195c22e408d89c60232048c9b9154a1c5c567408f912a03d2046c2df14722bac4fb402b93720c5c42789b3032e09ac23488491692210c5508161029205341ba802b07e20fd4636408b8ae21192035c9af0792026c13689bd12b22f3c17a85f10a120c1457a8083055e02ea00fcd4912b2276400f808f1071007e430886d1a92229442489590d6e27643848027003e150c37486ef0a5a181c5dd806b104102162d185a1179100e62d08a9700250096424800f137a256445288850e9a1ac4236808b001e26f444289b7012200dc2c689af0136138c4d9874d10921ac413588a5010a00e4012874d006e138c071846d110a25642d185ab0ffe2f3c17a86f1027d00965ee8af30c2221a442f82e7121e24b44e684310aea00943c38ba30125022e4d881770dd614dc31e808d0b76193c04540938a32020c07f88d2812326cc00789bd110a25644db826b114a0214424801304921bc4046874d0d6211b40488a2509ae0bf44d28919123e14e4296800517762c045e786351292142417a8093181615bc1048a750d510246424857500fe15845e7408d909226c431e891f168e1b1c0ba408b828e1d22042c19902fe05da01ac959136200d4375828f0ade166c5c0407f823e04f463c406b8e3228b2028c92d02a500d64d885350e320612013c57500a1003e4da800f004e21243a68551006a008c4d94035801e009c03589b1006a157426f89b50dd61d34071861d135e26cc13981970026014a035c00f004e18744d78037031a137c4fc824f04aa1d344248551136609cc5888013175a1f6c30889b9136606344db817b1642057c3138a170a3100d63a68035026e297c09887a114a5009e0078027136a26cc0708022804f138400789b5136626dc013803715ae28e437885a3114a20dc03f4027936e26cc270800f136a00dc46889af00d620dc4da80271366138401b88d1135e26dc56b8a390b46003c442808480ff))) (q (ReplayFast.packedGroup 6 0xf545bf826880d729a462f404f936a01ac00889bd112a256c03880930b56013a038c9bd006e16cc3ed8c4480df2dcc02e406d81b60364534818880d700444da89af137a256c3ed8195188a1d8c3ae8bce80bb32346d886cd0165016602e8075090e02640378dd50d9900a642288e1005226ba008c01103d626da008c037136a26cc011801109be23440cb80390ec201640368b411371004600881eb136d004601b801100d620dc4db406b936a26cc008803709be065c4d7886b0b4226dc4dc8845006e0f4c00784bf066a13ec36e872708b5004600881eb136d0046035801100db26cc4da802304e600dc0cb84df012228ec068870313f20c6c00789b70e7e12fc04d819300f2333c10484a3013e01c4222806d089d00464da80371366137c035831b136e12fc24a89af032e00e400886eb014d01ce4da803709be0c6c25f84950b0a0a3c31e8911117a236c38486eb0ec221ac496814b11b602744d24071863600dc4d9819709be003c4db873f097e026c0c9807900e6130c230806c80d700444da863d0dd600dc4d9819709be26e4422857b0b6a25a40f686a3007229040d481e30221016626f8197136e191413584bf0e7e034404887668023004425f89b6802326c401b89b3136a008c0cb84df136e07ac47a85ef0c8a1bc403880110142016401b89b51366008c26f8197136e02842f786f111ea25a4053405993720c6c24a80a6802326d44d98023006e137c00789b100220b5416980bb0c3a26ba008c037136a26cc01184df136e065c4d8801107ba0f7c05d8cbb0c3a26ba008c0371362003c22989b51366008c26f8197136e191403881eb17d230845a58bd5028630d450d8c5b00161f64008831b092a17bc12a86f104c223d4220807908c2119c2618107014e3332008c9b51366008c01b84df032e26dc322800f137200443b582d505a610ec05c40119a8a26d44d9802318b62d2c3d98c21017e2f540a1826515ca30ec3628d2f01e2016401b84df136226dc2f786f1137215ec0cb88f5108a06a44b48cf70d9a36c40f58c3514fa003c2298883016e370c1ee83df017632ec4d78b5f1ade2b6c4e1807b1322056404389971a9a02bc04588a3016229e46ea813900d6121c00887db010901c60f58037001e26c4229819709be01c41e988370ec226e4422857b09f60cd405b82d30db502ee4db81eb0e7e015a05cc9b703d6211419a86db08661cfc4d740b79372110419a82e2816b15745e740ad87ba0f7c21e8164815321143e8883480ab351431f805480cf220c3df89b90af61b8443d81a913ba019c38085ff02b22064571407b986a26c45ea8a7d0f21001e00387b902e601ea048c1f5019a0902044c2af055a0224178402b84da00aa002cbe916962f4c1d68005136501562ed805480fb33dc594807c80ff243c44188490eae003c4ae87790f021f2c36a8820803f01fc0484019828226f44ac890f112a029c00f86f107b60062053c8491a9235da050c9b7135e1054272873f16fd00d64528034813b01241444093937a185c5a0409192d20442047c96911061bac0b881110b3601fa046c0871a99022e6a28b7316e235646ad837b0fe6207c16c8052810f33dc054408591de23a203fc6eb0fc501f62ed80e480ef1ecc06589b280eb376c050406f9bb61e12035cdd90c9101766dc8dc680b318a4056405593162632029c31100ed01462d68084808b138405e4043898e031a01ec265018d00ee42484b48053206c01c842a804f017c684401d93621bac00e402581a203ea00ec6670a55003e4d9800f136a000c00e80250e6e24b44328558804b003c4da80231365003e007802503d626da005c9b317d2009a002c00b000a0452012c01d136a003c0f689bd007608b411a802500521d3c4db87370e2a24b401e89bd03da138c38a87ed0e9e124c496810d01cd00f642d88091a7900a6424857c804b26f400789b503da00944ad87db1889009601b800f136e00ec27189bd1366009401489b0804b26dc01d858d09c635bc4de874d109219fc012403b801e26f44da803b03da225428e403b937a010c01e89b3136e010c4de800f005226c44de8043136e1d340718d6f0c3a0092014c74d01c624b444a861d135e212429b891702f20a043f78bb10b4601a40144025936629f44de801d125a22544dc8d3118b62d2c3d98c21017e2fa40658ae5187605a4023863f1a8a176c67b8ce301d612bc4c48629131a228c274874d109226d423686cd0d62021c61a8bd5075a006c5cc80551832370c6468dd90076371c6dc8017004a1192021c00f008607b468840439372010c4d889b3008a05fc06a8273048a09541318037001e07b400e89bd062e03543a689b504e6274c4ac89b703d2079c445890f10921ac40bf82e710f2033c2368509125a0ddc28f85f112ee1fc4414882d194a331403f836f0f821edc44b89a50986044c0938cb70cb90116424801d1a8a34c45a589af15b6010c5ea8b5f136226cc53e8c5b17d2155402a8d39137218fc3d981430fa60c942a78773187605a451e802d003a1d3c3588d45169626bc56d8b5f136629f462d8be90aaa015469c8d4d18422bbc23287f301721ecc0a187d3064a153c3b98c3b02d228f42ed8cf719c6029c25789890c52263427489b50d9a24b46e18155186a323406b8dd91b72371c01d40438e9a212400789bd136a) (q (ReplayFast.packedGroup 6 0x18f44d98197087224441358039125a220c3b0811d082e17b40b186cf0f8601240bd8d708017003c01b8007136210e44d94007936e00dc003843d006e003400383df07ba002c5bc81648017003400588f503d6001403989ae801b26c4005c1eb00a200044da807f001a26ca003c00b1222001c00289b50c7a1bac0f580010a22220c440801d015604742f682fd0aea12b44da80b51781002e4d8800783d6014400089b51366003403f40058002001409d89b4800b26dc0f58005136609cc01b819709be00044dc801310ca02a44dc8001142a1cc2002c9b5001600044dc87d1108a26d401b89b3032e003c26f8005089625a421289af0b4203f400f89b1000e26da005c001137226f43ea895b0515001600089b90fa2003c01b89af108a03a426f89b3032e26d407e8005142a0f4c22d8727136e332c0f583931471001e01b84df03d6063c0cb800f089626e4000843900be0f741ef8d09108a019a002c0010e6e00dc26f89b3135e26d44dc857b12d2220c0038883137226d44b4892d000a26da003c9b10dd61e2c31e8911011e18e400589b703da1a8c45e85810bf2075c42c8851031e1acc46a80ed09dd001601b89b309be000439b89af10e226d44dc857b03d6063c0068007094226e40028000801b1bc437085ee801700042988502800b14043fe4001800a002c00089b7006e26bc4d98273032e149423487fb00c2025c1e4800f00562e2c3f482f1005e019428c80a48003187400889b500020014007800b136600dc2348197137a225416684e302ae036c06c8bff0069002e4dc8005136a00444de8037112a26cc011819711c226dc20a80a3001500164da80011362003c01b80170036012c6b78b4b18422f4c0a189b30046316c5f483ad004226dc61a8dc30c3a2d84002800d0ec224b400889bd112a09ac00089b1136a244400e890500321984068805b0a92043c529400d802226f444a8b4b0f66308405f800117a6050c572803d19ee30ec40180550c7e26c44da8d451b62256400e8991051e01d40068d3100fa005200dc001136a26bc00889bd00361fc43f78030803717944d74017800200444de89b9136221140d0400d9696214c0908c6080171f6c41180288003013c4dc8037136e002c00084d909a2163400689ae8003013c4dc89b5136600dc005858d135e003c01289b70136138c3a6826b0306005c00889bd112a24b4218801b091e285c2d5851912b211b404a800119722f3c5d688270c6a084c3a5850f0a1232744768ba912ee1b4c54f831c803726cc01b858d135e138c3a68011137a21243088bdd15e6026c13584d109b2060c0078895125a10c42478a170a32350407f8c0b0976234c4658163046207040e28063075600fc55187810f9a14142ea860f07a1000600889bd110a26dc04d826b0a3e294c034845d03da2f3c6058b25000202045bf8b45010500663b0892d137a22544ac8911120a198403c85490e262ec422e88b1056a058c1424017806e002c4da89b30046138c6b78db1009e34c46a289b90c7e2d2c3d98c2101d602fc5f4807715ca316c61d89b709b213442c689af001a010c67e89911b862d8400889bd08da1d3407188a504d6060c53e8885186a24b4218890f02f2123c35b8bd50a26042c57780f1002b021c0238d4d005a01ba006c9b304d608f401b8d0b0a3211a40c1800f013614942768b8b004a0f2404081dd06ce080c044400b936e013c4dc89b5006e003c0c680191366008c005877508720f5c013800d10d6048a006c9af005601c2005c74d009e34c46a289b90c7e26d44d9802318b62d2c3d98c21017e2fa403b8ae5007a33f467b8011137a00646e18c3b14fa003c22b8037031a30d44db8453112a24b40058011137a0b9c49688950e9a2124011800f054a00dc0c685a110d6133c091814f0bca344c16a87ef001a016400a83d505a22ffc39c893502521dfc3e48781120a150c65b865701dd002e4d78b61009600940c98d6f01c601c40268057002a0c64169829502f22ffc5ea84610016006c0788047114613a402089b91a622d2c3d980bf00ee2b9461d80f1008e351431f803d19fa228c2748bd519ee30d44db8011001e0eac17b821d18c2021c6a68b73191a00cc00b805316de32a409982fb166e085a020c04100f6021c6a68b73191a00cc00b80530ab60864097821c80832dbc654813300ba0bea006c00f006e0b543a684530082036c17c87cd001901660c6826900b2342202ec36f042d0136534804c80b30584036405780022ec4026c13500ad00ce4cd8058803326dc4d9826b136a008c02789b9006e003c0268d0b047a10e428c8019079200cc5c580a500d500664d989b7009a09ac01b8011136a063402789b9003226ba026c761125a00444de8b4b0f66308405f8be900ee2b944da89b30046316c61d8a7d110a36c44db804f137218fc6988d45006e003c01e8cfd009a026c02580251ade26446e1808b16c202145ea801b01e2011c452890f11461adc02e878316e601ec046404d936a1d844968011137a00dc0c689af10d616844ac8885006e003c2298849114a029c6a4890f138229242fc804d0a8619043c48ac2810b26f44428911120a199c3308084811721ac0914085937a2564442854900f200044de8959110a17dc5d88c0b164a015a03cc9bd179e078203ac9b50af62674253407187ae) (ReplayFast.packedGroup 3 0x4da8001001226ca000c001006e26d400184df0275000e00189b502760002001c0370006001441b89b68007000c4da8037136e26cc005843d11ea0f7c1ee80111362244431e8cbb0cca1b9a001c9b7001600dc0078007000a00040018045018202b2001c007136e00dc4d9826b001610f447a889b135e000c4d789b5136e00dc005843d11ea3522001c00d001600dc21e83df07ba226c00389b50002003c013805f00061c0c095890f08c603dc18186b7023100364d7800110ce00dc0068001101a2daa008c03b0001003608e84170bda1b3c6b8400b800200144db81eb0a22003c01b8007136a1cdc432800b0dd6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008a00800a000004040002000000000000040008000000810000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008a00800a000004040002000000000000040008000000810000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008a00800a000004040002000000000000040008000000810000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 59, 87, 102, 157, 174, 182, 205, 207, 219, 229, 231, 235, 250] 0x40008a00800a000004040002000000000000040008000000810000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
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
    exact (j12.mp hpred)
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j13.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j9.mp hpred)
